import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s24577 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008892084880637976) (lf 57349) (lf 57349)) (node (lf 1515577) (lf 891797947900542990) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 1153030366190682132) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 9076870070726705397868) (lf 3326231) (lf 3326231))) (node (node (lf 98966516703378) (lf 7896026204447548293148) (lf 98966516703378) (lf 98966516703378)) (node (lf 16980091037) (lf 140748494503963) (lf 16980091037) (lf 16980091037)) (node (lf 16443547845) (lf 936845484885409824) (lf 16443547845) (lf 16443547845)) (lf 3178841)) (node (node (lf 10847144907794593103878) (lf 116561923440716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 876619) (lf 1130517868967493702) (lf 876619) (lf 876619)) (node (lf 139654017630382) (lf 8560181053094384680996) (lf 139654017630382) (lf 139654017630382)) (lf 116559171977240)) (node (node (lf 4362477615) (lf 8265006135112823734324) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653364884) (lf 9076861010750892507148) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17248985273) (lf 1153051258790969392) (lf 17248985273) (lf 17248985273)) (lf 1135001675037114412))) (node (node (node (lf 4764917767) (lf 94562832187416) (lf 4764917767) (lf 4764917767)) (node (lf 12953526453) (lf 1130537656821645332) (lf 12953526453) (lf 12953526453)) (node (lf 17114587351) (lf 6125057705276382412822) (lf 17114587351) (lf 17114587351)) (lf 3227943)) (node (node (lf 31337759301653) (lf 105564659515436) (lf 31337759301653) (lf 31337759301653)) (node (lf 96716463925156082222497824) (lf 1130538757541249062) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16577847527) (lf 1044942872669356064) (lf 16577847527) (lf 16577847527)) (lf 3260777)) (node (node (lf 1908901) (lf 8264925065921484406828) (lf 1908901) (lf 1908901)) (node (lf 130306155323589) (lf 1130538760359821392) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577896691) (lf 7305703377987562766374) (lf 16577896691) (lf 16577896691)) (lf 864776894858919964)) (node (node (lf 12282405043) (lf 8265096208204882935862) (lf 12282405043) (lf 12282405043)) (node (lf 5839167561) (lf 8781388847497343172622) (lf 5839167561) (lf 5839167561)) (node (lf 14020088513050675216444) (lf 1153035866164822072) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 954862087988478004))) (node (node (node (lf 11611119757) (lf 954868679756480536) (lf 11611119757) (lf 11611119757)) (node (lf 2056381) (lf 137999715434528) (lf 2056381) (lf 2056381)) (node (lf 106994141370981130044981282) (lf 7674728322658879438870) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211577)) (node (node (lf 18143888187405) (lf 138550143057966) (lf 18143888187405) (lf 18143888187405)) (node (lf 680003) (lf 1130533260654116912) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 1107999865461932064) (lf 16040943787) (lf 16040943787)) (lf 3449251)) (node (node (lf 59926672416805) (lf 1135001672419442732) (lf 59926672416805) (lf 59926672416805)) (node (lf 12322920488879407054862) (lf 140754334629998) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443547829) (lf 8781695105466144456742) (lf 16443547829) (lf 16443547829)) (lf 1335368)) (node (node (lf 93091568025198314593337364) (lf 9298122895628379537484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778315) (lf 9076861011850404134926) (lf 778315) (lf 778315)) (node (lf 141304358887615) (lf 9076734940747651481668) (lf 141304358887615) (lf 141304358887615)) (lf 1008913531800387648))) (node (node (node (lf 114361021612172) (lf 105563585773596) (lf 114361021612172) (lf 114361021612172)) (node (lf 8389140541) (lf 17181925408) (lf 8389140541) (lf 8389140541)) (node (lf 1876069) (lf 828752495148040224) (lf 1876069) (lf 1876069)) (lf 3293509)) (node (node (lf 1351843) (lf 123157516910646) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 1130537659237564472) (lf 1630279) (lf 1630279)) (node (lf 1135037413930598572) (lf 6789194542823244169252) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3539327)) (node (node (lf 26941189349415) (lf 8265006131814288850990) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295916691) (lf 1153011673955860492) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 9002893910262034235440) (lf 17114783927) (lf 17114783927)) (lf 17046683715)) (node (node (lf 65424767508503) (lf 936833944040112140) (lf 65424767508503) (lf 65424767508503)) (node (lf 1663131) (lf 8707601874500905631764) (lf 1663131) (lf 1663131)) (node (lf 1157564759124213952) (lf 8707908146763358076998) (lf 1157564759124213952) (lf 1157564759124213952)) (lf 1135019267223158860)))) (node (node (node (node (lf 1204363) (lf 11677319192) (lf 1204363) (lf 1204363)) (node (lf 35737953542169) (lf 1071941932995690510) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353229) (lf 8781695095570539806740) (lf 16980353229) (lf 16980353229)) (lf 3473693)) (node (node (lf 116560313417877) (lf 954848888547246108) (lf 116560313417877) (lf 116560313417877)) (node (lf 4362592303) (lf 1130504672680280102) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 1098975073886666784) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 15503581351) (lf 139651667968076) (lf 15503581351) (lf 15503581351)) (node (lf 1053954476615417994) (lf 1130533262130511942) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976881) (lf 1153030367264423972) (lf 7449976881) (lf 7449976881)) (lf 138549404860440)) (node (node (lf 106114751783085) (lf 1144013269854912564) (lf 106114751783085) (lf 106114751783085)) (node (lf 7986667591) (lf 747675606019473422) (lf 7986667591) (lf 7986667591)) (node (lf 135256306679992) (lf 7674728341350577111096) (lf 135256306679992) (lf 135256306679992)) (lf 819750800632234030))) (node (node (node (lf 13624254603) (lf 1135001672419213336) (lf 13624254603) (lf 13624254603)) (node (lf 516157) (lf 1130493676490096662) (lf 516157) (lf 516157)) (node (lf 141302345490641) (lf 1153011674626949142) (lf 141302345490641) (lf 141302345490641)) (lf 3375405)) (node (node (lf 3825410071) (lf 117659287601196) (lf 3825410071) (lf 3825410071)) (node (lf 11806208975238511067168) (lf 828759098861748272) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16577781927) (lf 1107993268392067104) (lf 16577781927) (lf 16577781927)) (lf 3375473)) (node (node (lf 1044936280432230564) (lf 7822230229749414133804) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 130305886822541) (lf 1130533264412213352) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329169461) (lf 7231952430489609371686) (lf 68727329169461) (lf 68727329169461)) (lf 1134996726765027356)) (node (node (lf 16308953267) (lf 9298077853035035983936) (lf 16308953267) (lf 16308953267)) (node (lf 5839069209) (lf 1153018271159943182) (lf 5839069209) (lf 5839069209)) (node (lf 9445872513900345131228) (lf 9003074058645175894072) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 864791194952532022))) (node (node (node (lf 918828892453707914) (lf 117653516124184) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 2056383) (lf 96767425511456) (lf 2056383) (lf 2056383)) (node (lf 1876163) (lf 1153030366324899862) (lf 1876163) (lf 1876163)) (lf 3506491)) (node (node (lf 846763051944411276) (lf 12080185396) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1728707) (lf 1130537658700693552) (lf 1728707) (lf 1728707)) (node (lf 8389501005) (lf 1108013059601661984) (lf 8389501005) (lf 8389501005)) (lf 3391869)) (node (node (lf 90673421238059478307651596) (lf 8265105209906579554348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 663629) (lf 1152999579327774732) (lf 663629) (lf 663629)) (node (lf 9298262528114529304756) (lf 7231952435987167510576) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 13690830915)) (node (node (lf 103915996881045) (lf 9298167936022699835476) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810643) (lf 738671705165398036) (lf 1810643) (lf 1810643)) (node (lf 9445881521099197104318) (lf 1153049061109858372) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 112155286896707))) (node (node (node (lf 14161191059) (lf 117658213859356) (lf 14161191059) (lf 14161191059)) (node (lf 4094009373) (lf 1130500274499485732) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 1071946878649925664) (lf 7047258149) (lf 7047258149)) (lf 3293511)) (node (node (lf 1351717) (lf 112163071557696) (lf 1351717) (lf 1351717)) (node (lf 15436669122) (lf 1130512371275055172) (lf 15436669122) (lf 15436669122)) (node (lf 1135037413527748780) (lf 1153018272636338212) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 1597464)) (node (node (lf 61026049777679) (lf 8265060175009817395246) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 1153018271025725452) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 8560181059691454447664) (lf 140204310421687) (lf 140204310421687)) (lf 819749701120606252)) (node (node (lf 93696104730988573316399126) (lf 1071941932861472780) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321741) (lf 8781442893991406600212) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 9076861042636729712710) (lf 3482023) (lf 3482023)) (lf 1008922875703066708)))) (node (node (node (node (lf 2483134469) (lf 589848) (lf 2483134469) (lf 2483134469)) (node (lf 1405158271937331224) (lf 1130494775867523092) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6510338135) (lf 828744798566613014) (lf 6510338135) (lf 6510338135)) (lf 3178789)) (node (node (lf 10256777044238889312262) (lf 9298077833243826683932) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12953575607) (lf 1130517866820010022) (lf 12953575607) (lf 12953575607)) (node (lf 7449927719) (lf 891813885987192864) (lf 7449927719) (lf 7449927719)) (lf 3473761)) (node (node (lf 1368229) (lf 139652204838996) (lf 1368229) (lf 1368229)) (node (lf 44535388872717) (lf 1130538759688732742) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315726417) (lf 9002947946860493013028) (lf 7315726417) (lf 7315726417)) (lf 10940022812)) (node (node (lf 12953460911) (lf 8265096207105371308084) (lf 12953460911) (lf 12953460911)) (node (lf 135804653068439) (lf 1107963581577822222) (lf 135804653068439) (lf 135804653068439)) (node (lf 1040507) (lf 1153029269094957112) (lf 1040507) (lf 1040507)) (lf 918829992434565166))) (node (node (node (lf 9887652997285959254020) (lf 1144009971319816216) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 516139) (lf 1130512368188047382) (lf 516139) (lf 516139)) (node (lf 1153045214564942032) (lf 7305703369191469744150) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178801)) (node (node (lf 3825475609) (lf 98967723868206) (lf 3825475609) (lf 3825475609)) (node (lf 9445602264933595545776) (lf 1130511270421233712) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047258185) (lf 1062958370958917664) (lf 7047258185) (lf 7047258185)) (lf 3195253)) (node (node (lf 11611234443) (lf 7527091331768779194412) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 1130538761970434152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980549875) (lf 7305793449980110340134) (lf 16980549875) (lf 16980549875)) (lf 13087637548)) (node (node (lf 31339638579237) (lf 9298167925027583557696) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510157849) (lf 1153022669206519822) (lf 6510157849) (lf 6510157849)) (node (lf 9335178535360133824700) (lf 1153055657374416952) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 1144014371850010678))) (node (node (node (lf 11678113930) (lf 1008922871206674456) (lf 11678113930) (lf 11678113930)) (node (lf 1400987) (lf 107762541953056) (lf 1400987) (lf 1400987)) (node (lf 1892547) (lf 8707908120375079010326) (lf 1892547) (lf 1892547)) (lf 3408193)) (node (node (lf 8117414155484147122316) (lf 123157382692916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115941660810297348) (lf 140754334122032) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127639757) (lf 1108015258624950304) (lf 139104127639757) (lf 139104127639757)) (lf 3506557)) (node (node (lf 130304812884109) (lf 9371954890327439704108) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436448841) (lf 882782497342226444) (lf 5436448841) (lf 5436448841)) (node (lf 13798732086116386258998) (lf 9002839867066505691184) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 14362632278)) (node (node (lf 9002839869819446395028) (lf 85221546655756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827027) (lf 936830091722489876) (lf 1827027) (lf 1827027)) (node (lf 141304359002305) (lf 1153052359644790852) (lf 141304359002305) (lf 141304359002305)) (lf 123156241842248))) (node (node (node (lf 29139004497941) (lf 6420241642551826022428) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953559213) (lf 1130512369127571492) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 882796790993436704) (lf 7852564517) (lf 7852564517)) (lf 3440973)) (node (node (lf 12148121765) (lf 138551351017536) (lf 12148121765) (lf 12148121765)) (node (lf 5436416071) (lf 1130531062973005892) (lf 5436416071) (lf 5436416071)) (node (lf 909359) (lf 8707691955289546227748) (lf 909359) (lf 909359)) (lf 98966985670680)) (node (node (lf 7010555477762724118670) (lf 9371954891426951331886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7852433429) (lf 1153022669072302092) (lf 7852433429) (lf 7852433429)) (node (lf 9372058511608756486326) (lf 9076689893756261417008) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 107213927022636)) (node (node (lf 105015642742935) (lf 85221680873486) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369941) (lf 8707691946493453205524) (lf 8389369941) (lf 8389369941)) (node (lf 3195149) (lf 9076861048134287851600) (lf 3195149) (lf 3195149)) (lf 1135030262339436640)))) (node (node (node (node (lf 4630814725) (lf 15033171992) (lf 4630814725) (lf 4630814725)) (node (lf 12416639157) (lf 1130512368053829652) (lf 12416639157) (lf 12416639157)) (node (lf 8523604055) (lf 1044917583901622294) (lf 8523604055) (lf 8523604055)) (lf 3309861)) (node (node (lf 117659959222418) (lf 9371954881531346681884) (lf 117659959222418) (lf 117659959222418)) (node (lf 17114325175) (lf 1130533259983028262) (lf 17114325175) (lf 17114325175)) (node (lf 16040927463) (lf 1107986671322202144) (lf 16040927463) (lf 16040927463)) (lf 3162467)) (node (node (lf 1908903) (lf 138553498501216) (lf 1908903) (lf 1908903)) (node (lf 100344237589254090412032012) (lf 1130531063778312272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1657385143260282928) (lf 9076861023945032040484) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 783715955829489692)) (node (node (lf 1581233) (lf 8265006136212335362102) (lf 1581233) (lf 1581233)) (node (lf 1108007568553951382) (lf 6789140487533087719438) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056427) (lf 9002902921859335503928) (lf 2056427) (lf 2056427)) (lf 864790095440904244))) (node (node (node (lf 11610988683) (lf 963870381587218456) (lf 11610988683) (lf 11610988683)) (node (lf 1564861) (lf 1130537656955863062) (lf 1564861) (lf 1564861)) (node (lf 942181) (lf 1153018271696814102) (lf 942181) (lf 942181)) (lf 3424565)) (node (node (lf 1286299) (lf 112161863598126) (lf 1286299) (lf 1286299)) (node (lf 1153027620096901296) (lf 1130517867491098672) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449976939) (lf 140750776483872) (lf 7449976939) (lf 7449976939)) (lf 3252619)) (node (node (lf 1417261) (lf 918828887084433452) (lf 1417261) (lf 1417261)) (node (lf 7449747471) (lf 1099008061853302892) (lf 7449747471) (lf 7449747471)) (node (lf 16980549861) (lf 7674737338654227218470) (lf 16980549861) (lf 16980549861)) (lf 12215148598)) (node (node (lf 64325255864357) (lf 1135024762163740744) (lf 64325255864357) (lf 64325255864357)) (node (lf 778333) (lf 8560181040999756775438) (lf 778333) (lf 778333)) (node (lf 14093884496544902398014) (lf 8781541999571487998020) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 954868685058244672))) (node (node (node (lf 1450125) (lf 94568469331996) (lf 1450125) (lf 1450125)) (node (lf 1548349) (lf 114359611818016) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 1153052356557783062) (lf 1925283) (lf 1925283)) (lf 3547567)) (node (node (lf 53330676293657) (lf 12214403126) (lf 53330676293657) (lf 53330676293657)) (node (lf 116561924366530) (lf 1130517868027969592) (lf 116561924366530) (lf 116561924366530)) (node (lf 139104127590573) (lf 1108019656671526944) (lf 139104127590573) (lf 139104127590573)) (lf 3408255)) (node (node (lf 8707709976289488486540) (lf 819750794525327406) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15034097868) (lf 1107962482066194444) (lf 15034097868) (lf 15034097868)) (node (lf 16577880279) (lf 7674728336952530599984) (lf 16577880279) (lf 16577880279)) (lf 15033983072)) (node (node (lf 31339772796967) (lf 792718755963994124) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728715) (lf 1098959680723746836) (lf 1728715) (lf 1728715)) (node (lf 17249050849) (lf 8781587036667273412678) (lf 17249050849) (lf 17249050849)) (lf 954875282128011340))) (node (node (node (lf 83418980840614172431630340) (lf 810733699665920028) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685058205) (lf 1130533259848810532) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 1107976775717404704) (lf 15638241477) (lf 15638241477)) (lf 3408207)) (node (node (lf 1026919682631049378) (lf 14362001480) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7047028805) (lf 1130538759554515012) (lf 7047028805) (lf 7047028805)) (node (lf 139654017663206) (lf 7674728330355460833316) (lf 139654017663206) (lf 139654017663206)) (lf 10939334680)) (node (node (lf 8781505959783715618958) (lf 8264961099116549947444) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330671253) (lf 8707754992490189996044) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001705) (lf 8781695110963702595632) (lf 17249001705) (lf 17249001705)) (lf 954870334929666092)) (node (node (lf 9076653869361651925158) (lf 792718756098211854) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369885) (lf 7674728321559367811092) (lf 8389369885) (lf 8389369885)) (node (lf 3244303) (lf 8781713156148537688168) (lf 3244303) (lf 3244303)) (lf 774704900767711256))))) (node (node (node (node (node (lf 155653) (lf 1134992876326060056) (lf 155653) (lf 155653)) (node (lf 35737953558581) (lf 1044920335231418382) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832804045) (lf 8560226080294565445652) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 1153052362329145452) (lf 3375389) (lf 3375389))) (node (node (lf 116558702747794) (lf 8264961085922410414108) (lf 116558702747794) (lf 116558702747794)) (node (lf 9298023808193998979228) (lf 140754334023716) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443547813) (lf 1044931877552914464) (lf 16443547813) (lf 16443547813)) (lf 3277145)) (node (node (lf 10847144912192639614982) (lf 117661435084876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772262603) (lf 1044943975603830854) (lf 15772262603) (lf 15772262603)) (node (lf 1144045712696983726) (lf 8707755005684329529380) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 117658683621400)) (node (node (lf 4362477613) (lf 954862082686779444) (lf 4362477613) (lf 4362477613)) (node (lf 1098995421161226388) (lf 1153051256375050252) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443580601) (lf 1153052358302613552) (lf 16443580601) (lf 16443580601)) (lf 1135014320024813612))) (node (node (node (lf 4765048839) (lf 954857684640038936) (lf 4765048839) (lf 4765048839)) (node (lf 12953526453) (lf 1130538756333289492) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 6789140491931134230550) (lf 1843297) (lf 1843297)) (lf 3260711)) (node (node (lf 1677910037) (lf 11543314476) (lf 1677910037) (lf 1677910037)) (node (lf 11806208975238779568176) (lf 140748628738075) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911047) (lf 1062957271447273504) (lf 16040911047) (lf 16040911047)) (lf 3309929)) (node (node (lf 1515697) (lf 7084360466799689891884) (lf 1515697) (lf 1515697)) (node (lf 114912724033677) (lf 140751448268880) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880275) (lf 8707655927592038826022) (lf 16577880275) (lf 16577880275)) (lf 918820090991370268)) (node (node (lf 12148170899) (lf 8265105215404137693238) (lf 12148170899) (lf 12148170899)) (node (lf 5839167513) (lf 9076536752677232869390) (lf 5839167513) (lf 5839167513)) (node (lf 14020088513050138345532) (lf 8707908139066776682552) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 1008905283517022260))) (node (node (node (lf 13758603405) (lf 963875879145439256) (lf 13758603405) (lf 13758603405)) (node (lf 1564851) (lf 91269867290656) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 8560172038198548529174) (lf 1892581) (lf 1892581)) (lf 3277113)) (node (node (lf 85837127663781805736280084) (lf 139649654702126) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 1071953478740197424) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 140751447654432) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3187075)) (node (node (lf 59926672416781) (lf 7896125292435443646508) (lf 59926672416781) (lf 59926672416781)) (node (lf 12322920488879407022094) (lf 1130538762775740532) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16443416757) (lf 9076861025044543668262) (lf 16443416757) (lf 16443416757)) (lf 589891)) (node (node (lf 93091568025196665124454420) (lf 9298167931624653324364) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 778267) (lf 1153055654555844622) (lf 778267) (lf 778267)) (node (lf 9445881521099734106334) (lf 1153035866970128452) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 1135012670153392192))) (node (node (node (lf 1543675923) (lf 10469572636) (lf 1543675923) (lf 1543675923)) (node (lf 4094074925) (lf 747687708499165220) (lf 4094074925) (lf 4094074925)) (node (lf 7315726437) (lf 891802890870751264) (lf 7315726437) (lf 7315726437)) (lf 3342661)) (node (node (lf 1368227) (lf 138550679928886) (lf 1368227) (lf 1368227)) (node (lf 5839069255) (lf 1130538758749208632) (lf 5839069255) (lf 5839069255)) (node (lf 1067481769849749676) (lf 7231916400593078714404) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 89620666875928)) (node (node (lf 26941189316623) (lf 954858784151896110) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309215443) (lf 1153012773467504652) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 9076680886557006659632) (lf 16577781975) (lf 16577781975)) (lf 783720904101576748)) (node (node (lf 65424633258023) (lf 1044920335097200652) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956932425629850) (lf 6789194534027151147028) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3187075) (lf 8781695123058330501190) (lf 3187075) (lf 3187075)) (lf 1135019264605519939)))) (node (node (node (node (lf 1335435) (lf 12080021528) (lf 1335435) (lf 1335435)) (node (lf 11511056563710617616408) (lf 1130534357884059662) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14832738461) (lf 9003074038853966594068) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 1237015) (lf 1144000075715379228) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 882796796832153638) (lf 8523358271) (lf 8523358271)) (node (lf 7986815079) (lf 1107982273275625504) (lf 7986815079) (lf 7986815079)) (lf 3318163)) (node (node (lf 15503646887) (lf 117661971955796) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 1071965573368102982) (lf 1679437) (lf 1679437)) (node (lf 7449944145) (lf 8560226089090658467876) (lf 7449944145) (lf 7449944145)) (lf 138551552344088)) (node (node (lf 11879702701) (lf 8265060178308352278580) (lf 11879702701) (lf 11879702701)) (node (lf 5839052823) (lf 792711602964267022) (lf 5839052823) (lf 5839052823)) (node (lf 140753999036600) (lf 8560172056890246201400) (lf 140753999036600) (lf 140753999036600)) (lf 864786796906020910))) (node (node (node (lf 7453250302387237781643) (lf 95662343831576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 499763) (lf 1130494776001740822) (lf 499763) (lf 499763)) (node (lf 141302345474257) (lf 6494001593950499291158) (lf 141302345474257) (lf 141302345474257)) (lf 3391789)) (node (node (lf 31338296188949) (lf 123156845821996) (lf 31338296188949) (lf 31338296188949)) (node (lf 11806208974138999439392) (lf 828759096714264624) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15503777959) (lf 140750642249760) (lf 15503777959) (lf 15503777959)) (lf 3408241)) (node (node (lf 1400875) (lf 7896017206044386557996) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 1071984265065775208) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13724936101522781667380) (lf 7305739406784581795878) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 1134992876326379548)) (node (node (lf 16308920467) (lf 7896161332227578953792) (lf 16308920467) (lf 16308920467)) (node (lf 6510256201) (lf 7231952417295469838350) (lf 6510256201) (lf 6510256201)) (node (lf 9445872513900345131196) (lf 9076861034940148318264) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 100066497462326))) (node (node (node (lf 1171471) (lf 123151745351704) (lf 1171471) (lf 1171471)) (node (lf 1466539) (lf 96765278027808) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 8560226081394077073430) (lf 1876131) (lf 1876131)) (lf 3522875)) (node (node (lf 990878240020267148) (lf 112162266251316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 1107982275759226928) (lf 1613893) (lf 1613893)) (node (lf 8389500973) (lf 140753058463776) (lf 8389500973) (lf 8389500973)) (lf 3416479)) (node (node (lf 130303739125925) (lf 9298122878036193493036) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223433) (lf 6789077436038792790028) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 7305739412282139934768) (lf 2023543) (lf 2023543)) (lf 13691805772)) (node (node (lf 6936804533563976614036) (lf 9298167937122211463254) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810635) (lf 792714901499150356) (lf 1810635) (lf 1810635)) (node (lf 9408965512754617893054) (lf 8781713136357328388164) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 112163272884296))) (node (node (node (lf 12013723795) (lf 123155772080156) (lf 12013723795) (lf 12013723795)) (node (lf 8389107757) (lf 1130504672546062372) (lf 8389107757) (lf 8389107757)) (node (lf 7315693637) (lf 1107975676205760544) (lf 7315693637) (lf 7315693637)) (lf 3375433)) (node (node (lf 10773348927599370608674) (lf 116561118134336) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 126458200121538) (lf 936856485035114564) (lf 126458200121538) (lf 126458200121538)) (node (lf 1957999) (lf 7231952429390097743908) (lf 1957999) (lf 1957999)) (lf 94568939094040)) (node (node (lf 91277957943850287122169894) (lf 9298122879135705120814) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327135158341) (lf 7231952416195958210572) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310323415) (lf 8707755012281399296048) (lf 140204310323415) (lf 140204310323415)) (lf 864785697394393132)) (node (node (lf 101717107859607) (lf 1130537656284774412) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389402717) (lf 7231952420594004721684) (lf 8389402717) (lf 8389402717)) (node (lf 3514795) (lf 1153051260267364422) (lf 3514795) (lf 3514795)) (lf 1135023665269669972)))) (node (node (node (node (lf 4630618117) (lf 13690830872) (lf 4630618117) (lf 4630618117)) (node (lf 1405158271937314840) (lf 792718756500865044) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 794719) (lf 882787994900365334) (lf 794719) (lf 794719)) (lf 3195173)) (node (node (lf 118209782145171) (lf 7896161312436369653788) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575599) (lf 1044926383417786406) (lf 12953575599) (lf 12953575599)) (node (lf 7986798663) (lf 936849882931986464) (lf 7986798663) (lf 7986798663)) (lf 3490145)) (node (node (lf 15637733541) (lf 123159664394326) (lf 15637733541) (lf 15637733541)) (node (lf 59928820162573) (lf 140750777180230) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315726385) (lf 9076734923155465437220) (lf 7315726385) (lf 7315726385)) (lf 10469531676)) (node (node (lf 12953460909) (lf 8265105214304626065460) (lf 12953460909) (lf 12953460909)) (node (lf 135804116066455) (lf 140747018076174) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072827) (lf 7674737348549831868472) (lf 2072827) (lf 2072827)) (lf 918841538044854318))) (node (node (node (lf 9887797121270128132100) (lf 98960878764056) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 516123) (lf 1130531059885998102) (lf 516123) (lf 516123)) (node (lf 140752589668560) (lf 8560081966206000955414) (lf 140752589668560) (lf 140752589668560)) (lf 3211569)) (node (node (lf 1269787) (lf 100067235512366) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151800) (lf 891809493645049904) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1621353597059760200) (lf 1071965570347876384) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3277173)) (node (node (lf 15772000427) (lf 8264961094718503436332) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 140754334580840) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662549) (lf 7674728331454972461094) (lf 16443662549) (lf 16443662549)) (lf 11678277678)) (node (node (lf 64325255864371) (lf 9371954901322555981888) (lf 64325255864371) (lf 64325255864371)) (node (lf 1549291054145634376) (lf 7305793436785970806798) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2089087) (lf 7674737355146901635140) (lf 2089087) (lf 2089087)) (lf 918839888039215168))) (node (node (node (lf 1171597) (lf 1144030862041055256) (lf 1171597) (lf 1171597)) (node (lf 2056363) (lf 138001863180320) (lf 2056363) (lf 2056363)) (node (lf 1892515) (lf 8781695096670051434518) (lf 1892515) (lf 1892515)) (lf 3473729)) (node (node (lf 35736342732825) (lf 138550545711156) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681115943859833552900) (lf 882806692436803640) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104127639725) (lf 140753326932000) (lf 139104127639725) (lf 139104127639725)) (lf 3539325)) (node (node (lf 6936768500368374268044) (lf 7896017207143898185774) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223437) (lf 891789696731185164) (lf 6510223437) (lf 6510223437)) (node (lf 13798700558169410289718) (lf 9076626843361478115376) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 14362001475)) (node (node (lf 9002857884217955877012) (lf 738675560435449868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 1044916484389994516) (lf 1827019) (lf 1827019)) (node (lf 17249067233) (lf 1153055658179723332) (lf 17249067233) (lf 17249067233)) (lf 123158389325896))) (node (node (node (lf 46731190542357) (lf 774704902646890524) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559197) (lf 936838892849070116) (lf 12953559197) (lf 12953559197)) (node (lf 6778560549) (lf 936839987327189024) (lf 6778560549) (lf 6778560549)) (lf 3457357)) (node (node (lf 15369347237) (lf 139650862661696) (lf 15369347237) (lf 15369347237)) (node (lf 7047028807) (lf 1062957274601717828) (lf 7047028807) (lf 7047028807)) (node (lf 8523735087) (lf 9076626836764408348708) (lf 8523735087) (lf 8523735087)) (lf 100066497314840)) (node (node (lf 8781505959783715651750) (lf 819754093060210740) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327135043605) (lf 7305793435686459179020) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001717) (lf 1153030368069730352) (lf 17249001717) (lf 17249001717)) (lf 918828892922937388)) (node (node (lf 135802505322647) (lf 738675560569667598) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241820701) (lf 8781478922788425629716) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 1153051260938453072) (lf 3244301) (lf 3244301)) (lf 1144052854756982908)))) (node (node (node (node (lf 2617368583) (lf 16912449560) (lf 2617368583) (lf 2617368583)) (node (lf 12953526455) (lf 1130531059751780372) (lf 12953526455) (lf 12953526455)) (node (lf 1040479) (lf 1071939182068498454) (lf 1040479) (lf 1040479)) (lf 3326245)) (node (node (lf 14362787991) (lf 95669054717996) (lf 14362787991) (lf 14362787991)) (node (lf 17114325167) (lf 1071947981182058534) (lf 17114325167) (lf 17114325167)) (node (lf 16577798375) (lf 140749836845088) (lf 16577798375) (lf 16577798375)) (lf 3342691)) (node (node (lf 1450149) (lf 139653010145376) (lf 1450149) (lf 1450149)) (node (lf 100344827939109294114947084) (lf 1062963871671484496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1657384043480219696) (lf 1153051257985663012) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 878297595318222876)) (node (node (lf 1466419) (lf 1008906378532159542) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 7305649321597894688782) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072701) (lf 9076689898154307928120) (lf 2072701) (lf 2072701)) (lf 98960878764067))) (node (node (node (lf 13758472331) (lf 1008906378532012056) (lf 13758472331) (lf 13758472331)) (node (lf 1548467) (lf 1130538756467507222) (lf 1548467) (lf 1548467)) (node (lf 827459) (lf 8707691947592964833302) (lf 827459) (lf 827459)) (lf 3506485)) (node (node (lf 1269907) (lf 116559910174766) (lf 1269907) (lf 1269907)) (node (lf 565315) (lf 1044931880975925296) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 1044949469739221024) (lf 16040960235) (lf 16040960235)) (lf 3277175)) (node (node (lf 24741897609229) (lf 954857684640268332) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449665551) (lf 1130537662727225452) (lf 7449665551) (lf 7449665551)) (node (lf 16980549845) (lf 8560181054193896308774) (lf 16980549845) (lf 16980549845)) (lf 12886237248)) (node (node (lf 64325255864341) (lf 1144031961552699464) (lf 64325255864341) (lf 64325255864341)) (node (lf 761931) (lf 1153030365788028942) (lf 761931) (lf 761931)) (node (lf 14093884496544365527102) (lf 1153030369411907652) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 954870336271843392))) (node (node (node (lf 1712269) (lf 95667980976156) (lf 1712269) (lf 1712269)) (node (lf 4362575925) (lf 138004279394336) (lf 4362575925) (lf 4362575925)) (node (lf 1990851) (lf 1153055655092715542) (lf 1990851) (lf 1990851)) (lf 3178821)) (node (node (lf 10625756967207516209176) (lf 112162400469046) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 125358017388738) (lf 1130531062167699512) (lf 125358017388738) (lf 125358017388738)) (node (lf 130307497500845) (lf 140753998102560) (lf 130307497500845) (lf 130307497500845)) (lf 3441023)) (node (node (lf 8707709974640019669132) (lf 7896026214343152943150) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 140746883858444) (lf 5839167571) (lf 5839167571)) (node (lf 16577880247) (lf 8560172052492199690288) (lf 16577880247) (lf 16577880247)) (lf 16912769148)) (node (node (lf 34638441930791) (lf 882790748511567884) (lf 34638441930791) (lf 34638441930791)) (node (lf 2056403) (lf 1107966880112705556) (lf 2056403) (lf 2056403)) (node (lf 17249050817) (lf 9002947965552190685254) (lf 17249050817) (lf 17249050817)) (lf 954875276826345539))) (node (node (node (lf 99516339626131) (lf 7896017197248293535772) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980091061) (lf 1130534359360454692) (lf 16980091061) (lf 16980091061)) (node (lf 16443613413) (lf 140748628738080) (lf 16443613413) (lf 16443613413)) (lf 3457359)) (node (node (lf 1368103) (lf 15033172040) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 140750642962500) (lf 7047094345) (lf 7047094345)) (node (lf 1144045712696983726) (lf 8560172045895129923620) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 4832387096)) (node (node (lf 1450033) (lf 864790089333997620) (lf 1450033) (lf 1450033)) (node (lf 134704470204565) (lf 1153030365653811212) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001657) (lf 1153049059767681072) (lf 17249001657) (lf 17249001657)) (lf 963864889196724268)) (node (node (lf 9076653869361651925142) (lf 1130500273023090702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305045) (lf 8560172037099036901396) (lf 15101305045) (lf 15101305045)) (node (lf 3277077) (lf 9076861061328427384936) (lf 3277077) (lf 3277077)) (lf 864776894657298456))))) (node (node (node (node (node (lf 90119) (lf 1144000075715018776) (lf 90119) (lf 90119)) (node (lf 31339772813337) (lf 1130531059349127182) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353237) (lf 1153035863748902932) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 1153055660864077932) (lf 3391773) (lf 3391773))) (node (node (lf 116560313360530) (lf 864776895194464284) (lf 116560313360530) (lf 116560313360530)) (node (lf 1564735) (lf 792724804284579878) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 1062946276330831904) (lf 15369543845) (lf 15369543845)) (lf 3342681)) (node (node (lf 88859811120685952352403462) (lf 123158993305676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980235) (lf 1130531063107223622) (lf 13758980235) (lf 13758980235)) (node (lf 7449976937) (lf 8781541981979301953572) (lf 7449976937) (lf 7449976937)) (lf 123156241842200)) (node (node (lf 1369129474381430828) (lf 963869282075738164) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1098999269653250196) (lf 1153055654421626892) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248886969) (lf 1153055656837546032) (lf 17248886969) (lf 17248886969)) (lf 1144008874291871788))) (node (node (node (lf 1006739467) (lf 963864884028997656) (lf 1006739467) (lf 1006739467)) (node (lf 1515701) (lf 140754333892628) (lf 1515701) (lf 1515701)) (node (lf 6510223393) (lf 7674584207470803320854) (lf 6510223393) (lf 6510223393)) (lf 3309863)) (node (node (lf 31338296188951) (lf 112161729380396) (lf 31338296188951) (lf 31338296188951)) (node (lf 11806208975238779568160) (lf 140754334040102) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 1071964470836232224) (lf 16040911015) (lf 16040911015)) (lf 3342697)) (node (node (lf 1908913) (lf 810742495758942252) (lf 1908913) (lf 1908913)) (node (lf 130306155323533) (lf 140754334384208) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224480056519836713138) (lf 9076590809066900946982) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 954852741669879836)) (node (node (lf 16308936883) (lf 9298167919530025418806) (lf 16308936883) (lf 16308936883)) (node (lf 6510272585) (lf 1153011674090078222) (lf 6510272585) (lf 6510272585)) (node (lf 114852565098911132447113276) (lf 8781695115361749106744) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 1135006073083625524))) (node (node (node (lf 13758734477) (lf 1008911876090232856) (lf 13758734477) (lf 13758734477)) (node (lf 1564843) (lf 137999849668640) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 1153029266813255702) (lf 1925349) (lf 1925349)) (lf 3359035)) (node (node (lf 85837127663781805736280076) (lf 100067638165556) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 1130534360165761072) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 1062977062656868384) (lf 1941613) (lf 1941613)) (lf 3219847)) (node (node (lf 59926403915789) (lf 8265060173910305767468) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 140754334679156) (lf 1712209) (lf 1712209)) (node (lf 139104664461493) (lf 1153051258119880742) (lf 139104664461493) (lf 139104664461493)) (lf 1597512)) (node (node (lf 99517816152213) (lf 9371954907919625748556) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608356753915930) (lf 675621310113693716) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445881521099734106302) (lf 8707908145663846449220) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 1135012667535679552))) (node (node (node (lf 10134659219) (lf 112160655638556) (lf 10134659219) (lf 10134659219)) (node (lf 4094074909) (lf 1130494776941264932) (lf 4094074909) (lf 4094074909)) (node (lf 7852597349) (lf 936838887815544864) (lf 7852597349) (lf 7852597349)) (lf 3162439)) (node (node (lf 1400995) (lf 139650191573046) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 140754334187576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1135037413930401964) (lf 7305703376888051138596) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 1335320)) (node (node (lf 61026184060967) (lf 963865983540854830) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 7231916387398939181068) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 1153029268558086192) (lf 16577781943) (lf 16577781943)) (lf 878297596391964716)) (node (node (lf 65424633159703) (lf 1130531059214909452) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 8560081965106489327636) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 1153049061244076102) (lf 3285391) (lf 3285391)) (lf 1144026466477916236)))) (node (node (node (node (lf 1335443) (lf 12214255640) (lf 1335443) (lf 1335443)) (node (lf 1405158271937331252) (lf 1130538755930636302) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 16980353181) (lf 9076861015148939018260) (lf 16980353181) (lf 16980353181)) (lf 3522845)) (node (node (lf 47832447000599) (lf 7822338307344378200092) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341879) (lf 1130511269750145062) (lf 8523341879) (lf 8523341879)) (node (lf 7047274567) (lf 140749299908640) (lf 7047274567) (lf 7047274567)) (lf 3375457)) (node (node (lf 127005875364007) (lf 123159530176596) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 1130534361642156102) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944113) (lf 8707800041680603316260) (lf 7449944113) (lf 7449944113)) (lf 139648916504600)) (node (node (lf 12953460911) (lf 9298077846437966217268) (lf 12953460911) (lf 12953460911)) (node (lf 7986667543) (lf 1062927584633028622) (lf 7986667543) (lf 7986667543)) (node (lf 140753864818872) (lf 8707746009480191049784) (lf 140753864818872) (lf 140753864818872)) (lf 95668450951214))) (node (node (node (lf 1155085) (lf 1008901980485435416) (lf 1155085) (lf 1155085)) (node (lf 499739) (lf 1130500273559961622) (lf 499739) (lf 499739)) (node (lf 123709958095056) (lf 1153012774138593302) (lf 123709958095056) (lf 123709958095056)) (lf 3457325)) (node (node (lf 2214797333) (lf 138550008840236) (lf 2214797333) (lf 2214797333)) (node (lf 141300197695665) (lf 1130504673351368752) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908841) (lf 936857579513495584) (lf 1908841) (lf 1908841)) (lf 3457393)) (node (node (lf 3154485291) (lf 9297969755648862617644) (lf 3154485291) (lf 3154485291)) (node (lf 8707800064226900869260) (lf 1130534363923857512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13724904574675183108148) (lf 8707691956389057855526) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 1144000075715338268)) (node (node (lf 8929043885775664726162) (lf 8265096213702441074752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510256153) (lf 7305739393590442262542) (lf 6510256153) (lf 6510256153)) (node (lf 9445872513900345000124) (lf 1153051259327840312) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 1008906383028650038))) (node (node (node (lf 1215997189164187654) (lf 1135019264605519896) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1466523) (lf 138000520839200) (lf 1466523) (lf 1466523)) (node (lf 1925351) (lf 9076734915458884042774) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 990895282651873428) (lf 116560312827956) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 46734412161093) (lf 1130538758212337712) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315497005) (lf 1071986461069115424) (lf 7315497005) (lf 7315497005)) (lf 3441021)) (node (node (lf 130304007577741) (lf 9371909854331165917228) (lf 130304007577741) (lf 130304007577741)) (node (lf 663625) (lf 738667307118886924) (lf 663625) (lf 663625)) (node (lf 69826975260759) (lf 8560118009296671146032) (lf 69826975260759) (lf 69826975260759)) (lf 14228414548)) (node (node (lf 9002857885867424759972) (lf 129752774959212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056413) (lf 828743699054985236) (lf 2056413) (lf 2056413)) (node (lf 17249067261) (lf 9076861041537218084932) (lf 17249067261) (lf 17249067261)) (lf 116559171977288))) (node (node (node (lf 14161207443) (lf 138548935098396) (lf 14161207443) (lf 14161207443)) (node (lf 8389107741) (lf 882795697320525860) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 140748494503968) (lf 7315693605) (lf 7315693605)) (lf 3375437)) (node (node (lf 10773348923200854310916) (lf 117660629778496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4899528773) (lf 1130517868833275972) (lf 4899528773) (lf 4899528773)) (node (lf 1040495) (lf 7305739405685070168100) (lf 1040495) (lf 1040495)) (lf 107213926793240)) (node (node (lf 131403519221927) (lf 9371909855430677545006) (lf 131403519221927) (lf 131403519221927)) (node (lf 7852433477) (lf 7305739392490930634764) (lf 7852433477) (lf 7852433477)) (node (lf 140204310323383) (lf 8781541988576371720240) (lf 140204310323383) (lf 140204310323383)) (lf 864785690951942188)) (node (node (lf 135802102669463) (lf 140747891376140) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321693) (lf 7305739396888977145876) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 1153052359779008582) (lf 3547567) (lf 3547567)) (lf 1008923975214694486)))) (node (node (node (node (lf 2483200005) (lf 14227767320) (lf 2483200005) (lf 2483200005)) (node (lf 106115288719541) (lf 1130500273425743892) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523620447) (lf 891795194289324054) (lf 8523620447) (lf 8523620447)) (lf 3227941)) (node (node (lf 12215050386) (lf 8265096193911231774748) (lf 12215050386) (lf 12215050386)) (node (lf 17114341567) (lf 1130531060959739942) (lf 17114341567) (lf 17114341567)) (node (lf 7986798631) (lf 1062950674377408544) (lf 7986798631) (lf 7986798631)) (lf 3514795)) (node (node (lf 1450151) (lf 138552827412566) (lf 1450151) (lf 1450151)) (node (lf 59928551661581) (lf 140754334302278) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315529777) (lf 1153035864822644772) (lf 7315529777) (lf 7315529777)) (lf 13087506460)) (node (node (lf 1450157) (lf 9371954894725486215220) (lf 1450157) (lf 1450157)) (node (lf 1108007568553951430) (lf 6125057700878335901710) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089211) (lf 8560181064089500958776) (lf 2089211) (lf 2089211)) (lf 1135002774548742190))) (node (node (node (lf 9887797121271134789636) (lf 1008905279020367896) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 417835) (lf 1130533258909286422) (lf 417835) (lf 417835)) (node (lf 140752589652176) (lf 8707655918795945803798) (lf 140752589652176) (lf 140752589652176)) (lf 3244337)) (node (node (lf 237595) (lf 105564793733166) (lf 237595) (lf 237595)) (node (lf 1153027620231151792) (lf 1130512369932877872) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1908967) (lf 1098987168514752544) (lf 1908967) (lf 1908967)) (lf 3342709)) (node (node (lf 11745452171) (lf 864785691287486508) (lf 11745452171) (lf 11745452171)) (node (lf 7449747527) (lf 1071986464089030764) (lf 7449747527) (lf 7449747527)) (node (lf 16443662517) (lf 8560172046994641551398) (lf 16443662517) (lf 16443662517)) (lf 13087653934)) (node (node (lf 64324987412517) (lf 954875276826345544) (lf 64324987412517) (lf 64324987412517)) (node (lf 1549291054145634328) (lf 8560172033800502018062) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 14093884496544902529118) (lf 8560181070686570725444) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 918839882200670272))) (node (node (node (lf 1450127) (lf 1144031961552699416) (lf 1450127) (lf 1450127)) (node (lf 2056347) (lf 108862053597216) (lf 2056347) (lf 2056347)) (node (lf 1990891) (lf 1153049058022850582) (lf 1990891) (lf 1990891)) (lf 3506497)) (node (node (lf 53328528777241) (lf 139650057355316) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377247941) (lf 1130511270958104632) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307900154029) (lf 1108016358136594464) (lf 130307900154029) (lf 130307900154029)) (lf 3359103)) (node (node (lf 8707709976289488486564) (lf 8264952088618760306734) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 936825693675978764) (lf 6510223433) (lf 6510223433)) (node (lf 13798732086115580952630) (lf 1153022671488221232) (lf 13798732086115580952630) (lf 13798732086115580952630)) (lf 15033720928)) (node (node (lf 9002857885867424645268) (lf 747682759690207244) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056415) (lf 1062930883167911956) (lf 2056415) (lf 2056415)) (node (lf 17249067201) (lf 8560226107782356140102) (lf 17249067201) (lf 17249067201)) (lf 138549404860488))) (node (node (node (lf 46732801155093) (lf 8264916049926136627228) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980123837) (lf 1130531060825522212) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 1062940778772611104) (lf 15906709733) (lf 15906709733)) (lf 3490125)) (node (node (lf 15369412773) (lf 13690830920) (lf 15369412773) (lf 15369412773)) (node (lf 5436416069) (lf 1071964473856475204) (lf 5436416069) (lf 5436416069)) (node (lf 140203773485231) (lf 1153022670682914852) (lf 140203773485231) (lf 140203773485231)) (lf 105564055535640)) (node (node (lf 8781442908838841073806) (lf 7527091336166825705524) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726246480931749908) (lf 8560172032700990390284) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896681) (lf 8707800048277673082928) (lf 16577896681) (lf 16577896681)) (lf 918841537910636588)) (node (node (lf 135801968320663) (lf 747682759824424974) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369933) (lf 1153022669609173012) (lf 8389369933) (lf 8389369933)) (node (lf 3293453) (lf 1153052360450097232) (lf 3293453) (lf 3293453)) (lf 1144052852273938499)))) (node (node (node (node (lf 4764852231) (lf 17046683672) (lf 4764852231) (lf 4764852231)) (node (lf 12953526455) (lf 1130533258775068692) (lf 12953526455) (lf 12953526455)) (node (lf 15101321431) (lf 1107967979624333334) (lf 15101321431) (lf 15101321431)) (lf 3162407)) (node (node (lf 117659959222418) (lf 98967589650476) (lf 117659959222418) (lf 117659959222418)) (node (lf 1581121) (lf 1130534359494672422) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 891820483057057824) (lf 15638257863) (lf 15638257863)) (lf 3178857)) (node (node (lf 1515685) (lf 139654889193596) (lf 1515685) (lf 1515685)) (node (lf 130305886871749) (lf 1130533262801600592) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986913395) (lf 6789194543922755797030) (lf 7986913395) (lf 7986913395)) (lf 810737553593761820)) (node (node (lf 3691421747) (lf 1144014369366540342) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553853078) (lf 7674584203072756809742) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020088513050675347548) (lf 1153030368606601272) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 98966985834548))) (node (node (node (lf 95118293049483) (lf 1135007169977434136) (lf 95118293049483) (lf 95118293049483)) (node (lf 1548459) (lf 140754333909014) (lf 1548459) (lf 1548459)) (node (lf 827427) (lf 8781478923887937257494) (lf 827427) (lf 827427)) (lf 3424567)) (node (node (lf 1269899) (lf 117659421818926) (lf 1269899) (lf 1269899)) (node (lf 581699) (lf 1130531061630828592) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 1062963868517138464) (lf 15906726091) (lf 15906726091)) (lf 3309943)) (node (node (lf 59926403964965) (lf 963864884029227052) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920488879407054918) (lf 140754334613612) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16980549813) (lf 1153030367398641702) (lf 16980549813) (lf 16980549813)) (lf 12885450816)) (node (node (lf 64324987297813) (lf 8265096220299510841420) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007709) (lf 8781695092272004923406) (lf 1007709) (lf 1007709)) (node (lf 115457101795695841518534718) (lf 8560226106682844512324) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 963875884313002048))) (node (node (node (lf 14027202701) (lf 98966515908636) (lf 14027202701) (lf 14027202701)) (node (lf 4362575917) (lf 138004682096672) (lf 4362575917) (lf 4362575917)) (node (lf 1990819) (lf 747687700647411744) (lf 1990819) (lf 1990819)) (lf 3195205)) (node (node (lf 303139) (lf 116560447045686) (lf 303139) (lf 303139)) (node (lf 125358554259650) (lf 1130533261190987832) (lf 125358554259650) (lf 125358554259650)) (node (lf 139104127393965) (lf 7674593222366639472676) (lf 139104127393965) (lf 139104127393965)) (lf 3473791)) (node (node (lf 8707709976289488437388) (lf 8264961095818015064110) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430150867) (lf 6789140486433576091660) (lf 14430150867) (lf 14430150867)) (node (lf 17114783975) (lf 8707746005082144538672) (lf 17114783975) (lf 17114783975)) (lf 16912449603)) (node (node (lf 31339772698647) (lf 891797947766325260) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728667) (lf 140747420729364) (lf 1728667) (lf 1728667)) (node (lf 141304224555201) (lf 9076734941847163109446) (lf 141304224555201) (lf 141304224555201)) (lf 1008918477656555596))) (node (node (node (lf 117108525670547) (lf 8264952078723155656732) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 1130537657895387172) (lf 12684992669) (lf 12684992669)) (node (lf 15906676933) (lf 828759092217905184) (lf 15906676933) (lf 15906676933)) (lf 3391829)) (node (node (lf 10846928735012479320070) (lf 16912449608) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101532530700077023300) (lf 140754334285892) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407344877742) (lf 1153029267752779812) (lf 131407344877742) (lf 131407344877742)) (lf 112161125400600)) (node (node (lf 35737416622125) (lf 7822284277342989189172) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653364932) (lf 8781695091172493295628) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577798329) (lf 8781713125362212110384) (lf 16577798329) (lf 16577798329)) (lf 1008900885470511148)) (node (node (lf 9076626847213796245654) (lf 1130504671069667342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305037) (lf 7674737328758622568468) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 1153051262549065832) (lf 3162391) (lf 3162391)) (lf 85766739034136))))) (node (node (node (node (node (lf 155659) (lf 11543085080) (lf 155659) (lf 155659)) (node (lf 35737953558553) (lf 1062934733740933134) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832803997) (lf 8707908119275567382548) (lf 14832803997) (lf 14832803997)) (lf 3440925)) (node (node (lf 954862087519248530) (lf 8265006121918684200988) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362592311) (lf 1130500274633703462) (lf 4362592311) (lf 4362592311)) (node (lf 9003074085041038983332) (lf 1071953475719790624) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391835)) (node (node (lf 12282355879) (lf 138552156323916) (lf 12282355879) (lf 12282355879)) (node (lf 15772246155) (lf 1062958374113345606) (lf 15772246155) (lf 15772246155)) (node (lf 7449976913) (lf 9076689887159191650340) (lf 7449976913) (lf 7449976913)) (lf 123158389325848)) (node (node (lf 11879702701) (lf 1135006070465953844) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 738668406630514702) (lf 1761367) (lf 1761367)) (node (lf 140753999134904) (lf 7305793459875714990136) (lf 140753999134904) (lf 140753999134904)) (lf 810743601377476654))) (node (node (node (lf 9597722763) (lf 1008900880973791256) (lf 9597722763) (lf 9597722763)) (node (lf 1581241) (lf 137998775877654) (lf 1581241) (lf 1581241)) (node (lf 12986944728738600452128) (lf 9076536757075279380502) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3326247)) (node (node (lf 2214797335) (lf 116559775957036) (lf 2214797335) (lf 2214797335)) (node (lf 11806208975238779502624) (lf 828759092217905179) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16577781959) (lf 1098986069003108384) (lf 16577781959) (lf 16577781959)) (lf 3285391)) (node (node (lf 1908921) (lf 7527082324569524437036) (lf 1908921) (lf 1908921)) (node (lf 130306960629957) (lf 1062977065811017832) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007157) (lf 1153018272770555942) (lf 2007157) (lf 2007157)) (lf 1008895937198424092)) (node (node (lf 12282388627) (lf 9371954895824997842998) (lf 12282388627) (lf 12282388627)) (node (lf 6510272537) (lf 1153012773601722382) (lf 6510272537) (lf 6510272537)) (node (lf 141304224719085) (lf 8781713129760258621496) (lf 141304224719085) (lf 141304224719085)) (lf 1144013272338382900))) (node (node (node (lf 112711552966797) (lf 116553870278680) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564827) (lf 96760244731931) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 7674737329858134196246) (lf 1990885) (lf 1990885)) (lf 3391803)) (node (node (lf 85837127663780156267462668) (lf 105565196386356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 1098975076504469552) (lf 1663171) (lf 1663171)) (node (lf 68726792478765) (lf 1071984262045827104) (lf 68726792478765) (lf 68726792478765)) (lf 3375485)) (node (node (lf 90673421238059478307651620) (lf 9298077842039919706156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510223437) (lf 140754334695542) (lf 6510223437) (lf 6510223437)) (node (lf 139104664330421) (lf 1153055656166457382) (lf 139104664330421) (lf 139104664330421)) (lf 13691543628)) (node (node (lf 134702591025301) (lf 9372081008709192351820) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827037) (lf 6493929535256949604372) (lf 1827037) (lf 1827037)) (node (lf 9445881521099733975230) (lf 8781695121958818873412) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 1144019869408149568))) (node (node (node (lf 12013707411) (lf 116558702215196) (lf 12013707411) (lf 12013707411)) (node (lf 8389107765) (lf 792723704772952100) (lf 8389107765) (lf 8389107765)) (node (lf 7047258181) (lf 1062939679260966944) (lf 7047258181) (lf 7047258181)) (lf 3260743)) (node (node (lf 1466531) (lf 12885491776) (lf 1466531) (lf 1466531)) (node (lf 14362927298) (lf 891820488761327684) (lf 14362927298) (lf 14362927298)) (node (lf 9298226494919463764140) (lf 7674638258362913259556) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 548888)) (node (node (lf 61026184060943) (lf 1144009971320029230) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309182611) (lf 7305703363693911605260) (lf 16309182611) (lf 16309182611)) (node (lf 16577650871) (lf 7674737344151785357360) (lf 16577650871) (lf 16577650871)) (lf 810742501865848876)) (node (node (lf 93696104730989123407855638) (lf 1062934733606715404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321749) (lf 8707655917696434176020) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 8781713137456840015942) (lf 3350935) (lf 3350935)) (lf 1144026463994478659)))) (node (node (node (node (lf 106663500726410) (lf 12885426200) (lf 106663500726410) (lf 106663500726410)) (node (lf 1405154423445291032) (lf 1130493676355878932) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1826911) (lf 792716001010778134) (lf 1826911) (lf 1826911)) (lf 3211553)) (node (node (lf 84023517546404981246148614) (lf 8265060165114212745244) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341871) (lf 1130512369261789222) (lf 8523341871) (lf 8523341871)) (node (lf 7047274535) (lf 882806686598234144) (lf 7047274535) (lf 7047274535)) (lf 3408225)) (node (node (lf 1035927981531652258) (lf 138552693194836) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928820162629) (lf 1130537660177088582) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449747505) (lf 8781587017975575740452) (lf 7449747505) (lf 7449747505)) (lf 139646432993304)) (node (node (lf 1450159) (lf 7896161325630509187124) (lf 1450159) (lf 1450159)) (node (lf 65426780905495) (lf 1071934784021987342) (lf 65426780905495) (lf 65426780905495)) (node (lf 1024123) (lf 9002893914660080746552) (lf 1024123) (lf 1024123)) (lf 107214061240366))) (node (node (node (lf 42334217805837) (lf 1135002771930857496) (lf 42334217805837) (lf 42334217805837)) (node (lf 516147) (lf 1130504671606538262) (lf 516147) (lf 516147)) (node (lf 140752589668572) (lf 6789194535126662774806) (lf 140752589668572) (lf 140752589668572)) (lf 3359023)) (node (node (lf 3825410069) (lf 139649520484396) (lf 3825410069) (lf 3825410069)) (node (lf 869299194305118384) (lf 882802294390292528) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274569) (lf 1044943972181000224) (lf 7047274569) (lf 7047274569)) (lf 3482023)) (node (node (lf 11745468587) (lf 7084369473998944649260) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132620) (lf 1130537662458789992) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13724936101521842143284) (lf 1153022670817132582) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 11544059948)) (node (node (lf 1482805) (lf 8265105220901695832128) (lf 1482805) (lf 1482805)) (node (lf 5704851481) (lf 8707691943194918322190) (lf 5704851481) (lf 5704851481)) (node (lf 9445872513899808129212) (lf 1153052358839484472) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 1135007172595253302))) (node (node (node (lf 11745222795) (lf 963886874261880856) (lf 11745222795) (lf 11745222795)) (node (lf 2056371) (lf 138001057775648) (lf 2056371) (lf 2056371)) (node (lf 1990887) (lf 1153035863883120662) (lf 1990887) (lf 1990887)) (lf 3375425)) (node (node (lf 990895282651873420) (lf 117659824472116) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681079912863791333380) (lf 140749299908635) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792233005) (lf 1099008059235991584) (lf 68726792233005) (lf 68726792233005)) (lf 3473789)) (node (node (lf 130304812884133) (lf 9298167914032467279916) (lf 130304812884133) (lf 130304812884133)) (node (lf 794705) (lf 792710503452639244) (lf 794705) (lf 794705)) (node (lf 69826975031351) (lf 8707691961886615994416) (lf 69826975031351) (lf 69826975031351)) (lf 14227767363)) (node (node (lf 9002857885867424759956) (lf 698136016963354636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810587) (lf 882786895388737556) (lf 1810587) (lf 1810587)) (node (lf 141304359002337) (lf 1153051260133146692) (lf 141304359002337) (lf 141304359002337)) (lf 116561319460936))) (node (node (node (lf 1220629) (lf 139648446742556) (lf 1220629) (lf 1220629)) (node (lf 12953559221) (lf 891802896575283236) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 792724797103849504) (lf 7852564549) (lf 7852564549)) (lf 3391821)) (node (node (lf 10773348927598900822020) (lf 123158187999296) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259987013) (lf 1044942876092203076) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523735087) (lf 7674674287159932289060) (lf 8523735087) (lf 8523735087)) (lf 107214061027352)) (node (node (lf 131403384938639) (lf 9298167915131978907694) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704818709) (lf 8707691942095406694412) (lf 5704818709) (lf 5704818709)) (node (lf 140204310192311) (lf 9002902917461288992816) (lf 140204310192311) (lf 140204310192311)) (lf 94568939323436)) (node (node (lf 135801968418967) (lf 140754333827084) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241820749) (lf 8560117993903508357140) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 1153055658313941062) (lf 3178765) (lf 3178765)) (lf 1135024764781297750)))) (node (node (node (node (lf 4630683653) (lf 14362001432) (lf 4630683653) (lf 4630683653)) (node (lf 12416639157) (lf 1130504671472320532) (lf 12416639157) (lf 12416639157)) (node (lf 778327) (lf 936831191234117654) (lf 778327) (lf 778327)) (lf 3260709)) (node (node (lf 14362534034) (lf 9298167905236374257692) (lf 14362534034) (lf 14362534034)) (node (lf 12819292335) (lf 1062940781927301158) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 1071957873766367264) (lf 6912794663) (lf 6912794663)) (lf 3539297)) (node (node (lf 1515687) (lf 139652339056726) (lf 1515687) (lf 1515687)) (node (lf 100344827939109294114947140) (lf 1044949473161969744) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047094321) (lf 9003074047650059616292) (lf 7047094321) (lf 7047094321)) (lf 774708756574732316)) (node (node (lf 12953460909) (lf 7896071254737473241142) (lf 12953460909) (lf 12953460909)) (node (lf 999917328870719638) (lf 6493992582353198022670) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056435) (lf 8707755016679445807160) (lf 2056435) (lf 2056435)) (lf 819754099167117364))) (node (node (node (lf 10537246859) (lf 1135006070465789976) (lf 10537246859) (lf 10537246859)) (node (lf 94905178124558540946620442) (lf 1130534358420930582) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 843877) (lf 9076590800270807924758) (lf 843877) (lf 843877)) (lf 3391797)) (node (node (lf 221195) (lf 11677532206) (lf 221195) (lf 221195)) (node (lf 1153027620231119024) (lf 936845489918836784) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1908965) (lf 1107994367903711264) (lf 1908965) (lf 1908965)) (lf 3162487)) (node (node (lf 15772016811) (lf 8265006130714777223212) (lf 15772016811) (lf 15772016811)) (node (lf 5436399631) (lf 1130534364192292972) (lf 5436399631) (lf 5436399631)) (node (lf 139104664576181) (lf 1153029267886997542) (lf 139104664576181) (lf 139104664576181)) (lf 12080930868)) (node (node (lf 31339638464533) (lf 1135023662652096584) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549285556453179416) (lf 1153029266276384782) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 14093884496544902529086) (lf 8707755023276515573828) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 918841539252813888))) (node (node (node (lf 1712271) (lf 1135030259721961496) (lf 1712271) (lf 1712271)) (node (lf 9224227824150015983770) (lf 138001997414432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925315) (lf 9076861016248450646038) (lf 1925315) (lf 1925315)) (lf 3522881)) (node (node (lf 53330676293661) (lf 105565330604086) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026937276964839618) (lf 1130512370469748792) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 139104127590605) (lf 140753461166112) (lf 139104127590605) (lf 139104127590605)) (lf 3383707)) (node (node (lf 8707655931444491223180) (lf 7084369475098456277038) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206733) (lf 1062926485121400844) (lf 15101206733) (lf 15101206733)) (node (lf 17114783987) (lf 7305793455477668479024) (lf 17114783987) (lf 17114783987)) (lf 15033172035)) (node (node (lf 1499191) (lf 1130494775330652172) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 1071938082556870676) (lf 1826971) (lf 1826971)) (node (lf 141304358772929) (lf 8707800060372300988486) (lf 141304358772929) (lf 141304358772929)) (lf 139646433034307))) (node (node (node (lf 46732801187861) (lf 8264925057125391384604) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 1062939682415673380) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 1071947978161569824) (lf 16443580645) (lf 16443580645)) (lf 3359055)) (node (node (lf 125906229502117) (lf 14227767368) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 1130534361507938372) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773452463) (lf 7305793448880598712356) (lf 140203773452463) (lf 140203773452463)) (lf 107215269134360)) (node (node (lf 8781505959783715651726) (lf 7896026217641687826484) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 117112149942421) (lf 8560181039900245147660) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896633) (lf 1153035865627951152) (lf 16577896633) (lf 16577896633)) (lf 954857689941966892)) (node (node (lf 7010591510958326464662) (lf 1130494775464869902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241755165) (lf 7305793440084505690132) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 1153055658985029712) (lf 3162383) (lf 3162383)) (lf 10469212184)))) (node (node (node (node (lf 2617434119) (lf 864785690750451736) (lf 2617434119) (lf 2617434119)) (node (lf 1515703) (lf 1130534358286712852) (lf 1515703) (lf 1515703)) (node (lf 17114603743) (lf 140747554947094) (lf 17114603743) (lf 17114603743)) (lf 3211559)) (node (node (lf 18143619768341) (lf 100067101294636) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737953509409) (lf 1130537658029604902) (lf 35737953509409) (lf 35737953509409)) (node (lf 15638257831) (lf 936856480001851424) (lf 15638257831) (lf 15638257831)) (lf 3211625)) (node (node (lf 15637880997) (lf 783720897994670124) (lf 15637880997) (lf 15637880997)) (node (lf 121510062301381) (lf 1130534362313244752) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852679219) (lf 7231916401692590342182) (lf 7852679219) (lf 7852679219)) (lf 864780749122306076)) (node (node (lf 7717969971) (lf 8265060179407863906358) (lf 7717969971) (lf 7717969971)) (node (lf 6510272597) (lf 8560027918612425900046) (lf 6510272597) (lf 6510272597)) (node (lf 14020088513050675347516) (lf 8560226100085774745656) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 918833290969448500))) (node (node (node (lf 112711552835723) (lf 105557948629016) (lf 112711552835723) (lf 112711552835723)) (node (lf 1548443) (lf 90170355646496) (lf 1548443) (lf 1548443)) (node (lf 942183) (lf 1153022669743390742) (lf 942183) (lf 942183)) (lf 3178809)) (node (node (lf 1286173) (lf 123156980039726) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 1062946279485440048) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 1071971067906097184) (lf 16040943819) (lf 16040943819)) (lf 3342711)) (node (node (lf 26941055082509) (lf 1008900880974020652) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920481182422974478) (lf 1130538762373087342) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16443547861) (lf 1153035864956862502) (lf 16443547861) (lf 16443547861)) (lf 13087801408)) (node (node (lf 93089501971846011145191444) (lf 9298113888429124780108) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 761883) (lf 1153049057485979662) (lf 761883) (lf 761883)) (node (lf 141304358953199) (lf 9002947964452679057476) (lf 141304358953199) (lf 141304358953199)) (lf 1008911880586788928))) (node (node (node (lf 1712305) (lf 100066027552796) (lf 1712305) (lf 1712305)) (node (lf 4362575901) (lf 138005084799008) (lf 4362575901) (lf 4362575901)) (node (lf 8929278100447367282850) (lf 792723697592205344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227973)) (node (node (lf 319523) (lf 117659958689846) (lf 319523) (lf 319523)) (node (lf 1026937276964839618) (lf 1130534360702631992) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1135037413930598604) (lf 1153012775078117412) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3506559)) (node (node (lf 1433647) (lf 864786790799114286) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 7674584201973245181964) (lf 16309199059) (lf 16309199059)) (node (lf 17114783959) (lf 8781532981377116962864) (lf 17114783959) (lf 17114783959)) (lf 17046986878)) (node (node (lf 65424767508519) (lf 1130512367516958732) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056395) (lf 7674584206371291693076) (lf 2056395) (lf 2056395)) (node (lf 17248821441) (lf 1153035867104346182) (lf 17248821441) (lf 17248821441)) (lf 1008918479804039244))) (node (node (node (lf 117110136348821) (lf 9297969746852769595420) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091053) (lf 1130538757407031332) (lf 16980091053) (lf 16980091053)) (node (lf 15906676901) (lf 891809487940616224) (lf 15906676901) (lf 15906676901)) (lf 3424597)) (node (node (lf 10847144912193109418018) (lf 17046683720) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 630859) (lf 936857584546742342) (lf 630859) (lf 630859)) (node (lf 139654017663150) (lf 7674737337554715590692) (lf 139654017663150) (lf 139654017663150)) (lf 112155286855704)) (node (node (lf 3288719405) (lf 7896071253637961613364) (lf 3288719405) (lf 3288719405)) (node (lf 990909030104334484) (lf 1153049057351761932) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17248985321) (lf 9076861030542101807152) (lf 17248985321) (lf 17248985321)) (lf 1008913530458210348)) (node (node (lf 9076653869361651826838) (lf 882790748645785614) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980386013) (lf 8560181044298291658772) (lf 16980386013) (lf 16980386013)) (node (lf 3277079) (lf 1153052362060709992) (lf 3277079) (lf 3277079)) (lf 918820090991050776))))))
set_option maxRecDepth 524288 in
private def p24577 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf424b8f291eb7077479b438587160b921c1c38307920e127a3c0231e8d3d062a9851d1e813d6613881529eaf2f7c7aac0ad18c93d4e0538c6483db0e1c1c481ed01310b7616182dc9ea302c46324f299e520b927a7c40701953d361ec83d307293d2e6778ce718ca0a7c41f82af1c3209cc3fe8f1501822f7a7a4c23d02e117f636185fc887b10f421b86bd83ba040a35bc2c30d7910ee21d8439086e0e3c0ff81e10cd21adc2a94f479e5e3ca4776c0df1dd93cee0ef81dd1e76344a7a2c45108a6003a7a1c2bd03ca07fc79b8f299e5219a235ec32905b5155e2ab845e8d6f1a2c35e408f8d861ada001c003011d3d06688857f1a293bb624a8eec9e7f12ec2714f3d897613f279acf3504213cee1c98c249e73161468a4555826e095a2a8c555087e154279bc0df092e040a79ac29f18c93cce0b181009e63057c0284f2f857a124c1c482e49e5b15e468a4f2b83ca15ec6894f298d161892793c46309653c96250857108aa140a791ced70d3907b60f68d129e4305940804f1f857611bc1b682d0873b0b1416e439b87360f441ce4f1d86ba0e62290c5210902117a765c36f05a138961618e248d73079405041ff89260e3c17241fd83fa090c0ff45f981ba3b2a050c0df0141075606f81630202013431086b90bf10286247801f0205018e06f806301420774081808f0c461a9c2ff41d183aa08ec0e84f1b87f63c6620e842c9e2f0f341e382990b8d3a9e2b08ea6978b3c5c5e680a917893c5e05780a318213c56032808089d30fec21644e589d211142724f138d9e18b6357862c9e2312342594f0f9a2a15cc6884f0d86ee0f8a785c80f1016080c4064f09852e07da783c45d001d3c1603280969e0711f419484e881db0374008814501d93c0603280849dff13b46c14ef780fa3bda087c4a9021d3bf62ef8432886b089c15b4433886a0f1c2194efb8dc2192e11b86590c95079e0f38ef98db618f6360863c9def101c06640cf8172033a77ac227055d3bce2e0829309f50d7e1af85248d631b143584ef18b7e13e2777c0e50262003a776c1df02053bae14982ae9dd3057c27e4ee7857a008c1724ee58c2e1ace35386b29dc7038c252845e8c6b1ae431a4ee18a021a7276fcae1036e288233fc6c10cfd387e2c78e1e8a47117c2cb852307c53b7614482a29db709842cf4ed987d61672167c2bb059d3b5e36186649dab0f3c1f0832a9da70374076459f8b1e167a768c17109f916762c7859c9d9f163c133859e9d9b0aec23382f7059d3b2e0db8469002a03ba764c46705f212ca763c20f1d8b1874361863e9d87151c2d64ec180ca020a74dc2891d353afe13584cf0b453af621382a71d771a4c34a86548b5f165414a841f0bae171c250827507fe16bc25d82b89d6b107c75a4eb98b26101429d85b09d6f0fd42648e1e9d6b16542eb82950b913ace20485ae8573164c2d685af0a4211ec22f42b7857208e415b44bf897e0c22758c5950aae171c1e885249d5f109c2dd8e1d0d1939260c48e489d5b0b141c982eb894e0baa755c29b0b953aa623480ec9d4f0a642e24ea58aa610e42594ea38352095a750c403065d3a7e2a185889d3b06840fc4e9b84c20a9a74cc6130c811a0e361869c8bcb179434183b68b9716542e54e978d4e190a74ac2c31d2703840074e9186ba0f8a747c47d064e0b7a746ce8d096528265058a0907c53a36309869e9d17121416d46618d161982309c6c50c253a2624e8e828c37019c12b45e78bce186a015c0bd00553a1e35386829d0b0b141734e83858a0ba2740c4a3095712ac0b94e7d858a39f2711c009012919ee711867a9cff12ec27c4e7d89560ba273dc0e3021d39e603280949adb14146b64e77825e061c0bb4e7580fa003a739c2c505d539c673384269ccb02e47324e6f81c612ac08745f38d7217ca736c275056919de36b86768bf71a9c2fd4e6b8b2616ba32ec6c50cb939a6302868e8bd317a433d462b8d9618aa733c6c90d1d397605c8e5c9ccb102c13980ce9cc7198434586189cc309c47224e0d88163832303c6390d82181a72ec40d1cb917162ca85c49cbf1974362869e9cbb0a040674e5b89761382354c6a90a31396631c86c10d99395e25084f8998b33142848cc69cab04bc0b94e53825e136c07981549ca3113c22a84f89c9f110c22284f89c9b17ac36846d5805a131472246a98daa1b5c35446ad8bd21ab2719c2691c65392e70e86c68b6b164420d84ed0b69392613882ae845708ac0f34e4781ca039c12b4e45825e0562709c59109da384a721c59304fe13742d84e278b1e389a720ce2b054938fe32886058d96181271ece2b054538ee078827702a538e6130825d128118de36586369c6f01bc29383809c6b0b1425182e89c670fe426585a29c630684717c12f04ee095a716c0b507f2030a715c6c90ca138a606780cb04f20212713c3f90b41389624082dc8d331844280c6c30c3913fe27f844d0a01195e37082a30bdb17b432b45e38bc61a642204e238d5e1b72317c6d70c5d38861ae83809c3f14642d186ab0d931b2c3644e1d8dae1b5270dc02d02b138661108e1784de0aba70ac27702a9384e145841b0b7638461538e0f8daa1b5c3274e0d8172011c13e80ce8bd717ac3054e0b869e0aae2098426819b02e406642a9855608a41544e09816a0fb412f80d70185381e10382870551) (q (ReplayFast.packedGroup 6 0x2e8c42585bf08651ade74280630d6e13fc03184250162212c2e984328d770cdc19a8ba08d270494742869300c51ade5cd83391a091abe1e883808d4f0bd41788cf68d4b339428b8d008d2b15fc15b469385f60bc4680468b893a39ca0eac01b03a91a262c78eb68d0f02e4714468580463d720a6c2c3029910f600f843c8a430b0c29041ff857a07fa33ac0231eb5037606e8ea88ce7163c75f466f8b263b0a2d7c5af1d69030e05a80c28b4b163c2d240eb81ba03aa077c0dd01dd031605a80c4818f02d406342d385760b4a07ec0df01f90b9615e82e48203037c08040ff81be03fa2dbc5910b6d16f62c885bc8b7316442dc4669830e394a32cc58f1c6516862c785a08b47163c2d145bb8b2216ea306c6590c190f1634a83c48c9b1a5434946498d2a19d2323c68b0cd117d634585f48c731abc33946278d8218e22ffc6cb0bfd08de36582368c3b1b2c33746018d4e1aea2f8c6c50be10f1634483c48bff1a1c1e242378c8e08da2e4c45509c1171e05c8f4e88db008c79b435f8b2e0d7a076c46d01d912fe16384be8b87164c75945b185263922292c5970a4916b62ca85c28b5716542e345a98b2a1722184c2c70611032605c80c8819702e406540d18172034207cc0e101f10b6616182d88987166426145518b2616b21dac5930b550c8e2c985a8835b039c0d642e98b2616c2173c26d1c4d0b6e16182da85af0b0c16b42df85863a2a0f8c4091c85053619182da8123092c12281f880c7053467f8063003a2e74048805305be07c473c8b5f18ca053467f80630046337408b8cef022a02445398bdf015603047a587fd047203220f8c14d19fe018c0118cdd022e0b7c08a8cef003a2e74632805316be02440f880b11e950b7e0a68cff05e6342a0aec35d072905360a682c505d2128c6878f5102ba33ba0a6ce7d058a0ba4251814d19de343c0aecd0b02461434673414d9a163374256820102ba006c0a68b9c82bb3374162809105ce3cec68582e908860e1c7568d13091e3bb435286270c3a0be432686c319f21a1435f863f073a154c2a8821106d214742d9829d076a344468a84230209055e17c8e5e829b015409441058a761782081c48f01be3b8408140918122309408280211cfa33fa082c2df012102860ab823d02b902466128f530c92309466e801f1a16123c06f80a11a260e3404885ff0c021a9c32686230d7e04140a685508c93309466e81e51a2602867a080a085d7129c74140a1984a337400f80631a1633bc0ee80a10c461a9c2ff80a901220b141c3838d05d6344a16fce7d00c507ae25d84de80c7018c7ab8649184a342c539806503d61184232846308ce34446868cf906f60b0c04182df1d1e0ca471441eb8c9230940328d0b19fe0bcc0f58683891a3cd43418f108c93342c67f82f303d6018c05486491e863c0c677466588fa1ada324c0df091a0af4788869d0d8618743328f610205182e14b8e308877182c11b86950c9107ae66e806308762f7c7948f5303d63092794c0631ea233ba340c1af010910ee7aa806283db1934313414d82be16cc27984ff1a1d018e21d8d0b19fe0bcc24682bd029a018c612838b05ca199c35385ff01223cac68a4063829a342c67f82f300c6123415e806503da0b9433286c30d020edc1b48085043239e2321c3c90729053621d8d0b19fe0bcc24682bd19de0534612838b1e521af20a6ccff1a160bcc21d8063091a29cc032864319ce3cd4361869d1d923d8c7938cf91a223434161814d06f63a3c7148ec09e6b037c15e861d0cca3cd4081464380c601946778cff1a160bcc21d8f471a26123415e86431ecd3cd617286a383ae0e1c04c443b99ba045c21d41eb83d639e221dccff00c633bc79a8c251a16123415e82f307160b94334868b0d463c4421d8f671a253cd667f80651e6a19a434586a31ebe04546734f5f9a160bcc2468ec91e223d8c793850d19f211846888d0d1a1e0b0c1bd84bb010a14d47714f359a160bcc24682bd05ca3cbc1c38d1303ea0262787c0651d82003c021840b060a0cba321c69d0d421b0c35386650c860b941c3809903ae3cd2031ccff00c62f7c7878d131e8315ec68a4f0f9a160bcc1c48f2f0cca1b0c34083b706e23da2765c4211d55018e67f8cef17be342c2468ecb19ba3c3c612838b00c53c3e68582f319de3b2c66e8f471a263d04361869d1ec63c3a7a0c0df1a16123415e861d0cca040c7af82e49d972f7c7b58d13095204547a08ce69cbf005c7648e5f1d953dae68582f307123cbc33286c30d020edc1b4837106de34447128cf89d5f10547574ee19dc212ca33ec6cb0cf93b2e15d84671d9505360a685a71a293c3671f82a09e07119468985771a210e1615e8384829b0534781437986f23c327b3cd0b1ece12ca168c2bb05a13a9606f81028d7b037c24786bc821f038c0fa810e8d4b123c06f81030c4e193435286bf1d493da668885811a293d9e2328f0e9e43037c7904f65891e3cca7b1c4651e213d0668585130a1a343468a8d0f1de312ec778469b897a0f8a220c6270882193434d4f39803e018a796c4030701342e7968e891a153cb66858f3919fe342c677811919ba008c24b8f2d1a260e240ef8eed0c4e193435f8f409e5b3cb468545f78d8617da36bc00900a1191636b8645046d3cce06f8f329ec302341724f5f870e075c04d4f5d8716) (ReplayFast.packedGroup 6 0x17741ff85510a4e164405a853d1e6e3a3c29d88c911b223e447b826508320d6c2a780770b7a1b64302867d0bfe031c18683748b4b3e3447f8f8710c6239c13883f9032e177c79b8ea9056e0ad446c88110402088c12288c9033a169447b83fb1d1e026c5cf84ff09da31627c6c8e71e970a5413881971e953e1e4738f870802101c47d8f8b91ee0eb44084f8984ce14a42d04f8784e238a27c2c35707fa10b27c1c12f03160a6c0bb4f8181e2072a7bfc039001d3df60d081ce9edf06747b74f7b89923de61518f779c56168a7bac4ed0d513dce2d183178c920c5a77ccef90b713dc617f83169edf14a472c4f6d883e173c2174f6b833a39661338e590b413d9613e8f649ed3107c2164f6789da16ea7b2c4011c513d8e13683f9098a168a7b0c0f11ebe169c0aa4f5f81e20732754c27103123aa27aec0411cb93d6e29381ce9eaf0ffc7474f5585fe0d025cccb99065d3d4e27786a89ea301140ac4f4f852a3d2e2ea82b48d531aa42dd4f43852208741574f4190c6239c06988109e77132c32c8f13028d3ad62c8854f033a3ad279bc291043a0aca79ac28f116d3cae47388fd1e5309d4759467b8cf60cf231dc0e902a51696133852900ee070431d86270bd61b3406385a5005a13140ac4f2189e616ea787c0710185396672c81c09e0716ec33d83409df7092c0aa4ee9855e3b8612281549d9b0a542eb82b49d8701fc0664ebf8a7a154275bc53b0aa13ad677d85bc9d670644754c29305693a662a785b89d1f10742174e8d84c60fbc0178077018d3a2e1fd842e9c93066415b4e438332177c21a46498c921b42719c30907c538a602080ce9c4f054c70bc13309bd380614882151c2d37ee08381709be310040674de988e624f249fcb81037224fa6e6c0191702398c78f4d7f870e35fa6d5c4970201019e03381ac9aff1b5c04e406980d202025d0c3731741350e24784b29a33123c7644d158c8a18a40a44d119dd20402687c48505b90cce2398332897f11a449e4029805212fa668c4790299315e238893c981b0e1c7394bc189223c825c0c1b908e203ba261c303098524fe74c820e927b004409f8ed29057005c0db80ee9043007c0ee8ea483ab00940ea468180320bbc68780ee8c1f068414b81fa8bdf0f1c1cc401d8d0235fc2f7801c841709dc722401d803a34643408d7f1bd2082c09c860f1bf61234088811d1a8636ac41080230d0235fc79981630c4218d4719818490432f0402b8e288c1f00740908d18841737a400e8d190d0235fc668811d024236ac6fd80b1053e0bcc410883f0b1205fc241882b01f2036e1498e18803b007402b8df101b6014c34080e9014235fc5c0813f127a37a41788cd1084a0b0c307876f127e315c10580ad181a3c1478d8f0f05b124f63408e351afe37c42878e00803b1a046bf801d1bd217be7448e48803b2f0449e8df100b62e0401286811afe04fc00880db003a34446fd8b9b061600cc2f785f50a02186476984371e66390a688c46901ba0bcc687c6130d3e3c4249ecbc1066e37a419c8d148c1f022c6f4839b07160bc449e420b9be2343c41040db81b6315c3078df11c4e082a307c0db18ae373407486811afe016c5c080a119a204fc0538d111041082e6e682f51021036e6e686811afe3a2c5c0805b19a237c417a84251d1a36ac14f80b11d1e183c32080db017e397c1058c0c9cbf00642398e5f036e198c2f380ee84173c5473c81af03ae082a747c01908e619743098e5f05a203bc6068369035e3c02746cdf10d0235fc28b81271bf5036e14f80b101b53a2e3408d7f003211cc09f8ed30c2a18642f986611a22397c16882cf181a0da41888ec11be202fc02b8031004a2f0272fc36f05a1394e17c8e309c9337ec2868d149c8704646a14e33853e3342718c4731da6398c1684e298a2e37c2713c0a719a1199e13882af048a05622f2c385071617943334e25891e17e42348e8c9a2b38d47004d0f85f60bc46878dfa8d0301545e08cd100be01646f88b81024a0454091811b033237ec6a18dab1a320bec00d848f016211a40088681107e040c34f82031a27184c0774d1185f237ec1768d0f9d1237a2686c2791a17102c06646818236346423484b28667006416880ef06d21a02196c32d07960cca683c4a51cf50e1601083849a0b14c422f4cff85220ac267cc13708bd33ce1c6855299df113426f4ce789323cf266ec3d106fd31961be8084984f0a6412b46bd803e1af2612c4a31ce520e605481e1071a20e2611c46709652f7e32e869f1d912e8e23284b29093004c4244ba188de0b425cfc8f9011a23625cec0d911f52e6e23c82da97330f4c2164b9787160e346834b958306384a5c3c37b1c492d7e182802a94e729bc53883e29097308c0f28cf28d4f07740ef8c268d4b1a9c031469380c61a4c74286a5024e212a352c0630d2629cc74286a494e73a14091884b97320cdc67646cb80363d92349c0630d261b2a424c3111d991b2e7428b87066e318a362c47d05b51b0e14b81f88d4b1a94031469380c61a4c08a81191d0a1a963528337172e145c5cf46c1806e003a349c6930d821b0c100812900c61094058884b109210cc19b83890af22e8a361ce8519ca0a7c03184250162212c77e883e8d830d3403146bb8bbe0ada35bc4991cfd1a4e349818f0d6e018c35d833709fe2e547a384250162))) (q (ReplayFast.packedGroup 6 0x2f43b28315155e0b0c007844b05b51f2e4ec8abf07c202ec1e780bd01c23a540078331155e0b1418a8ab30f960bbc0908aba8f072a2c0b189fe8ef727544e789d302c605047dc40b3816608fc12881590f0602ec05e87730282050c4e980e1001e1dec28a89e08ef7015c22b845104a2091c7684773847e09440ac83408ecb02ec05e87730eea003a398c731001d0d0605d80bd059f1cc4167430d85860b3e397800e816708fc12881590f0602ec1eb8247017a279c54b80b3001e0384229845914ee04fc7418b070ede0b8c167877b0c3e184c25f893d164e11c459c84f90abe15fc2d542cf817a125c01182ce816708fc12881590f062a5c4f384eb017a0b0c1628af3160e004c24b8023016629dc09f84731da60c3430840b381660484593430d8a020b3e79981011e62281a059ca97058a2c1c011849705862bcc00989cd04a202cc05c824705de119c4f686610c8e0b44167884905ca0fbc186835b082e17fc33c83410096058c0b8871b005e1d924f6c6250d96145c503805716351e0e05d80bd01c6003c3c189e713da044453b49ed827e1dc63b88119164d1dc61628b0705862bcc17787708f070f3c1f082c306623ef40a0877515f63eec1e783e105860cc40a0877515f608fc264878313d92bee0a082c3047e0f3c18a851315de132457d87838f0615fc1744fbd85863ef40a18775062a29b4089851315dd3ef64e981131f77144c4f14fb9817602f43b28763001d3ede0a089d28cdf101413d866e9f6b00bc0624fb388fa11ec1be4fb187d639042d14faf81ca038c0b84fad87da3c3a2a2c3e9063514de29b854508bd3eae20a88f2897b101c2ec853b1f4d0c2625e83089f53081461d4fa7850215427c6c40d1f193d6e2068f5a9f4709740be8fa29f4b0a6c0bcc55f084216aa0bac179048a05d27d1c12d02913e8608381fc9f3f041c04881729f3b132c0c18c589f37060c2668c589f33060c7cbc4cd1f2b0d2462c4f93883e174c7c8c29b0b513e3e0218e5c9f1717642194f5b85020332065c0430195070629481c08567176c1594f5384ea39aa7a0c5df085d3cde1498191055d3cd626483530d513ca60378f5a9ccb0a441574e4987ea168a68ac12d1a291d060bf8f528c53191431481468cfb14f40e645bd84460aca2dac2271c9116962b085aa881f0fec74741c7881e239c11381c711fa169445184cb04d6103c47385bd056e16d4157828505260a5447f867d0db21b242d186590e82218a33ec8b709de16ec20a867c8b6b399447f840f11ce169445181c711fa09cc43186590d8e18bc70e823904763ca446c8f3503f2152c2da4f3581f6041c45b8f35025a05fc7c74f2b820e05ca794ce6511fe103c47385a51146071c47e827310c63ad632c86c71c3a3ace1468b9e9ccb103c47385bd0baa0ada2dfc23d047208ec08381730b7e07e23a0c3e507ea033c02188f48cfb177c47d45bd881e066447341c78b4a228c0e3826910c6098c464840d081e239c408874111f616f433e88f5044609d415b82af05263aca3a0c2750bba3afa33ec5a51146071c134886304c62324206840f11ce09d440885bd11ea06447598ebe838f103c47385db038d16f620788e701aa218c2d7c0431cc9071e2d788fb038e103c47382750812154429d8f8a8b5f071c20788e704ea170c2048551098a169445187450e8216bc47f8f29116e3cd409684f31e6e3a3c29e88d911f2232420c854f1d6a16f405a86d910c618ac732802d0cf93ca679488e6838f103c47382750b361d143a088f5038e1b647a088fb0b5e17741ff88ff1e6e3a3c46c88f90832153c79585bd916e3cd427985bc9e833d047c54f8f89de05aa7a0c4050b4a228c20788e704ea08d475b8eb3916e174447f84cd06a605fc27784151e6a1aa211ac2750bb63aca0e3c5a5114608d420788e70c3a071c2ee88fb07d213341a9831a8cfb04b40bf8148838f169445184cd081e239c13a81c70aa20ffc20688fb0cfa218a0e3c811038e0ffc20688fb01aa218a0e3c5a5114608d420788e704ea3e3c0e388fa846b00b40178e5d10c5071e29386370c56103c47385a511463d04100881101aa218c066806f038e08d44644f8f8c0a09d42ee8f8f10c600bc1fb80c7102201c403988c90cde23da7a0c2b7056605ec1498f4102913e3e26685dd1cba00b47c74235846a07040bd819d056a0a4446c4f8f8c3a14ec47b83ef08660d1418d4f8d850239aa7c3c41f0ba610ba339c3f50ce508d6315863704693d9e241858886370bfc18d4f41825a22da5cec41f085d103e2d2829d1e82204406c88fb081e23f45ce881108020a047b388a304ba3e342e788ff05163e1a7c6c8110aa23a3c29d88f9074623da11ac149046a07027b3c20911923cfe2ec8ebe9be311ec79f4c59851613b420d86a8973b16940c188a2881f0a747a0881101b223ec2d288a3173a23fc145825d0306132c20785a31ece1b1a207c28b07ea23d40218df104f2232410482a30c9e38742074b9d8802174c20f825d08620d141ab88f50306316434445a58b4a0a747a088111eca2e727c3c2a30c9e3d9e70e8b9e9d530a2c2dc4c5989d613c42d4829b116d2e7e20d8f66881f0d5c1fe842d081e3d9a2d2cf8710c6169447d867d81aa20422d2cf8d11fe3e1c43188e704e2169447e85dd07fe3aa473588b71e6a13bc26e88f507ee) (q (ReplayFast.packedGroup 6 0x10541a78f7493b709b41fc86050d92030c79482e693ab041c78449d388323a624e8c41f053216aa4e7c56103f516de70e85bb0b6e0f0c0f1c1e30c8927361228239032a05524adc2971bf5212614584ef03021aa2013c177004e003a415c2771df63d7a3e9c3f901891f2e20580ce8f1f13742e145578aba155a3c6c4f312c90c9e18e832707c50cce32e861306651e0e03280988e63128c27c44ab837a03ba1ebc1dd0205091e02a80b3048e021c398805b0cca3a0c1eb8aff05ea2b9a1ebc2ed05e22baa123c0bb07ae0f3c05e808700b610b40e389f114b2091c00782c509561f4a123c1c7149227c412380e31f5e1e340b18a428e97011426f41d5892e075239ac497004614046884661803211cc769465381ae1fda30cc473105517de73885a280ab014c02a8086867314f40e940b38bee02cc19c805f163517de19c805b16350ce62fb8339140d17de2fb805313cd17de19c8a07005a015405945f5817602f4749433986720cdc59a8e35160d01362fb804c89570cdc1a581c714a9116e1fc826d0b450f761ee871f0dc6036439343dd8e760d0606986e4859f18b4329424d83ca256a043c0b3049a021c128823f048e1984167815301e6135407081110e62116c1a0845e859f02cc1268087017602f416780e10222003c3988251048e0d0602b81711e7a274c39a42cf8cc2021c255874b038e0b3c1a087311d060bb41ee42cf810e0c2c059824d064229b416780570022094412389ff061a17d430c84bf15de04640b88a8b02c63ee23a5c0b3049a0c845288087049a1984255830b002628fc09f8de90c2a17cc186805713e112ae4e8824d038e12ac02b89cf01661cc479e8e8313d20cec4ee44ab816609341908251048e1e0c0bb817309561d2a3c1c0b3049a0c84128824700ae38d40b8874b8232276c4f182ef13b9198605d80bd0cc21124225800e8cc302cc12880bb047e02f4330800f08ae1d2c0908a668e9702f405d8661001e115c05984e3017a02ec330800f058a1cc4059824d0642021c128823f02a604443a5878f15ce1e0c57a805713a91d2e12882470e960b145818b2b00ae0cec501478f858a0944123884902e6015c4e9878f05de1f2a424c7310f070944123874b80ae05c479e46618166094411f80e108b2299a1f0c5db056909361f0824d079e038c54b832b047e09440888153016602ec05e800f0892115c27142cf9426276a126c2cf139a021c3a5823f04a2054c12683411c6a0f761f083d7079e0f744ee813f14e50b3e12682510e960b3c04380b3048e05c454289e113a6339c4f98011027e298c25f86150c3217cc33089f510921e0a4fac47d05b60c2c18689f51401298e5018163152527ce531816313e527860438a85048e09440b8824d047e1d2c0a989e108a61d8c09f8e8314dd2786167824d07c202ec1e780bd152e0cac4f0800e952f02ec05e82c3001d2a1612689f513b929de2e6855093eb1cc4741424d849a08fc128874b02a60b3c04389f5017602f400782f1038e1dbc09f8a3e939b094412389cc93eb0bc44fa424d847e09443a5815301660f841e782c30892115c1264a13827e29b23a5c2cf017a02ec74a83e1079e0cac070800f010e1d2c4e883d7079e10b421287588e9702f405d80e1001e3a543a5811d14a208fc12382af15a60a7c39f49e1858a2774573874b86221d2a167c0bb017a278457f82c51d260b3a4f0c0bb017a29641678e9514262baa167c9e1010e094405d823f017a054c031813f059d299e0a984e29427048458b82ef038d2826298855093f3054c27249f5838e27424f6cebb1c1527360b989cc93b31a6408044ab84a2091c05e805109563a0a4eac33b13fd1f2e2868b0a8f271284778477b89763b8a3b9c48d1d911c6e07080e30251021e0438abb01661c6c17c82fb155e2adc190c47d06411dc622684e28ecb122c259445b817602f422d8f0686430c8416d4087817a02ec043800f05862abc1628ab305da1c6a126c32b09c5021e05980e3150a0384533823f04a2054c22c8475017602e412383cf049a1d9427184e106421dc42a885830aea14ec29e8aa903f22b2c04381df142606dc3cb4771955e0384533823f079e09341ee857f0b0a2b1c1be8aa9039a0db40dc87a08ecb038c54280e114ce08fc128815308b211d412383cf049a138c2708ed505ba14ec56385510b0a15e455481f9039a2b2c0dc81df0f2d1cc605d80bd1e891c6e0e38a48861b009401941138c2618ca059c0bb017a02cc18680e11d2a1f2c00787730226050c4f64113879e0f8419882510172091c4f38b35022605cc54b81650f2600bc38d411382261434593430d816608fc12881590176091c05e830d0ef627543b2873102e6038c007877113b227b628489e893b30c544ec477193aa1dc2398c9d51f7202f402880bb017a274c071873093b30b0c2848af493ab27547db89e68ef70c34059823f04a205641f080bb048e0f3c05e83310586003c0718173139a274c7dc89d50ef6279a4eac13f028629da4e9c9d302ce058c54d49d387c20f5c1e783dd13ea059450449cd817a0142186c0b3047e09440ac83e10176091c1e780bd157e27645618a67139a051419882c3001e038c0b98a851f7205a402889f8816708fc128815907c202ec1e780bd01662afc4ec87cb14ce05144e6830d0661273653381450176) (ReplayFast.packedGroup 6 0x2b0e13c8ac293c309a44f0502584be03127d3c0e502a93be61308fa69d27131412349ab84ba22b20f4cef903d1210e4218841074e26aa421c3ad073e210a5d0c28b1d9d22361f683e907ce223229bc27b0a6e0ba20e7c2791d26073c0e680e11741408e45089e310c14086225845909cd22461f583ed07d2224280fc2390b95407630289e2a03723a406b88648ca7194c40780d510c1194e06c8652984f16540d08c2687af007c1eb501987d60fa4483501784ba09843c049a987d60fa44d44af39c8e2bcc12b501582ce058c63b4fa38c9a109a767c2611f463b3a3e5c0430f9526fe1f583e907ce26fa75fc407140114ce2998ebea027278c71f8fb89fbb10147ee4dfb8516246a6f8c9f11be23e32303c26d0c0a1b243e98dfb005a181a808ca671c962aa27e4cfc911c1398e23a8e5a8c33398c30c500f880e033a806c21f020e02444ad4fc99f922062805c07313210ed626c8539076921262628848a01302d44355007880a0df21adc6d906b617fa764cec905453fa6256858a8adb09f42b6464b80e23fa209dc263027606e40d8864aa00b159c04b4fdf84ea0a447ef444184ea3ada0dfc0e9037d037e06f844101fd400e32790019c3a3f327ffc2610b45148e25385229ffb04b41318236938702147ad41b58c5608dc0da8146929f393c0f54945928a270c266894e928b13244a2478f84fe1e3a569c20915a62962504c27f141103ce07981529fab09fc12b4e2d9faa38b27fdc153097611fc26f4ff980e202045e54c87990a321c2828c829fef157c78e4607898a02820e0c2651fa6181c0e04ff5835207e274ac187020e0a5c72a452585163a521b3c3670a4914fe1bf83810a7e0b6a6fac5091be93fce2cb81ab04ad3fc6229845909f1396629483f100ea39627f7c205037d3bd61498271030e3bd2732c21f04e2064c7324fed8a7607c27f5c25b1c253fa603a88949fcf099c5544fe59fa639345034fe384123d1452c4ab39fae2aca7efc5db1fbd3ade2028eb683cf13b42788970811b02340f349a7850e0a2c4d34ecb843e07e2191c40909ae14e41914d0585323b2a2e1c4090b86154426884d71a093f861488fdf84360ac27eec53b06453f6e4ad824b13a93f5e1368fd683cf0a342a781e713a5192e32586d30b3d3f660d3825686bf14cc1af4fd78c0a1b2471681bb05cd070603b81c09fab06f41734fd384ca0fcc03b80c29fa319447e7c28705491b5613683f90c0a1b243e986d50b45264e4e989929d7f14fc22f43d387a60caa297ca9705920b0c1be452b84f63afa159c29304f6088c15944398a5e10e42954fcd85162e7a55bc4f5156d052612e81488a8f09ec2a3840505d1304604d8c109f970cdc5d84fc9811a244a74ace950b753f1e07280e302e53c4e789859e9f8b06842a08535153515562cc85549f8711342704fc188063882563c597158d3efe2048a7784f614f453b4e9188063a42167c2cf1f713ef629e85cd13e13eee1b283e29c1f383c7dcc25d054d3ede07080e703991f7e3ee87df001d3ebe2a184071f5d169614c85a49f6b072c24181ce9f63073412b80e90256051a7d7c07f1c4139ee73d81289f5b18240a445b7851e18bc2db4fa785160a9a7d1ce2b054d3e26147891a9eeb02d421d4f6d84863d7e1128a549e8b38fc1524f3d825e061c0aa4f3387e63cca781c41b1e053cee1f9825f1e6701cc0614f31894a13ea794c26d1c593c8629381cc8ab30d8c2ac85351615394e1368e5298df06840fb416998de2e2c0b48c869e2f092c0a941c5838a095a787c1a10ac207e2783c0f710553bee0c98e1895df0a6c5774ef186da3642561c40715853b263278e1d1d3138a60d08e290c16165c7644ed5850e081c1524ed384be384a768cee50a593b3e13085a09d9715bc2e5487584be097443a4ec98342182c14b859915353b0e25085709d5713dc7554aef89ee13d45774ebb8b9a158478b8550859f0b3c7d14eaf805a031274cc41b1e413a5655986e09d27039c5794e719c9a1f4a729c6c90c0a0fe43e985a3005a13141054e4984c2384a718c5990266095a714c27701ee15040e645b78b6e05aa2b6c0470ad937ee1fc85a29b571b242d14d118176068c7174cf987f209b40618e4d05cd18263168608974301ec0074b39851222fa59ac4bb02a92c9e07881d09637092c11e825115d52c5e125823d03992c2e0d28524960f1df43bf845e9607068457fc10703f12516265894495f7069429a8eb0911f0fd41fc888e95eb157c7654af38346003a577c2771c5e391c0d2845e8adb102c06845698ada15a2575ce4719f2095a573c28711c12b2e1448aca95a738fc1544acb850e2572563c1a504ad2b0e03f80d0957f09845544ab789ee117a2b4c56908bd2ace2f682a4955f18b47d149ff84f227fa554c4c91c912a6e22f8a97021a07e254bc55b0aca117a549c27901991d061478740951709b479d4a858b223aba537c2611f6129b600c8e528d0311cc3404a67851e3c82255c471095515161a3854494c703547d64a5984ca3c3a52ac2771ebd294600c8e309487006c79949e384d2278a4e9c28d13a51f4e13687d29427008c6d54a0787e23e22501c0171741280613e8e2893ff101c76149f587fe3db20ffc02103fd27ce71e8ece93e310347d349e987d2279e1a9842693c70fdc7da49e187ee0a9471f8fb493bb)))) (q (q (ReplayFast.packedGroup 6 0x118c28b843e88df11bc24dc50d161911be2868513166e1dcc57b83210a2e2c7a21fcadd06422b6221ec5010d962a7419d8a8e86ef125c52186990cc10c361a984c90bed084e13980c883b70db4237852c83b30e242498552816f13bc542407984d6132c2fb40358b2a2bba003c27b07fe3cfa001c0990aea15e400380030242049408c8d371a8e337c6939053003206e45c08ead0c2e30b474b80a904260a7c63d40038af215d42be8099000e00d409280031b86359402b8bb702c6416c6e9812119fa06e403c8e891b7501e650986231d2e084c14f8caa806b15e42ba8099000e0bb401a8ead16e237bc090812508de0db48238bb1003206e45c086110c2e1404359852d087e290c02b8bba806b01e4090803480f315e42ba82ed1d1237ba01ac5790132001c176836d006a411c62481b900f100d624d8e8280070d145b8812102321a2c7568387006a0bd46e98cfd18b6311431f81dd003e02a42fe8003127d00d617a8d36800f15e40038035016e0bc474481191a7902de08c8d3e806b00d40038099096e15f42ba849b0af23a24090812517360b741b480b703b237dc031904d1bbe35dc0ed837700f2313c186855f07220de419383031be613e46fa4079815201e2186c78303ae2fd40588cc283b737dc60280af06ce185c74b8213053e330a0ecc0070af23a245cd84b705ba100c1b48125024200d404c857505e237bc3318d09037211c418686110c2e1404359852d087e208462481db0722076471041db85e234246f781b908e20c3430b8e9703b630040578213053e32e20edcd09037211c418682dd06d2076a186c0eb127a05045bd86651bd5076e30886170a021acc296843f10423c1462441d985ba0ddc05b83270a2a37aa05bcb2305e22c4a03cc1dd041e18fc03c8501087901e6320863f0d62140482e4035800e0b0c04c84b70afa15d424d85790482165c2cc8b45164a117c17880e101c63edc58a8a83154a1a2c75681b90ace28f40ee8796800f3a2466880990aea15e408c8121024a0c840038b8516f62d845b48b8316c606e42388497028203ac30885011486015c5a4400797360c2c1908121024a15e408c80071a4e337c6a28011027e03b430a85f3061a015c5d3400797360c2c0908125013215e400380350162323201ac0b118da32e4008813f092e188402b8b92800f33441908121024a028404c857d0af2001c0088d1b19d2050c15b8c6d053e207a003c4b705ba2e6c1858321024a15e42ba8099006a001c6f78e051b0a125c0a2862100ae2f0a003c369170218542f980071b02051402b8033004a2ea2003c1b91702185c74b82130d6617ec30a85f30c22140414f8cb90046001a01acb9b06160c8409081250af2179468d8ce9092e050c31080571749001e0038101086e10fc2964007841e076c0ec81610872084c2c78261053e05f40198035016e001c1fc864500f2180c061462194860c342f9862097eb3b1c2364b7196e2377c17a8dba976335cc1768d6496e30b84178905e8d47010c19646639d1235ca2f2ce891a11026604c86630afa15e47448121024a04646ce8cf51aaa34bc17884971b420c846688dad16e203b430885011486015c5d840998cc615f42ba85791b6212dc5cd8e8905ba36742f28c3f0242049408c8cf51aaa34bc238809900ca2fd45b8893d0c22140476b846d0d4629425face891b3a33440298fcb1b4102662018db117ea3cb4710836706c2026430881d70a0211b22f2c5790afa198c7448d9d096e33b408c8d2f092e30a42f24ced86d20b72331c5790afa198c0928d549853029c64d4a51892e3b9a331c5790afa29446d08ced0aea36c46c8849b1de236b40908cf500323c7c32d86630a02179c08c8d2f20ca36bc19a8bc11b3a007c7568c28a0cb12ec39a8e351b393bc62bc857d14a214546d04a5199da15e42ba857d1de236440908cf514a204fc02d8b7099db15f42bc8d91093633b2831cd9d05da3642830cd9305da362282fcdc305da377a82dc0b11955316e6c88dd319fa311482f8d369853316c61f905b1851417e05481dd0372083a82ec52d087e208282dc01917013b9677280eea0b3181482bc68f1c1541561fe8f869de33bc46d84ced85da33b27d1cfa31d5133b67418d9c99d733ac1768ceca0a734f41768d36a0a3064415b504f84e6403a1e5c3d907960df2826c0631bee06e46d0504b80be0ada824c3fb06fa0f4421750479a120bb467e49f384b6060c26589f29f6717644f8469b9f66137c2cc869a811b0674046502f83063ee27f9c2610306132c7bb8fb89ea7176c7a94fc78a7a40ba787c18305453a6610182a28883176c22045c585361712261c4d10985298e10c8f0e876b09fc1da488f87d6223a255c28f1d310d9e00a84aa84a3099453141ab83560d9a11fc251048e131411f81588d07008c34140279f8e009a7b0c2771ec117de1f585f6818b097c062471581763fca374c71501aa1ba2822c86f2087035440e4f0788ee3c1a820c567072940fe40680d510bd40f60e6903b970e072a81cc26b0b4140de14282569b5709846d540c59e8a031281ac4150822245a70dce4d0ce5276e4ed87d30496386a819c68f084d40c613480c2a05f09ec1744fa39f461b7a816c24304720732815c41505163af25aac31516a93e9e0708fa6a0531034174502785162a12775c26f1dd5) (q (ReplayFast.packedGroup 6 0x2af452d8157853e084207ec11b02422af40888a95023a03f40ab81651c6a2cb20abca9515b628cc0ee824f049207dc1298e3502e62af456d82410492059a07ec0fd0242044454a811d15b63ab459881df049e09240fc811b157a094c120815702e6059e1578a5b053e255a07ec11b02422af40888a9502ca055c59640218242008407e8167160903f6010812108de140408e8adb02222a5408d8abd01fa28cc76b85950046125c509846d14a22f04521815f03ae19041c38f251659059e0908111023604740108abd058a11bc2808adb152a03f4519859907be09541ea83cd01c2055c596849102ca03fc0b381df0a462cc20b3cb2d157a11fc2848b2882af3ab43e740fd8b32165400f882103ba2f0424480fd0c7e2cb2010c46f0a02047408d81110b3209242ca824f0a5e055c0fb8021091e059c2cb83d50b2a0f6c51781ff14760bac5188397004615c45e084a1146d07fe1ea83db0a96077c7a3839901fe28c40b28c25146d059e00f88210d7204045e08adf15c6057c2fd40218222093c124811d02ae07dc08d846f0a5e3b5c2cb85951456059c2f28a8f004207fc1728aa1070e15c4250843d153a27dc19a80571521059e0ab811114560474544824f049207dc08d846f0a5e10fc3508e87011e0f541ed8167094e2a841cc883882cf0e4c16285990b2e038425c845f151a120c54f81671542078428e8cf282cf165c2ca81670ae10e4e16285990b2e16540708489091612e422f8aa1151a120c2b88a9f02cf0e1c1b680a9076d055e088811b023a11bc297843f0d3e19740ab8489091e118c2f241578222046c08e846f0a5e14042cb859502ce055c36581011d4a057c0eb86410bd2129c1c985708bd33b5c2808bc11d4a075c331810102be165c12082490b2a17a43c185710942287c1578a5d053e02ac41f45e98b3216541c382e50bd1198e2cb859515be12842b8838707260b9456b464183ae11bc2808bc11dae04743208ae315be1f3c7978ad68c8311bc2808bc11dae3bb45068b3f0f9e2c446bf8a5082af059c088811b023a11bc2978ed702ae2a3c33186410b32165472b46419e5e2a820abc111023a2a2408d846f0a5e10fc3508e870d3e1974124824f1d5a07e423184431cf228440ab8a8d073a0da47428387015e0eda231c111058a16642cb83cd07b6038425c845f151a120c07a8a9f14061904508416782ce3ab423145e98bf62c32231c11108c5059e088816708c7071c231421181620842231ca57004629120b3c111023a046c237852f02ce118c2f446638a1a2a722cec527098a1672231c0570cc6118a3e7c11d058a04842cc859701c2128c7b3845e8cc7015c331851715b1198e0ef8517164117a60b3811102360474237852f0a0217a43658a0d03be27f22f4c1c71489059e1278249022204740fc811b08de14bc280859904a616542f4817112b2059c36581650a06282a0b3c5990b2a27dc0b38503153917a61278249022204740fc811b04a617a44ac8e3502e5140e25185028bd3093c1248111023a07e42ca85e91c6a26742798a9c8bd3044408d811d08de14bc0b2824f049207e402582e10b2a267420d84ab0dba17a428b83428a5f1404124824f150e2ab4247852f03f22b340ef846d01fe2ad42ca8e35133a13cc562452f8a022ab435e8a2d1dae14bc7568ab48a5f1654509846d14a2057c0eb83871e4a2b1419d833513f6015c55c446f823a046c088812101c21a742378abd150e2ab42978acd091e2e8c56485991a322ac479385211582128419085fd958a142c55c452f891e12cc793846715822ac425c832115723d1c2858ab509462b12237c69d0cb604740888121087e2b6c54a846f160a3d1c0908111023a1a7421f8a950cb611bc58284970046038459885fd020218943238a51070e1ac425084b915e2198c29746b1965a0cec19a8a0500ae2c62297c5990b2e0f342ca857108be2ccc2b9852f165e0db43e746638242044408e869d087e2bc454a865b08de2c1424b80230bfa0404312864714a20e1c598859704920f342ca824f07b6110c24180f50ae22cbc0fb8a03143619060328c648bfb04845988111152a16642ca815f02ca2cb42fdc4a10a0512e62cc859701c20b0c242845e88df04840888a95023a046c2cc825307be09541ea8249079a0f6c07082c50bf62bc42378b310a46120c1be8b2f06da3c7c00989e500a605c4502816312c511be0908111023604742fd8af105760b1454a8adb0b32165c1248595049e03842a5849503be07e4237845f08c211fc2418b29165e147425c8b2d0bfa18fe0af85028bfb2a540ef849501fe188c3008c0d0aa512e60b284b901bd11be54a81df04a60924251846e8bf70b1454a8adb0b32094c1ef859704aa0f5412483cd049e0384242852308be2cc40fc84a303be11be0b98b2d02ca256221fc5990b2e038421f82c508de121422f84a30a26143428b8b3706422c7a237c2c50b32165c070846f08be12242518c230afb143457b446f88fe120c237848f0a262a62237c51317462cea21fc46f087e17ec2be85fd1a322ba22fec7730b32165427c84a11e8e2be22fdcad70ee62b522f2c48d091e2a3a2beca8f0ee62a3221fc5990b2e0384161848508be128421f851315320c84231c517152110fe21f85130a2e118c7a38b0906422c02231c01d06422c8221fcae30eca) (ReplayFast.packedGroup 6 0x44c0938125058a352c2288425003604643308d2b0c2a18d402b818502c62eb234cc4e10927176c825445188ae11241628139028204fc6cb8b6d064a138a212c04d0226049c16282c31b0e04946ab801b00ae016c64e8bb316e602c4090811919ee34c437b813f02c61bb42d886ee8227013400d8113084907660ec82b6884b0b14161805b16e6015c02f8d571b6a115c228842519ee12fc09f86150c6a0614286815f09fa36e2212c2c3058a2ecc6ab8c9d08ae114408e811112b234c405881630dee1bbc2da85d509f205d2089c04d0036112416282f900be015c02d8caf1ad22ee45bb84251a76058c0898d01023a365405886f70dde16c477580f8822704fc0898de8884b0b145bb8d69195e045c0888d951a0202c409f86f70dda09c4106c2af048a054a0eac01b0e7d0136162804d0f760bb417c82f51ba9013602682ed05ea0484249812705860b1449e9060809b0b1402682c3024e361c6d9801b193a109405887071dfa1bda026c95705860bc4162858520c2006c2bf8121023215e46df84931a6637040dc80230419006e4b1804d05e2006c0ea87bb05860b142c29061024a356414f80c083ab0134179801b12c60b0c02f805b03aa1a64060857f053e02c42bc8d6116ca358c090811919c6347c008893e8d33328414f8d5a83ab017c02d8057009a0bcc00d896305861a6409381171ab62ed45ba81d51a691a6602d805700be0b14161895916d62eac6a48121023215fc6758d291b1e125c521869918ad0136161801b058a01346da8967133a361c091811d022e355c67b8d31091e015c02d8bb30d4a2dca4cec01b12ce0b14161805f193a0a7c6ab404d80360b141618125024e01346ab49678586006c16289630f7604946ab8585009b361c14f8c9c8037006c17a82f905da0b14092805f1ba9006e4b182ed05f20bd44b382c50036013402d829f016235a45b380130afe048408c85791ade3394690893f1ae1259e16280c1195d0136656829f1acd006e17a82f905da258c162801b1baa16146c9401b80360be417682c51a96049c6b4401b80b6015c17c82ed12c60b144b3812716ee2ee4012811d022e340469d8de90036058c026861092cf016c02b82f905da0b141618d9516da2eb42bf8121023215e46cc8ceb1a56366c62b8181003612544ec496392c6049c161899c92c70b14161896312ce0a7c5d88125133b267417682f31b91267616282c31b760be46f24967858a32e416182ed1955258e16282c320c52566161895905da0bcc6c54959858a0b0c6ca82f91b0d255e16282c316e11eee16282c30f7636d417d8db28f770bcc1788dbc841b3bb40ef8ec504191d6616687ba8dd31ba43ac46a58d4a290a089c113030924fe0ef893e8d4b1a6425f4493858a0b0c35242c98a760b0c164900683b30b1c164842908560f8a060c2c503b2124c65c857f0006161465a8cb7192214740908c6303720302249c2ed03b30b141618cab193a15fc0018585194e32a4647851d09260464638802303be0764752493d858a0b0c6d982f91baa2dc42bf80031bb637740dc892f8a3a03020ecc6230c0207622f8c5f11e5120fe0d082771f0120e670d89e28ee3060474d465f87f20c5c22d463383223802318c06f1e510ad613782b48c330a2c15243138626328a2f8ce4d08b510de293806f19f1083e738845a802f005c239861905a5076e22187708203077c0b280fe818311c400c8ee503b500c613584cb07d6168a00fc0af041d001609f80110c6618c42f886130a0224f421b810101fe001400f81d70062310c0608e7917f517ce2f9865f05a520864108c15071a32da410c38b071230721b7c36f179e0db45ec436f86e20dbc65347cf8f9e32ec1798cac8f9f0bec1788cae85a30064168473189521622358c26d1c82116a331c2191d3d190621685e08c7f2ad41c48acc8bd31414586446d82be11b22f2c1c714ad15f65ef8f1e8acb071c52645638b32094c124859509f213fc25281708a5f2bb428b8af08a4728742898a148a07071c53044b9838e289a24dc1c7149d05b62cc859502da3cc2248c1c714b512162898b1c8907165c2ca84a903ea15c2237c513161111b62cc85950a05118e0e38a52829b13b44b340fd8b32165439840218222046c08e802101fa053423182eb049e09240fb859707aa16541ed83970ae21284179849b1569118e0a680fd00420474088812108c6179410882f31a1e2b5c5478a3116220e3479c8a1906f61622231c14d07aa0f6c1cc8e84887f143452e443d8ca620640ffc8ef01a621aa0a6c14d004207fc75682c501fa047408d81210b32165c07085890906117c25182f90afa2ac21c9c29f14a50536129811b03fe12e42518021090a0e7408e8ead01fa048412082fb087a0c840a68159072510f655c83b78a1a2c7a1c9ce9f01f107fe08d8111023a008407e81ff042212e41ea83db0ac60e520ffc1ff049e09240fc82530482084424282f315ae2ad45478b1103be0bec5808321029a0abc52b8b0902b2277c14f8143125d07fe10881ff0971084617982f915d107fe1298241079a0f6c22182f305f20bec2b28ae916021e0c6878321029a0e040ac854301f1059e14f8a5681fb008408e811b0222048456d8a9501fa2c140b381df166207fc25086b082cf059c56d41ff89720bb45784167952a2c1423686231d2e))) (q (q (ReplayFast.packedGroup 6 0x2cb207ec6651651008e0118019055a0bdc07e81c7087d0cce3dd88aa85ef03f42868513166e0be41908af6855b008c00c82ad04220c84179846e855b008c08b8019003e16042bd83b706661a7428082ad15421b2c02b8a0c855b0084199869f0d3a184c1568a71097e016c4ef42ad9dae00841c48a5114ca016c25f89d68047006400f81230046045c5434023891e0ab417b84b30d3a008c76b859901fa2ad439a8a51094218fa011c2f701f6094c1248595158a05cc01142f785e60be455a8ab101fa0c84562850515810ab62c083b68033007c080801905ee0ab2232cffd0ca10ab61568abd15720bec1568abd004229a42348a87091e16042bd84b315922b3434f869d0c2614041b386b9142a28b4032821f01290ede010846908ca29f2199cd430966122c55042f780320404199816d157a001455c85970b323b8c2888ac108fa2ac417b85648667006408083330bfa2af2199c01f055b0f541e685930b2a0ab4320432b9cf2085c78a40198202006419583331632145459443338656145c242432b82f6075c2cc859308fa13820ebc02104a609040a986650c69053652d82f5038d0066080801915e22c6417a81010922006600c817b0a2e0edc0eb802104a60f7c12083cd0b2605320ebc0530ac5053619589f8803304042978101003e006428985151631006658e8b2905ee16040028b29004216642cb848716760064244848f08be038c54c4019804229e400c857c8203161400f40ff89e213b44b6402389e2053200fc0231666049c00f402381fe2c541ea859507b60bcc0118b4102022d1c1ca838909da26ea080c0ff162a007c179848d00422a0c234857709662d1434f869d0c263b5c1b38385144a28f403286830201008e07f8b15003e008c080c1171549008e1798021150611a40118101168e1d947918f2e8203008c0108a8305e612342348d4302061a740eb8ed702010ac634f815780ca0cca07fc01f1d0612742518b331682048c2868ad0803f007c5528e7d162a140c00280e30b32165c17982ed16662bf424f847908bd007e57285f9003e28f407f8b150cea1a1430f861308d903fe0028a3d15ca0774124824f01f607dc2cc859701fe129c0ab8003096e1eac22f415781f6008409440ff81f600841ea83db07321a2c094401f81f62b942fc8ad104820924158824f01fe188c300801f1d5a2d1c0fc849503be162c00285990b2e1a2c24e83870aa614745a2847708be17ec3d4401f95ca17e456880ff0c4a191c3118e970c3e184c07d824104920ac41298b15003e055c5a0817302ca11b44af85fb853e2982236c02115060bc417982ed164a2ccc57e8cd1064227bc0768b3c803f03ec572802115060f54124824f07b62d1c0fc839503be1e0c51281b7003d055e011849715a204040eb815714c1040625085970b2a15c41c382e505e6000c59940ff8b32165407f8b150046284c5e08eed02be2d042fd8b4681ff3ab45a3849503be040407f846d168117e602f8ae512ae0494599858b0bf2045455245f980422a0c234848f09661a7c34e86130a0217e435e8a25147a019475686831629255e592812505f62cca2fac12f052e095c12384c50bea055205ec005052e182c68880bd001d24fe125823d039524f6002803b001d1b0600286c0806f003c01b80809087210c49e447f800a11fc3bd45f5800a17d249ec9ad135e0e8c42247c1a03624121b9cca306e6333a3ddc85901aa201a3dbce1d09551dfe12d820905491de611c8e768eeb107c2d6461984be186239fc04b0e7d1d662ed878e8e8b105453340b7851e02da3a0c2930312395239fd01502d11c2e0208152818701bc061470784d23cca37bc18d0c291bbe111818d1dd51bb65a98c63028a32c21f0c27507c11ba626687408c6b094c31a46bb810a0342352cd9f1b120bbc6c9421584de08522e8c28d15090c462e88e6c861f0c441878b568d33065c1388ecc8cc3327c5aa8cbc8c6b00840aa461584e60aba249c5cd0f1d115e016854488a3407434742c78f963d741634449820e087c09444258a522f6218dc34906350cc62e68bdc864b034c56942c9825a05fc54542c789c63e3210ac21519fd032e20580ca858b068414c89ce8587099c71e8a06841b10141bf41d99c7e030a0eac2611da906161128b2682270a6453140c18caa19341a78426810f1054754404d83123982002c0050e89006e20e8396800b0b0c00d804d02260bb417981d50182017c02b805b010e08345788ca11ab62ed45ba81d9023a045c67d8d35027e058c0028184841b0134060805f03aa049c35d40c183aa044c17982ed009a0b0c1ac85af0dd203046504113809a006c089820d06ae1f041d886f6841b044c22482c5084a006c22b84df0f6e0b243ac4113841a1124089804d058a049c22b849309bd08361638271022601341628121024e0494192820c858f1124089804d058a049c22b8698858b10940268113024e049416282c7058618d40908615010e1a942288ab51ad62d9c330833088a31a9431a861502260484228804d024e0b1482585db018202c4376870b0996340c09f8b788d4b006c22881130dee02c406046619ad633940a28b668c6b044c02681250c6a016c05046358242044a228c11302420b140898127058611446754331862a07643ba877f06620eac20187788c2b016c0264451809a) (ReplayFast.packedGroup 6 0x50c62f444f8e121e9410487c2887f15d40fc43df8f3e14a43ec417786923d52087c177021e05c21edc567201904de09b84c287ab05f476e414f8ba6053a1dbc2270ded0ece1308f77054d0e660978398874304bc73b818b073305c4722847f02a5076612f81d90c310e4e03786051e510e1e069825b07f23f8a1c0c4c51ea5078630286c91e5238dc2d04037883e0ffc2d580370b51053e2008b9c8297052c0a78256811f2e0428e8611011e154a0eec1e103ba34921b6cc3703be30aa17bc82106de213a084c44d04320684227844302110b9613f8a09076a39ac2698022806f128473584bb006d0b462b089d082bb10740ae42b987fa0d5c21841cf8d5e3a2a002c005039d0ab60028536849f0014579424d800a14ca124c0050b8508460028fc483eb001455b4035800a00d20f4c00515d5075e0028b1a833f0014714416d800a15a2013c005004d059e0028556821f00143bd4109800a2a6a080c005152d03be0028e7481db00147bf408b800a3bba032c0051dc500de00282b88047001422f400f800a003a00fc4210abe16b200cc0231cfa001412482110046038c00f84ad003200842cc83df0b2e0f541e683db006e29cc246808b00ca12a422f852108c2075c788869d1dae0e1451481f51cf1019600283db07be00841ea83cd14e6019407185990b2e16541ca89bb0b121204771845f14f604243c6408b804600dc1ed83df00420f541e68a7300ca006400f8249042212b4120824f0116152c1ca898520761622045c005004600dc1ed83df00420f541e68a7300ca007c24682bd0032092410880e301f616642cb82410b2616541278a7f0952117c290846108fa07347888a790f36261c4c489850d3a106c1cb85670116043c4b98f3d051a24940f484c7033e178a032c021070e0e241c58a7f090628a201bc0050032007c01182490422038c01085990b2e09041ea8595049e0f6c234803709022e1c22f81cb091212a425983950d3e184c0328989130a03bc085801512e6153c5114065800a007c2348019004608442cb859901c6092401b848108be122425986a11d0e1a7476b869f0c26164c010824f04822e1c0e5854906d20f6c1ea84a9072a149c2ca806501da3cbc1c48001137626e41d980dd02120fac81c89650f6e1b1a076cad7036e2862032c10115c500de002801f0032008c12480e3095a16642cb803708fa1cc422f40378032007c2348023042212b401b8add16122cec2468f1103721a7c34e86131dae16240778385000228d41728387090500de010824f048200640e6801f08d2008c108816d02ce075c2468f110d3e1a743098ed701da0e1424d800501c606e44f58a3900ca00da0b6c021049e090400c81cd003e11a40118211049a03ac49286130c6a1a7c0b68f110bd1093610885930996261a124c2110046007c00c8249049a118c24d85e51cbe373423485970b2612343408f11035e1a7c34e865d1dae0b441c28369055a28842a4811508f6148a156c1570971093601081c71481092673e80228423008c00f8211003e008c17982fb1cfa2c041908b090bd205b42898ab4842339f410841fb8da217ac12840a584063f3a011c01f095a006401080230251007e0528125003d059e58781b915ad03f607e84cb0992249a07ec98d099a24b200fc0a50032007c0108241049e03f42bf81cc81fb007c00c80a503f615fc12083cd07b603f423c8b9b05ba0e043e58f1481fb15e42bf80fd07b60f341be8249049a0ab40b38ae1053e297a156c39315a9059e1b6898305da3a240b38ad6849b00845348ac9159a24bc558424987b60f341be824904820abc4be824904820abc4bd83d507b63a241ca83a112fd07ee2c9801f0afe006407e824904820abc1ea83cd0b2a0f6c2bc83990bc210b4156837d03f609344bd897f074225f2126c68b076e0bda0fdc3db07aa0e64127824903f62ab4516824d15990bde010825304820d5c0c182f702aa24aa1dbc3db0afe0f341be802104a6090431f835705ee05540c18925074224a217bc5990b2611d426f42ad86ae2e6a07ec1af0afe075c12083cd07b615e407e80651e2a02143e58b9b06f903f62c9857f0492090415783d5079a16541ed83990d161784216811907b60f541cc824f049207ec1568241055e008407e82f7148228a45328b97053e1a9c4cb40fd87b60f541cc824f049207ec517805701f90bde1ed83d5073206e452f8a39153e2d0c14f81dd071a265a156c021155a29a40dc8ac8849b07841c6897683af00840eb8a6b14fa06ec50741d79dbe06e40de8a16829b11d42704101804229fc0db8a2281fb094c124817115c627f45568a89071a058c12640a58032008c08080a50042093c12081cb157a2b6c1248a5b055e0a7c46340a582022af456d8a5b053e092412082af004229d412980a501fa016c4f28153027e228207ecb19029a2bc2052cabd15b6296c14f824904820abc0108a75049e075c5c381cd124602940a080fc8203008456d812902022bc424882ed1cfa2c12052cabd14b60a7c0108a7504a609041e689e502a6033c09f8f15103e02945194101804229d40dc81b7165e2e1c50d4023803e0f541e685930b2a017c0cc86408033040400c80230246015c55e802114ea094c1208249079a164c2ca805b13ca054c0678a5b027e0ccc1ab84e51652045c0b8850909fe)) (q (ReplayFast.packedGroup 6 0x34042814d01c2109400182f703ca32145e58c7d18be06dc07e42f788960b74006808508a6130c04a8e83178a0e6c17b4241801a090429d89c284830534225845d0a92178c38d857f0aea0dec1208c8d19360794261836c86f7112c1bd80cb05b5090622c844b0e3613840a680e301ca09043e586a30472015c7448171038e07945d8424188b2112c270814d011a090406c85e48bc705340468201043e16042c185e300b6010c81085e5048203646658c8d0a2e330a120c6eb08c609022f2d0210efa251412045e3889611742a483690a4e03842e3806f06f6178c3aa80d90e121bc437983eb1ed5178e6368b5b19963234655813f14d9170e0be82a08b53097c7a28f3a8b430a1c39c407f84f2039c070807f03a5148612d825d0ecd12462e789f0891f123c2488700891f123c2d487a088ef11dc37a81830dd511de1d883a90fd90db623b836c898f1dac37582070ed10db63cb87a904121bca13ac26b061909060c18d8083cb07943b181830f1507960bf81810ed5053607380e1029a08e41208223039a1a5413a41dd898e07741b68c2e83bb07940ee8d1c898f354c0ee8c368483053414987330e5e090439b8291001a0254372817f05221ce410280e3044e347438d8c2f1aa207942ba8d52848309043ad84c70a420fac2c7814d05260a4414a828501c6038439787370ebe1ce4399826b082a067409685a10d8e168c27985bb0db23ff45408141159d168670e86450b762b3c0b28aa2898f09040a68293052a1164229844b1de61384397875f0e6605fc2634521839e1d52120c5270bb627c40a682390aa21024220829305220a54142872f0ebe1cdc2c882630e8e1d3439c87330e223a340ce812d1ee90536113814d04820aba13ac2210e35053607280e7029a09d412b83cf0702091a0a6c227029906ee51f8141149105360a682af04b209bc13985a10f021d9c38d82b70e2e038c07380e10bbe17542bc877d0f0a07e43b4828d037610541fc85210db21a3c283c5bb0a0e109a2d6c4cb099a1f822d0c14d09961d6a2cfc4cb0f5d06ee38b877d01aa1baa0a6c2471c8e09bc139814d044e06ea2b4ccf11a9e04fc5b741bb856e1164225800d01c206ec38d84e10afe02046d48cf117e206f439b41bb8e360adc22c844b09c215fc00680810ad2038405586f1036e06ec68b456981c215a405886f08ad32fc460581b917c10536137822708b2038c07280e10e360adc2b4857f029a014c6428c9518ce31d46678171171a06e40b187868ad311640a680e116ae325415b8c6708c215fc3b381b9199d155e22c844b09c114de3f884cb0ef914ce07280e704e23e9c74982568a17137413f8fa68923124437844e789ce036406a871e89cf1c9c06987be892301dc37141cf9c8602320aecfa70e96054a046c1cf001a023424887990dea05741fd8f870f8e3fc427684e71eca020438f80710a15139e3e1845908961dac27084cb1999057637a87c30f32112c006845d0a9202140ae87b8893f1bf403a87d88937319c0de8cce87bf2f545ec852907be133c3bb44918922126c29b808d039e11642258f6509c2127c2b486ea893f10047c382610306132c669849f199e167c2c086d3192a17b41048ef90e19127e26580e118ce09840dc853289371244200853704c202347b287671f0e060c2ab43738ece1164225800d08ba152404287a101961e7c16b84e7099e0dcc5ea44918a6e02340e7844b001a1174040849f0a9212442d0849b0f4116862d080750b5301c439245a197b214a43a6449f801a0204285849f0dc9142e1fd8f871fe202340e78bdd17ae16842858bd28b4302340708bc907f6038c2c2857f0af22f347108bd908ee15f40dc81fd0f2d15f600680968a171164225850b0a0a2f445ea835709bd14de04681cf001a1c243d2853701021ca4038857d07f63e1c3f98ff109da2f5a2bec08d039e126c3f54537839e3d943c084011f0e060c29b408d8dca159404685698e6e10047c3820904b614ce7b2872f030614cc2548656811b159420086e5039e116422587990f863d943b584e109963e1c3e38ff109da380c058808d1b4d1596372871101a61cea2b1c7c301a61ca2259c6eb0e121bc4225800d08ba15240428701019614a437e9021099e3812212c00d010a112c22e85490df21f543ce87cd02bb01d4212408d8ba61f1c100857b043e1ea4046819d0f7a39643dc84b302b9155e3cc8e130f4d12462488700894f116422985ab094e16b229bc7a51fd61fca299c4a9173e1d7a297c7991fce1eca291c3fd173112766368c9b036e1272290c6050d923f5c7168c608973080c25c450388b2112c706827d09be3e9a263c4ef099635f2261c0e301ce1b0a25fc3fb1f0d12e63038fd08967114c74144a985161d7a0e0c19d0381129e14d84fc8943281c715877e893f1c440388736893b06e467c449b839e1c4439b8fe50eb512460e786f10e123f94371448f80e601d438e41cf8bb20ffc74781cf0dca1d341d187508917064c0a944878dbe2e7a0e7c5d907fe003429d84bd0102073a242c5d91ead120e29d8e2088ff09940698fe288fb10847fb447788ee081410186f488ef1bc4103879888df003407380e1039a072c2a1808288d3061c2fa410388d2350c081869f0002344a236c7670dd601c438b446389961c22230c45f18ce04fc642445f828a) (ReplayFast.packedGroup 6 0x130c784827f011a014c02a8575012e0e0c1ae80a107220c9c5cd4419840209dc237400b801a002c062841907da1f7a21cc25f0971109613e870a867305ec0a6833883ef057c22c845309fa13c466b41af882a0c32081c5e1039e040c00b871f0f8608940fb4103839e10040668225035e038463480e318ee039c64b81cd0afe15cc6638cd503be040c17c8b871949057622c844b01ca03840ae4339800a1daa142c0e701c219f20b4c3df00a205a40f2c1e307b905a619c823908b2112c2068f5d0f96138c0de82e880a3117c028850b000901461ef833908be0794028829708721d1c0b487111eba00120b4c28504720394070841913c200b40a9872e80a3116422984f901c6002c028873302cb1cfc0b48b8f02ca2e220f2c45f0672038c005829b0532170402881e50e7e10920f2c339050a08e41ef80e301ca03845c58b8f171207940b2850b1eba054c21c87190f2200b420c445f87be1cea21dc71f0f3200347fc86f48873080407280e7000a3d841b6442585361cca20cc3f701890ce611c8eb703c60b1c1ef800d01ce03841ee808317ba0ce424743df8bb616d2163c45908960b1a1c9c53d03e10e061c086a886f70a4c0c4853286e318141b3c68f13d10d063868f950df9078e00381ce83a711642258f5d1c1a137a04ec7110e6e0034372820900e2020410f8bcc811b1c44046875b0e6e035c7f2874c811b005c388829d0fe21e8c3f483711fc9005e1a080170e220a74046846f047209dc37280d3013a097c0f183670ba6074a1b3c17903a5078e0bd8004813b1c4400b8341053a0234237823904ee1b9406981e3053a02342e98373095202720f1c29d011a1074070817903c60dcc1b341e38572078a1a0c29d044a02320f1c7e510721e120e9ce130fe50276070836703c5012613b81f6802f1d6c00b841f0e220a7400680e701c202342e985a506f616ac1a080490aee3a2c04181d304ee16841fc8ff30e5d0126388800d002e174c20f85a5013a0d0414e808d08b2112c237827709c2114c00680e100163a2c15c808300922f1473986f90e061bac17186ec86f708e414e808d0ba6107c00680e701c211bc1bd857703a63a2c041437b8ba6107c253413d9d263e9a04cc2171605005e14e808d013208042378277027a0dec3f787090f0210642b182070f5e005c2a5828b000a16e40bd8e0e86f704f414e808d01320804237827704721c44070837306820d9a1b9c0e301ca05ec0f28ff102e50d9e1fc8ba11df2149c328839303a104f614e808d01320804237823901c60034073870d040e04f43d841e387f23fcc0f181f685a70d5c29141f781ce03840e5c1cd086e072a0f1c2770f09026614e808d08a6038c006845d01ce02642b8821908de08e409ec09703ed02663888341053a023400b871104be1d44254875f054a193c70e89d30e71005e07182190afa07f200ac9ed05510016002814d01c60034070800b013202040468371027a31b463d8c8d17ba11b42478015027e05041b48b5b19a60124194830b195611cc00b82d31936196c09380530a02332c3658b92827b02640de81e3029a00140468371027a32220dec57f0b021c6a09ec005029a02341b8800d01022f2c247836908da29240708c5f1496291c526852108e206f41b3871d0c2e1acc21c852d0b36155c28f8283190a1184723813d0fa60a1421d437189ce1b8c06b87048483317c6448c8b179611c428e8371037a3b441b341e3829a02340c1824081fb181412840eb81c22f8c6a88c7d19c202b40de86f0813300140a684590896038c112846f0e3608e413d84e1013203ac63e8c8d190a15e474e80fc81d70014112871b01321164225846f04f6138412c8239035e038c00680e106e615fc2bc81d11d3a020c2d0836906f635446a782a3154e338468e8aab1aa611c4327851d0a5a1ad42f380eb0b3e04f40f1437b88b2112c270814d01c603f400e8d230162077c379437388b2112c237827b09c208e40a680e3001a35546c080fd18de401474e40fd898e167c103846281331164225846f04f6138411c814d08a6038c07281e502e205cc02984f9022603f421e829f0ba6107c04c85aa81fb038407e85d304820dbe230842516ad090637583df0ef903f60a680e116b6326c23084c6800b053400680e1001603f411282790e3600143e5857f0aea14f4810824103ca130c04a836f193631b46698141098d0dbe810829f1b5a30fc2d680a70dd509068108c8d1aaa360405885ad0dd503f607e814d011a1d5207ec24101fa101c1b9836f06f61b92212c45f08490dee22c844b01c213841ef846106f603842d68043084b2d340a08b4e87bf0ec43b7437b830632121b7c14d011a0dba1b9c45908960a0417487cb09c50dbe37280d90ea903f6120814d011a00344e180fd0402087c1b7837b0dc90dbe00689c3010a112c06582dd20420dcc1ef836f0fd50f7e006808501c20f7c24d849f099e1bac117877686e700344e183730f4908be250822f1cb10dee06c87a30fe21fa43d681b7833a396207ec00d13860214120814d011a112c00580cb05ba06dc07e84b301b21e8c3e887df0fd208241668d9081fb1164225871b09c205340468453001a03842bc85e105ee0db407e8095038e3a0c1cd847681fb353c6a88be319c206f407e42f781c6039c14c8eca836f1164225871b09c2))))) (q (q (q (ReplayFast.packedGroup 6 0x140b64055800a059a024c0050201008e00280ee802f0014076400f800a008a006c005001d002e05180af185d001600b800b05ee0034002873a801b005c17b814c8017005c005814d04e20272005c049002e002c02a80048017012408b80170016045400b80e7037a3d7c002400b8092045c0468017001a0384040815d037a178400282d102720db400580eb0af609020aec017022b04546464049822e0124070801700aa1dac0dd85930dea1c7c00681691c8e09ec21d80810f320dcc038833080931c7c08b801708b2112c07087c3039e1f0c38f80170272002c024843a811b0b1c00b81e303ca02340ae41e58f861c7c00b8459089603840e7c76b09c2132c230820e822f005c08b8055029a079208bc565002e0dec0a641158306002a072c2790f95005e0cc80170e7501fe2658102802f0454072807f002e05ec3ad875504c20fac08b81ce83a70a040a84117822e1d6c0c58413069e01e439741cf93da0a9a08ac07f01ca17340fb818f0e65040e1a783eb1c3d039637280d90eaa01fc0728017829e005a072c5cf022a159203fc17b0ebe1cec14582b103a601fc37580e5049a277426684631f1e1bf2072c1d30dd605ec0f181cf08c609e43e5834080ff1cec03f82b1001a036412681cf080227fc02c868680ff1d7c27682b10e761d7c7f8807f03c6073c13c810319ad01fe145817b1f9a384c36f86e104ba098412d864d0bda0aa4100828513ba382c26283e701ca1ddc80b85210a7601fa142c7f1050a1e8a158c73b058e0f74158875e858f078c00b42b18e2205ec769424d83a61d7c7f8817b08b2114c225845d160e13b41268f8f1f2e1f72126c459089613842f085371c05074e0e980e482b70c3c5a8411585020b1a072c0e501c2010408a415789921ac208dc661061e0c4a08bc2890e6501261128048822b09f40ad411187d60eca06ec24d080e03bc710401d88120ba2008c3371992007465482f9066e332406e8cb7091a004463c801d1952044408b8c6b1932397c3b98bdb0d3e1a740ab8ed7070903761db8011802231ac00e8ca9066e332408d8c8b01ba2e4423386cb0a021a746a140dd802231ac08d8c8b01ba015c66040dd866e0cd2008c33719920044645801d056232a200ec01d19920f5c00e8cc9024a0484645801118d5007606e8201095a00745c3858881bb326406e811d18d5037664c80dd022e31e206ecc990022048c645401d880a31ac00e80dd19160cdc6648bdb022a048c63c8e2519310ede73e8c78803b0cdc66482f305f632dc66083211c6a0edc00e440581ba046c64540dd866e3324202832101b91016289801c866f0cdc0908c6a866f0cdc1ebc11918f10cde0088125191500460088cb71d1238d4664850d19a9037628b8cc0802303740088cc0866b145c66440dd866e2e4406e805316b1037619a8cd50a2e332424c8515003a336c25d857f0e6a33643088c568023125c02d805716b22e4409f8011148618841bb861f061632a43098b9b01ba33221dbc50519a90e161c28c1c8563119c091811b022a32646358c7907ae397c68c8c1d05622f6a001c587000616321d0c28120510e4605d80ed047d0dfe14b812f0b2609fc1bf80ed01763f621bfc27f0b260a5c097823f1d460e8219cc4210abe173414d85aa8423086410841d782fa075a0ddc1bb048d0bde02a8502829700840a542e785260eda142c27b05090b462b082f6859f101424142c581a63cea131c219058905861228160836b174c168414584c606d209dc1450275094e2c885b684230a5c10841d785120b3a0cfc219033d06e623a8f0682c3094c0eb41518b9a3ada09ec2950baa05e2071c36106fd00de2e7803680a309fc26e8f508017002c028833880ab09fc09e805480a3014407280e102f610941ee817b011a02767d3815d098a091c02a408d84ee073a02ac0e501ce05a4193405184e205ec1ef815c80170ce407280e702f6002c1388fa7098a091c02a8051064d01560bd837a8017015419c80e501c205ec0468fa70142385412c827f04fa002c0bd841880171cdc016817b0e22005c04e8289008a002c22780b5005a038c070858f0fa6180c30686d305ce06cc0dc864502c2317204ec71101c20272046c055067205ec046839100a205421c8c17b098a091c07280e702a20c9e2c98fd482a305ec0ae82770e6e06040bd815d04ee038407284250e2202763ca8439013a1e22046c4c5067211642258327011a1f0c1c884de811b05440bd84c5048e0394073808c864f131419c80e501c205ec0a9827f04fa09dc3e1871f0f320fe422d86d10bd6296437a405586720394070817b00aa0c9c212871f08be142c02287c302a6181c1fc82770d1e382c0e787be88bf106422c844b01ca038422f815304fe137a22fc0e101ca109438f8419098a091c073802d02a2083c3e1808d8b26023220cc0e101ca109438f8fa70142385413f802d008a1f0c3e9860d0da614ba1c8c02d008e083c38f4327864e0ce21bdc27102b90c9e071874106f616547f8405580aa0ce2062cdab0ca1015607280e102f6109402a8710811b014412b405582f6015407280e701c202342c9827f0a163e9c0a98747098a00b41fb8247206e0312046c0e101ca109400b875b0eaa181c1fc905680ab05ec10080e101ca109414e80e3001a039c38d801908320db4040895b08d2) (q (ReplayFast.packedGroup 6 0x13c429a816306b232fc6838c728acb104c13083188ac709dc21d417d851205f47dc455d84be3f3a26ac1811c0d11762788149899a1572014c45d01b2194c40988090052135440d402981b2204c0148e5d1eba20740168807095604b40be86d90c5613340a443d584ba0f52246c26b02fe1a2222ec45d0ca6203c47888b509e20eb44758ebf114201fe0bf807e88bb00a43298fab1eba22d447488f30dd22282014c5930b9a108400f8653081a39747ad8029091a11722aec17f0a3115062ac8541001d155e2bd8f4c88771b247b1843a8a930d3c05b453786aa02da29ac4131ea914ce045815289f712ec24c84fa8a5f04cc59a448f872a0d74247403f825e19a40518715007d08361ae820c8a5b10846824523826200aa290c15901e6137a28fce890729142e2218cee8a0f02ec30d45039c4e0282280c0f109fb2c5c71d44f987d60fa442644e7875a22ea1e4ce79079108a6270901904511386484891d11aa104c1c84229882a2a142e8822911b60c3447141af9186230445881af11710a16136828489b7098418644d589e20aea269c28b050e2392263c40901d5130e21085cd0b4912e61f683e710cd12ce20a8fa2895b24441d6881c891b02ec7dd41c18406070201fc48d007e0032254c4c91ffd129e20981768943195432689e8893f012c276817687930f242f7449b89b61354007448d891a003224bc28b0efd1246097818702a5071601081c4891f0f241b286ba891b022c5af448780120d9471940a584b60292241c1a7064d11de101883c88e70eb44874471875a23aa237c3e707d22402236c153014211d470b41b7840a06da234c0f11c7602842d38b1688cf13b442a446389da3c0a1dac27f1d6d01561da805488c301542e2445f834e0032084c5cd076a042450480a30aba171222ec2811f7a054404244598432183a229c3e905c9114626c84d3001d113e12d8312888f111c2e4425389de04b412986c688970fac2138e670ce510ee30289da88731324265894288330fc47ff43d79c3a0f5a202c41b0a490f762cb8ea287af3f3448b40df9c26245a066c0cd01bd0f1614488bc8237046c33043bf80e201cc4c743b787f229620a2c6c90b1e3ffc0a28eda8543098414482a10ca2163c7f984cb025a27cc0a2c3bf02890ece1308284873313fc07f8cd680ff09ac03f439184ce0c3214ac28711bd06a614a85d50b79052e7228153073206a40a54385882a3cd21bfc20904670a2c1194311852a0c421bdc52913e50dd6324854486e70a4c1f0436d8522086c30a403784fe00da1b1d013099a00bc4f182310c1205220e5c27701e206840e54341851606047088a66866f19443b8433585163fca198c12f1d2a256c275804b02ed0c7e12e8b94829b06040a68770863306041448ebc862f13cc813430f84da067c8158509204d0b961a784ed204d0b06265826b057f0d3c2fb42bd829a3be20c4c45113d1036e0c480da857709840c0868884830904007428588260c32120c363161506ee0c083b2819b03340dd875681a309f402080d0818b03143bf4233a00605720fac34f206506be13381ae83c70d2c21341bb8dce0ec43a140cd819a1d4c3a183a90dcd03360dd80cd0e79073e181800e8377177c0dd841d057632ac217840f08660c7c16c41bb883a06ec200842f0bbe10740dd8401085a0d1421781e3019a1ed47b2876d099a073c2ec87c4839f0aec15f83f5062e19ca0ddc0cd0e7a10740f181bb027a1f9c39681f5039e1fd20fac2e50fad06ee20e81e30375073e1ff85dd085d06ee0fa81cf037507d61f281f5085d073e05a8233039e1c8a0ddc4ed0836164415e82bf037619e419e834d038d07d606681f50bba1c841fb87b483eb07d439583f70fc5078e20e80cd0e7a0ff47a040cd8482078c06683fd06ae3da43b040cd819a1f243f3841f0ba63a2c1d787da83c7078c3a14241819a1bfc1ab83fd0df63da412041e3869a078a120c34d03c61c3a108c01907c5078e20d82bd057e09020e7c2bd057e0d2420d8211173d033615d82bf0e860d4406682850eb903360e78713019a12f43a740cd839e1c4c1408401019a01bc067802d0e860d4415d82c1057e0fbc18c866d0ce2387433f8fcd06ea1d842938490839f0c2c05f83f703c602d418787610516164416082bf039d0c4e0c08e12839f106c0e742e589920b92187c9f50eb90bde12f82091e1a2962174c29b006d0b9615d82bf06a2197a0f1c2bb057e1d0c3a4871306a2078a168caa9058f400436342b1830209841a484f10d110ab606985a8850b09841fa84c91ee509361408036849313141d041178316045a120cfcd042313b433d41f7880210b20fac3f907ea1c8a0f2c4c908b5078e264865e839f0f1424341bd84f614f475d41bb857e0b042ff41b9852e3e7a0cfc26d0bed05b61ff82e882b740b4637411b8236056a0b4c18712b5059e25a80f11c2a06e441581330a6a003a0aec25d1e1d020612e902a807b00340408085007a403a0a6c6550c9a193c70e828b082a0fac28381108273174c3ba40dd81ba04e43fe8077108d04e603880751111037643c883300e6260a002c00501b9045e002837e822b00141c84109800a0b9201bc005006d04060028108817b001405e40ef800a1b02076c005127903ae00282ac81cf001412440e1800a0842051c00503e90276002819e811b) (ReplayFast.packedGroup 6 0x1dfc086817910de217420a85bb093e14f42758f6d1ced05e634b85ed0d1e181412f82c51c120a940378207059e2372086c6970bda134c3bf868f0d92151c086885f03aa21b2086c6970bda1a3c0bc8619040e2312045c2730052062c09780fd0ca60a5c12c827f022e012c2c3811509d60c9c1ee8e55034e043404542598d2e17b434786c9084617842a3825914c2092405e885c84e71a3c302868d1c3a00a40c580fd0ca60fa4479822b05c2164c05e8eb311ad096630283e914b24094704802d047e027446a80af0c3108ae30288f110c2394c170418984ba216207ec02905ce03f2088c273209e3bdc07740fd827a044401480fd123a110422e40fd83220a4c07e83e110d903f620a81910526035407e85db1fbe0ad44f480d507d21a343478e1d0c0a296475988c481fb03540c489e901b61a3c07e88d283130624456421389d6129a088c029022207ee1d881c6822304f4088886f082a0d4c18680790a5e036c42c4111827a166c41c8111115e10541a98497033d044609e859b01b6044420a856503f62352088c27103221b541b34029805204f4088407f89e201fa0d7c81301aa2192088c213035e044445c41af84262422088c1110426204a088c029042606bc06a88650e8a1b643648111069e13bc7ae88a5051e05fc2068415070104464838031114a3afc08842138426230c1098809005206bc109835301aa216c1158e5d1eba00b444d84cd07221514336861d1c3a1aac7598519116605ec7ef422b8052084c0d780d510b62304264822b113600c436783ad0c7222ec22b904e845706bc10980d510b63afc27342138426207410983530e8a13bc36e86ad0292201c1098259035e3afc40a83ab038d084e109825900520f7c1a9891d045622bc278848c845709cc0cb80411d7e3d0c1b882230c2a091471d4213842609640148f5d06a61d1427786dd0d5a05241d68441114d084e20a81af04b200a41a9874509de1b6c36e863d0d5a05241d680a70162084c45688a720223ebc133889c84270a3c13981971402010475f8f430426243c46e83c92022152c1154259835e00a41ef8259103a1fdc20a881b04da404212cc0d504b20eb4220886684b30354211886f10da0d4c2648415051e1d142779011070a123436c82590a5e05ec19986c91c3203c41108ed904863c821bac673099e00bc1ba4371923a244446a81b711c90dae4f1802f1f5908a61148890862f39a438341af862e06bc014813d12110c5e0d788b900521524237844120310a161a78a848453110444641af868e0a141148317005204f440481af1f5e139a142c229062e0a12155c41306e10a16460828510b508a601483170452065c09e83e9016e247415488ae845300a415582731e8604f418b83e906d608a47d780b708b908a611484f309c10aae014813d062e0fa415583e90d1e1b2405b85468b0f1a3433b84a68afb20241d888b68aef088c21d4573903a0ec447f4565923a3f9c46a455d93fe21ba297c26d0a5d151e43781e5123914be133885c89ab13242668828892f132426688ac88a3066470c408b802e11440458158862f0d1c18b802906d6110424b83e9016e139a24bc44106d611761d68910877313b4278883086d70dac34683a1882627a21c8c4ed11850dae70e88090956207218bc13d00510bde12e8261128d0b0606982f682cf08940b3422f8d4e212a0e4c209045d07160e481c480ab173402a42a988260b02124c0d9092d06a613781a882d304bc0b44099852e0262080c297020104ee2c7813a82c700ac0064113840e1572014c34f0051042e104825b0a4900a60b18113021600a445c84531185058e45a81138216044c0b1901904920fa41f683b908de219429d8849074109261f4890882c7044c014831702c505e613b86050c320b147048201040e01bc21d88e31efa150c487416382c6044c0858029051224741c8890882c7044c0858029062e24240c0841313ce13c418c869104b6097c35688d510de146429e82488227044c1f488e8822700a40858fab084e1a3470e84ab11e5042e0b18029021622e408990190aca241a089c8130b9a05e411c815102230eb4480410b82c600a4085811107662302088c8090b9a05e411c815109cd042e0b1802906d61174085828907d206040888e0b115a1a5c2f6817c8217060414483e90842044470586970bda1dfc70382a9054e234c471820104b206540d0811301e22954682810b0a5e150222ec28910360e460c08111899204421b5c16300520e4426183e906d6104c4f386970bda05f426a889e86d7104c1b5439182c600a4261841307d2109c1b585cd08ba05e427582890d2e17b43bf86910d5a06047038519118a131407889cc86d7109c34b85ed0d221ab440680a5030213c418c880b0a32097c26287f7081a3f1a0b1c163005226a420988e911e208b62c782ff084e1a3c364861d09922aa40f283910a8a3dc476c822d10c2231c01685ff15860dac475416382c622d222ec5cd003d058e014816311d2104c1f484270d221ab422e88a082c7130c0b145358172309c247c07b01150b864308a59118d058e474802908260fa4213868d0cee0bfc278833d05c209fc2108163081a01042af8a77091d058e20983e9084e203c27886910d5a1a3c302886114b2231c0b18519098a151c238416387d2108c213868d0cee))) (q (q (ReplayFast.packedGroup 6 0x37440c408d811a172a06ec22d01ba17742da40dd845a03742ec82d713ea0ad216bc80f10260b5c170c183100d0b5e16b8363100d0b5e3fb85d91f663e3429c81db09c612ec7d985390a62058414082e9097a176400383ff0b263d6c74789c31e02141c73982970ae2004466b8c1f05ae32e206ec813045a176406e42d7871e119a06ecf6501b90b4609782970905037611683ff04fe3adc0038e6b0aa211ec16b808917ba32ac06e82cd10290ad627f83b919ad09562518e7d02e908b640c8e4310362064409822d036a203c1fa826115521b4436985eb0bda1dc4404880d050e3f3c8178f0b100e09dc0788f6509223abc3fb41398abe04e2116c81d1036203c409826105a10716725803081170e9c04580291205031612e82890b85022e0e280d904aa00a404581c5018a08b41d380d907d20e8434786c90952245415a85cd13e214c429c80a31d4e0a5481788a8856b0f143bf82b51f7a24ac0be8952856b252c0be896a8557381c471422d818a071401482ab0082397411642ab81b20952116c3a7008209f406c83e9082627a434786c9045a0aac0c58e45098a3ffc48a42ab895225aa116c1811d362452062c0c5038a00a4116425588261282116c0d9074e0aac11640c58052022c0e28255074e0ad41a380d907d2104c4f4818106321a5c062825f0bda06f47038880856b036420988bd13d21a3434b86770bda21a406c818b0826097c76a833111bd09560e28029074e036420984db122908b643489e3115107161d381c5005223b20e2c08b035f17542da4075877e21ec03a889282ef09c47a740c58d1e1814062414984e2065c2ea8fe081ff01040ca821701e238ec247893e811700a404580fe817b38743a2408b811602f2042c507010902f605e802901fd02f605e8029021b0e9c47640bd817a0e9c014810d05ce22f2086c3530e8a13bc36e86ad029222a41d68ebf121504060cc836c817b00a405e80ff874e245a05ec029206a0fa405e865310c20d3c213868d0d1e387433b860513c623b44e988a111ae1d1411684ed116a23c40868176817b0e9c0148179017a08d42ed8398817b00a40bc903507d2040404d80ff032227a405e886881ff13fc07f8c1b0152089c64b417981aa21a2080c029020208742d8891502b30aa4454410189fe03fc10e8c97015e02a45eb8f05183503164348a59119d02f6347860514b2278c4548271122a15dc467403d8432158a014c03d0052204a04ec09d04aa02f2014c2b501b206bc01e8029018a056419c8af505ee13d4080832702f226fc18641798842165405c82e082030ce406c810102f2241c48081c9119505e62af8af508420d7471a839482b300f4484803d056a031406c831f114904062b38297017209e410c81010342156422c8555001e024c0708fb5001a073409a81c4818b00a40d782b5007a3d74097804104fa062c0ac84c502f20c9c48380d907d629bc06282071c7625d2193c28711b50c36209834f1c163af434b81830bda251c0ea89308373416412841af856a00a401e81af061a219421187c107da242419c89070372236c4f681d48373108c3e089090672241c0dc82a9114906e61f684230f8224242ca80bd20b206e2186c03d10ca0ad4211803d035e1f041f682e4856b06bc01e88e884530a1c15641af835e0b9c01441af845200f40d74229807a08a440942318bb614aa114c03d027a242401482e7045200a40c8803d069e382c276868f0ba2181446d8e010373219452c88ca810f13340c1808682bb060c809408b87d20364172403d811606e44078029007a0d3c0ae865315ea0ce427584f5103603cc130880703061a220aec08b007a06e4407802906720ecc40d408784ba404c118836a807b022c0dc880f0052207401e8353010e194c7ae8f9b100d021e04581b9101e114c40e403d901e20741458423103600f440384cf0ce61b1c36786d31c3a1ab42f680870a9617841a9815d030608047f4851a807b203c130841507d212a418686c70ca63874020827d1402021c064854b007a0f220dcc029052606441f0808b0052064414981b9100e0ad43fb82270c290ad61ba881a83733bd401440fd851640ba045c0fd056a03f40dc808b00521a5c2f6835915ea0ce41a384f501e6104c19340f384fa01040c58e4501e6137a1acc6970bda1a3470e80d907d20d9c1038fcf06b209747e688ae86b30364269877f06e2062c078835886e33f3446a436785ca2392079c27d025e01040794359825e1092193c0d9064e081c0ea89ab1f9d0c9e44f844b11c50b86203847d090e02520dcc1b901fa0ad606c83a081fb03f4109c3b111cd00f614b80b904fa04bc020818b013a109406480210a0e00f20dcc0290d1a19dc2b3821f031e0f6c0dc804b042509ce03e8259809e00320a5c297017209f409780410316052c73b422b809e117a0bcc27d025e01040c58e4501e6137c25d8e94821b012c08b408b81fa194c045810d07420fa434786970c0a1b242f68353095205e442c886d04ba060c703902b10be130c4374179858a38244f1806f114e0b3c456410d8556408a045c0fd0116194c1d0408b8052062c21180fd0ca60fa4346868f0cee181430e808b1f4a2bd42e684eb0456129c025810d005a40942a284c910d904361ac806081171a5c2f6868d0cee3874014818b01fa194c139808b09a6) (ReplayFast.packedGroup 6 0xc644034021804207321adc3ed07d21ffa1acc17502e212640b0434787d60fb4401407f80fe0ce61d38331874a2042110c39f102905e6475870710c102de0bc881680ff088405b857d046216bc434807f01aa205a03fc5af018a245403f88a904de21a40cb822308761b643a281a9122d01fe062807f1229088605b82210af90cbe03781a4844300a4062832f027a16bc1988323208a1d1436c86c9006208843dd4331827a00a4062832f0a9215ca197c3251f5e07c2191c81b01aa21b218cc2a910350c5e1548e0b062e243a166c02d05990c4640382ab875a229a0f8c3eb07da21b205bc0b703e208c6045881683e302dc2be88ed01ca076443440b78afa07c40148323016d05f642c803110d902de118817d08260aac1a780b70632098448e42ab87da0c944ff831082fb08c4134817d03b20c420bec32502fa09dc6858535069e0c940c082890826109c75e869704c217b4155881a82fb27b40be432587d60f9c487417d82fa1dc4456423184f614f47df801d098a08c425681d90ab907c60f8857c84d310842af847d06ba06941ca8e791d12198a0f8c26903e10c8e21182f684d309a432941f180520c8c478826910c2104c1a7807903e22282191c02904d221841f68fbf0a9223ca18dc04501410c460d8886c84d3039401440c384d2030c0d241f1808a07c2185c0d510b50bde072843c85ab060c43842d186aa01e2167c4f305090b062a7835309650a061f382e484870fb482c41f1844a07c20ecc25f01ae0762118c289030227720f8c195056907661f681b2839f0fac1f6887e8367104c1a7831883630fac4f68770834b150c7e041a3820e0a5c10f8561201a3e84765804f00d600320b5caf509ee00120aec16102e5051e0cc88ef028e23420a8c3f91fe5051e00f891902f606540c781470412206207dc12d0996163c07d41479672096c1518651117e22ac265812d028903ee0a381b1027603ea0a3c58f0c5206cc7898146826f0cb475082d5039d04160a2865081d7099c17b401f803e03ac3ac801f01d61374204878f03e205447e3810502d6007c07581f10f1e06940a8858104fe011426e822d0812079c08284ff1f8e05740688137015e2f5a0b5cf5d0111054600f849301d5045e0208e3a81d703ac00f81950a7a08940c28a550a02068c02080830cde065400b8468821f097c1a040eb803e03ac0cb8373003e03ac7ae8197034a110404488d11fbe2384220864b062213fc48d88bf040a13bc1138bf281d723bc07581a5003e05ac02a8117134e0544103810f1316265443e80d307ee044c15681d90c9e26440378e1d059e264a087c1a502d6007c0758055022e269c0874151934e054208bc01f0316045c027811505a200320a8c979110606f44cf410f920a06f443540eb91de03ac0d2816b051605440c0823101a6043c43e825b1d9108c60c0844f1da621f20a8c23112d103ae47781a5003e09fc0758151121a241446888bf07de060414482c11eba21aa075c1a5003e27144ca8971051206047ae80eb113108c643b81bd12a904de0448137179a402c43e41bd87ee11fa0d2c01f04fe037402284dd045a06942d984ff0f1e176c75c8393108a20b441a885109e606043e58801011201dc0ca8be8834b007c06e878f0b9a246a0b5cf5d003d05763e581fe826f02243258bcc821f0824069887c81db03b409b40fb82fe345200fc01f07be23ba062c4090461007e45580c51032057400f810f01ce2412062c81902ba007c08780fb018a3efc48240c59596402414e81ff0306234443588bf11c20b041de80c4821f0a740ff810e81f706f440c88d10412057440c886b10ea0a7480481ff0532060c18d88d10c9e1944192862f077a22fc144812d1ffa13c40cd816b01f615847654137865e0c14006409980920262073c29b0b9a0c8c0d280e70476090c0518137001d090e2e685311d61069622684f708c1057614087cb003e24120aac4d7098d007e00f88aa81d70fdc160401f803e060c2668154803f0c2c06e801f061605740d280ea803f0c2c06e85cd050237c475b801f12260e8c48641a58b9a3a9c6f8886a82bb034c04341559f2a246a075c29d03fe2b9c075410f863e246a07bc2430496069408740eb91560574435403589de06046c1402784fe04bc0aa8e450536165468880f7004e13dc27a8035079e03aa084cd8119a60a7c6d640558536173408483c71f2216ac27a805486372ce415240dd81ba390c40c42cd899e0b3433942e9899e19cc01782cd955e1b3a06ec81901ba0ba4407831b1026098455486c71c3a0b34193cfcd10390b361308aa90d9e18e426483f5083e174c745881506923dc416681c68637203c40d881313ea0ffc7b285d91d1e0ed43fb80b507ee207440b881505fe3f3420d859106b50bde20d901085d3204c40782e90b3613541fa84a90d9e18e417b88070fee00bc18d42f785d20fd425486c71c3a037440c8fcd0b36135417b84e5100e0fd425486cf0d5a18e40c18327068a146c0e382f91ee10c9e2008f6910620d240c78d7485ef0ac440742e99026206440782e9100e060c17b430d80ba360217bc80f1f2e201a174c81d13ea206a110c0f104423bec4e6859d20590b5e04d8c3883c309b40f042b581e238ec2808437127d01ee13c8a9300f603bc06740c58512080c0ce8465018908b60c58e4481bb)) (q (ReplayFast.packedGroup 6 0x34603f886c818708d4018407f8206043c091814b00fe0344061889d026a234a0a5c2bd00fe034406183b112f5048e15580d0821f01fc06880c301cf005446a407f80fe03440119003049101fe073807e82070c3c068407f8216099c08180d1082a0ec403f82a9126901fe068808b008600c403f810d84fa08b2085c27b11e1040e06d80e785ce00c206dc01511e5034605e80d1051609ec20a801d0062036c1dd83eb106e096c1a78463063e13b402588290a4a052c23b40db81a20b9405e40d1857a203a05ec015103901fe26282be807f043412840318afa01fc011803f07d600c4118403f81b600fc011841500fe00c442e88d30882043c463403181b600c4011841501ce034405e40e781b600fc073844103e1039e011828f002a05e414240bd817a218206dc02300fe0af406d88c7029a0af403f80db118e00fc01184150052234c1a0825d1fda227206dc0310046105406882bd042500fe018802300fe036c01f80e7017b094405e860281b700c4011807f01b6039e1d688cc81b70af420a83ad11d60346279810a8063008c03f880b051e00c43fb83ed059d00c620a82bd04ea203a011c573002b008c00a81af08460bdc0144015802a034406c880a8047007401180150062036c0e780d111a609844058e0b0d2e17b476a81a31189036e0188015005238340d240318062008a068c015035e231a018c0e70051008e00a857d004601fc01881b111a500c600a857d004601fc0c080290512124c44e834f02aa0974209885d1d7a074c1f388cc804700540d7807f118d005600a81af084610f401180310183090c12840318062030406883eb002a382c34b85ed014a068c42f40d18046022c06080e7002a21b2060c031002a030443683eb0365030601180150062082404585cd0926326c06d8123191900fe1d68866806306bc00a8860804700540d78423087a008c00a80310b360fac3fb831903b2062c705868f04421b54143823b03522032018c0150052008c01880e703b100c600a8347100627b41504023835e203a00ac023002a03640148e0d100e09ec40d825b099600c40c186d30bda078c406803f102e14b42758102807f0e940e3401580460b0400a802901a200140b880c1007e0562060c41307d60f14060877e82e30e9c16040d1802a0b041d680290816280415488a6807f0a6c205827d01a2062c097827302e200fc7c142c1802a166c1608318802b00a400a81d3000a24541d38302802b008c18182090052102c13d8a01064a0054456430384f6206a011c02906220c5c002c55f084202e42ca835d1d220e541818305000a008c251901f1a150c5e0d78471101d0c460d788ed035e0e9c407430f9c1a022a0ecc7f703b2202216ac0d104e6052a160ce0d005106960d2889c831b063410d85bf1e850af62d7802885671f2c21e42ab9f1e022a150c0a503b220f40d1882e8503011426e827f045901a6034837c8103108c21e808110b909ee7c7802884eb096c1a04029811600a403c42698d921814136845b018e13140168666846314dc464422184ca1a3c55986968367096c0d9885a81ef09847bd40278b2a062c14d8d11004e096426284d901ee091c71740ed880603b210fc3f11edd06a610f81a883c7096c0f141a3831e068a089c0d3022505be2be8954807f05bc01f41f583020a8207cce4f01f1078e1438e9883c3132c4e341a98536158457f41a58552234a0bcc4f10721013e705835d009d05560ec857c826b060c15e4117989a0e2c6ee401583060052086c60503e9036e0c082d481031bbc03f402180423ec202ac4391295014626982a6809f0784347401d803a01fc04e804f01b6007403f80c300a2031427c834f08260432028c0db003a01fc0c580c3025e014408b813480a30074040807e809f007403f818b025e014406d80c300aa04d44ff8221009d04d6027835b1026207440782c11019036e00e80db00fd0436213868f0d92203c40984a9103503162ca829b1a2200ee01d800c818701fc00e808b010304bc0c580451c7501e61988816803b007403c804f0822022c409881b04ea201a03cc01d063201e44ff808105520c42040c079003a27fc2394079803a0c6403c8413018600740404079818a01e42b9826905520aaa03cc0c5003a07c403c810d10c20cd442c410d882a031400e81f100f20434368803111420d3c187410d8bd61934794832f0269031600e81f110da22b4062857304d20c5a062c01d00f223c40f882e480f300740d48319003a01e481a80810187030c1d388a881870b441d388f881030e9c48a4079803a07c42b9841500f2216445683ad114e100c1ae81e111461a3c0f14079882a007404081a500de0d3c0f8842700f21a3c4368605206102060f88317055221b200ec07f056600740618fbd0116204c4078807103a0fa41a981830101030e03f82b3003a022c409880f0fee021c403401d9f7e031400e8099901e201c18f881c803b03147df801d13fe11c404c88af0502229a04cc31f08b900760628fbf003a04341d388a9063e245a00ec41302aa09ec29e801d09a201fc04c80c51f7e030c1a7842707620fb443141358972382a061c6970bda030c44f88a102262162061c6970bda1a3c302813510c205e41f680c2826b134c817404f805208c201dc135009e0c1401d802a82ab110c22281548633) (ReplayFast.packedGroup 6 0x7d401d88b681fb03f410dc1b511fd061601184ab007d03161fc825f054e3b3c32885270c0a18c40c2402b87e611fa013c5950536344412c812f032a009c06282770056045412741cd823205d20aec29b0146057207ac27901720684613856f0a5a024425284c10a8203d40e641e984763d0a0c8c2551d05041e2ef8106831b0fec66e8e8a820f064421a40f9801e07a203fc0f9031a01fa07cc21b20a101fe10d810700fe18cc1498191055e16c411e8f2b0af203e4094421d87fe007a038c0c700e200c203fc21d052e01fc79b400b80162f1c0548be2851f0a3c5fb82f917fd0a3e17982ed17f5000624a8000835302b40588bed05e62fba0b4c643085d0366103820903c503560a68169035206dc0e940c38186036414780d481870a2c14480c284a701cc0aa41eb8996094c2d1410f829a043c0d48fe502d105be1fc80d31fe50416144812d020a0f5201ac5e103ce13fc01a411387f209842d185f102de1b4c03785ed0ee2044c0f58323842e20fa0b7c3f904c2168c2f886d300e217b43b8816e85630ac418cc01f00510ac61588022862f008c01482b18562036a188c31109e2216a188c0d309e222d2187c86501a623a2185c30502f20c1e60d80a9192d0c160bc83038162029c61e408d853202320b6c48102d904c647e82b111e900e61fe83d31f0900ae098803900560c1c290424381ca0372110c5d91d6d039e0c0824301ce0e1c0b742138606046c0c0822083f7084c0bf822c809b05a40c081fa806b360c1818221009a00d408d430382fe060c06c42e59d66074a16fc11906b10b466f385131bc50b0616080dc859f0a2c23142c187fa0d5c78c42bf9152201c1d488a2857b11ec0e642ab88863f0a0f0c4cd03c10aa624b88a50996241a0ecc1d9075e06c2120c19d00e23fba07ac0f50481093e13b824e837700a400e802301b6223c2648015037507b601480b703ca036a0efc23b1e2d023e1308f788003077c28e808f0aa6000435f81ed1dd9005600a8b388543005432541e7802a079a0a3c015028d007e00a801e81bb005406e41ff802a07fa142c0151f9109ee00a8dfa84eb00548044273802a2512128c0151f11092600a8ae6848700545654235802a268a118c015103108b600a8826844300544904213802a20b20fdc01512dd07c600a889683d700544ae41e3802a25e20ecc0151335074e00a8998839f00544d241c5802a26f20dcc015121906ce00a8850836300544d041a9802a26b20d2c0151391067e00a8948832f0054489418b802a26ba0c3c015139505f600a88e082e300544224169802a26c20acc0151069055600a8990829b00544c0414b802a20ea09ac0151001048e00a8856823f0054499411b802a24da087c015110d042e00a887c8207005444a40e7802a21da06cc01512c1035600a89b2818700544b8404d802a2542001c18701b23a5400180c302420282001c0d91d2a061c06a823b0006142c0d48e7e8007036474a81870006039c71a80a105be1f3c02640db802a2412001c0d91d2a061c06a823b020e0a5c06d80c30142047c0fc85750af2000c0e340db81b6039e02b816881b7036474a818701aa09f411d812f1c76041c06d81c7069a38d416f811d1e121a9400a80dd1e2a02ac5fc8c0305de2ff206dc18708910366029816881af23c4069886c81ab04bc7fd8e4481a315ac75540c388ea07aa007c5970b32003a060c17b0ad205040a18b5c817b005445540b7802a21aa045c015173e246a040c4cd11d101e600a88fa809f0a1c1bd404d823623d201fc015123500c600a88d08053005448c4023802a22fa00ec8ef002b007400a80d701b21fdc00e801501b200a40188e0d0046201c0e3834b1f3900c600e827b002a036440d4015802a007401f80d5103a013c0268293006202fc03c87bb0cb21b1c70e8339016e089c79b823b0116159c57f4079809e3bd4026404f803a00fc05f80d51012013403c802900621d1436c86c908b61964262804f0f7501e600a801d208600fe018803f009a007403c8ef5002a21bc0c8859b067202dc0be86c71c3a0204045ceb3207d0206149821d0ace3d0c03fc23b15fd01e600e808104ce00743fb808b06160054437841507d6166c53386d90d92168c0be84c5009f01140cb82270ccd00fe01f82e7009b00740fd880e807f0af40148e0d116a036c00a8fab006222840e28a6680630074018832307be00c4329801c80630af4085401d803a013c014803f006201fc03c8415017a234c026819f06aa2322026c4c50996013444e40bd807e01e4018807f0322013c1f6834f09da17447ef88c480ff00fc02780e707da0b944634079807e039a027c03f00fe217201fc03f018202f201fc0bd007e0fb401480c30806013c03c40c3817a00fc7f2801510a610541f6802900620d3c15482e5033e208c0618840807f02f401f83ed0372206a05ec03f017a0ec4068826707d600a403f8031020610541a782a905ca17dc43980c31109040e03f80151115030e262804c817b00fc068801500fe201420a826707d600a401887fd06aa0b442fb87f9098a013417287fa807f030c01f810307da0b9405e403f82060fb405e8415007e203a081c0bd00fe00c40148281021e040c1d88862821f1fec1d88884817b043c1f681b90179043e03f8015100a0ec4445404d808a0132081c31f0ff1)))) (q (q (ReplayFast.packedGroup 6 0x6e403d89110006219c20080e504f2033c166890080f706e42e9841f00de229c003890f057202cc48082e910cd01be1128007121e06e47b2819510ce000c4888027117601ec03740b3800e243c0dc808f1222107c15c890109923d942008279019e229c272843103060c32047c0070372000c4338f6501ca229c7cc8900800701ec48783f905163fcc453808f117604bc724817b0166240400184c902ae23741078201040600b415a88cc8167011471d88cd070e2052047c261062501ee06988148043007c0148217043a086c1b4801f032a037413984e500f602cc36786d10c5a17ac1628317028e023c10c821d01c209740d0817b052e02dc13c8555004103860ca80bc80430384010408f8332007410d808f047b05f410380dc811f065418c821707e2086c0bd8319003e0aa4124808e8437007c10d80288443132c05e421b843608760cc801c8437087410d821707e2065414e8289017a10f47f9421d831e008a10dc0e5028d085e0dc801f0052066400e8199028e27fc21e818f002a06540a389ff017a054405b420d859202f20f9c1f3195e05ac65041f5838e059464f41f38352071c64e41ef87f614fa0f5cd5b02d635a20f2c1a91aad072e1c1835d1e5a2e6a00bc195002d00de17e8036838f0be401b41c5869a00da0ddc3a9006d06a6179803683370bc401b416d85de00da0b5c2ed006d059617d8036827b12c401b4139895e00da08fce811ce500e61ab803881e701ac079411584ca0902086c40705a903ee0ca831a81eb010408640d9832a109206ac47905b903460ca8114800f001c00f407584d603ea002c0750009028e17a803680b30d0c1e0833e809f00c40518028800b00140d1813d00b2013c18c801d00620924051c231070e02da027c319000a2bd427a8059027a028c068801f01aa013c70680f2809f01e402780310492036408f837b036103660db81b8809f01e40ac822d0366013c0a5407981b201e206ac0d502e1034657a84f50842157c78e8e2302d5028e0d180058632028c130801500b200c41188023041206041c38edd058602dc32881b90d92001455f80da80b3089402c407b957e09cc20c81c480b3016403d80d100ea03160c0802280b301ec068807500b2007c09e80f5005210f400a8261054e19443648015087a02dc0628659017903d668682b081a301d4051c13d0039016602c807b8842034457a84f50a821564051855f096e162202cc075003e108409e855f00f603d421e816d027239f471a8e830886008c0cd8165073a065402f805905560cb20cdc6d7010504e62af842102da03d42af813882db05b474f41399d820e6a07ac0e500f701d400f813d0abe04e407a83c900f505b61ae851e827310f40dd400198ce31d40008cce80eb04e42e9855f1c6a01d20b4c3af006d054e1c58389186d038e618838d1ae101d620e816880d7007c03584851d0901ae00f827f0442007c0358f65000e0222035c01f090a007c0e3821d03aa09fc2a88e6b13ea015c1ab819501ba01ac03a81190b06047435b817480eb007c0e3835701ba09fc071816d006e3d94003807480d7007c0e3835701ba08740ea827f0aa2038c0b680371eca025c04d806b0646054c1228075024e046421f4075851e0ea403a4153838e087413f8e6b09b2065402d823f006e054c0e581210352066a08ec4ff03d5038e00f81c713ea09fc1ab816d00b608740ca81e50706038c10685a71c8a028406e809709fe04740f5c30517890796735842f064233720eac5d9003d072e0ca805b023a054a00bc0170a65071e7c5801e837f0d4401b417f82fe14442898c8082ff320c28a8cba82db1b140b682da82c70f641b2800d8a460032098c09b050a30d2052c05700b6058a043c2e3006d01e60a5820302b1011e2658104807b02f413582e7004605fc08085af035e05f406d803f07ea07aa01bc0371c8601e201dc35d0d3500de473803b11fe00f401b813100f100f64fa8078806f22dc01d88ff006e071c03c841f053600f447e85cf049a218c04382b911e900f60e38079008e218c0a882870079011e0a78078806f00ec47f8079006e3d944514037853601e402380371145011e023865111fa228c0e38079004e06d446c81d5014a20ca023c863038e18140238941004e261c7e989b7097e01e2023c29b0b2a228c013812f032a1b2455f86370c0a071c47a88c9008e20420dec217039500ee0df88f5007602fc03c8fcd0db21b240f281bd11f906fe0df803b04be071c2768fcd0836384c20286d9068205ec45188b7008a0a0409788fd1c763f5c46441bf838e0c7a01dc07910c63d940df8e39038e384c18f8fcd12821b64364803a837f01e47c781ef01b906f607e886301ba0a2c0df81bd04120ab44da41ef837e0a2c12d81c70412400c15241bf800e232203bc1bf026a056403b81b2837f0a84129810a8337162c5e2804903de07cc7184131a0aa04c207ec5d90a763f748248321086500f601e88d880772afc0c1818110e624e448f80cb01ca00ec492807d140e24ea01ec1c7007901be2b18336807b00f4408404784c208241db8863017215b413e804700de095c0a9819b037d00f601e86d91f9a086a01ec1f510c603f445181950c0a0edc01e88c881fb196471580fc83eb3d9445184cb01fa19443648abf1ffe23d41f880cb01ca23dc464807d0412) (q (ReplayFast.packedGroup 6 0xbc7d44123803e0534091413f8462049c2bc80b7024215fc015819d02fa007c039819f005202f4265813f041d067e1178c20833b001c0ee817c8057026c73c81d1039600aa02ac01f0bc2001c02a80c500390666003801f006906060038c2f1696050c0dd819e82a30074124815081ef060407b4109800e04220cac05100f201cc0028c1083273afc421415b83a23c140ad418f8ab63fd20b9c0e501b505c600389d504563f6a0a7c17b07aa02f207ac0310392000a028c01d063209840288181030600fc01181730db21b8436485ed017a05c407a84c5029d05c600380b7087a1b5430c827700f101460c78319000e00fc0b88d5502e61b842f68193003a014411e419384c200720b8c01f0bc101460b882a300a20bdc03c418f840200740b8831904c20a8c327803f1c3a05ca05ac00701690626003828505ad03de1fa80f682f7082401841739f9a0b9200dc3650035015627f80548267066c6484069973601a41c140919ae605b46b2404982660124048417184f600720a9c09b050a305460c816d1825053e2d183e5140104ae00183a3032d0496181830681c7038c2bd80de81c7352c1c58c2e81bf054c07140cf8a16037a060c125023205ca03ac12b000e016c09080a1029e38d4060811900ae049c03a80dd045a07ec067836e829f04ac0908e3500b6015c0038357024e046406e807580ea02c40a740cf800e033c79b82b2825738d404fc09f025606a46db414f994605ac658414b83263ba209dc5091bda05ac6e841159aca05ac6b940df84723b82069c3150286004c31040c19aba05ac6b540759a5a365c6c68cf11a9e2ebc060837680ab079c6c1404788560842021d02d08a1008672188ed08022804010834506ae010c023894303063e740a589c1098a17647c64047808600841ab834508022804023807500aa316203ac1831151011e010805b1cb9010e0a7891680431004500814f004227fc25e8915008e010a02ecc81033631fa023c8a9122e0dfc4674043828e20940e28f9c8043011c021814f1f1e0b4c262891500060fc40108ffe808f053c2008a01000e10cc2ec8903008e13944a681e103060d246ba4047886617642008a01008e3e644a54047829e2afc010c3d70d8d001e0b8807502f6001c09d80210332011c02f819501a6045406f4047804204ec0ca88a901a6001c0b889ff004204ec467820900ba24540bd8047031e22f2069c13b03320084476405f91da034c43440218042017c1fd817080bf008420e805f0859020618784cd10b2034c0404171800e05660b4800282ab3974272405d8042176402e8e5c8297071462c413b8376001a03ac4bf0041001e01080dd032a001c1218f8f20aa207409d8807101601d440d413b8332203a003c199101e001c0ca8807101604ec40d814700eb01d40c788088277008406e83571f15001e09d8007103504ee0cc880f032a201c3fb80dd004219643638e1d20aa0c9a02ac4cd00a9020604088a0826b3a242bc83948257027c6e2411584be0622087c215016e10f4646804d037a084a085c0b707f211fc01840e984e613941098d80817f068c00f8029016e007c05f843d003a00540a881bd017902fe00e8015009d02d621e8c8c813f071c0b58de080f301e405981708117387404540719e8605f2017c319050a00bc002803e805f02fc039809f017e10f4010817d051a09b41fc859b0b1e02d40858031018e067406d81ed0d8e1b3436886450c4e17ac095811500e203a4016802f1eb20cca085c0bf087a38642a18223052640b401180e901e2083204fc0b700e605f404f843d003e00a41fc8285004200ac1378005044600fc79b8eb5030a0ccc13486d880e702dc00f802904da0a14010810b0056000c0398f330be2180c26284c90996387400280db017a01141058184821705f405b801f00520a14085803f1d661b6430286c9076e3ca40f6832f0061042e0028284820716bc020846c818f00c418c807784ce163c0ce843d04ea008405b81af007e0a3404586d91d6a18dc11b8333022a04ac13880450c7500ae00f802b00ee00c40018319036e05f203bc077028e04d40a581b302b2048c2c8828d016a0fe4132819d043e14a450386c70d9a1b4432286270bd604ac0e180c701d204ec016822d04e2122a015c43d021e01e40d0802b034a040c0d88155050e0e1a015c02b03c608a4085402b8392073c0f882870055068609a814b036605640e0812280cf11540338e3082af390c118414d9d6a051a042c12f052e182c0424147903a045e118905501b904160f580e1838e0792067c2391e9102ce03c81d3040a0532047c41d208101ee08b838d0712311a000c001192901be16d84431d05017602e84328007000c4758e430371000e00188a700f62444119806f119a082440a40758996060c145812d020a051403a86d90786299a03dc1b9083e174c002890b00f623ac15c8901037e02cc45d8f9309d60bfc20b8087067a19e43648abf011d02ce278807b11d606e42e9841f057224040df82bb011f27d4487407b8372174c2da400380de23340dc8f6500d6219c48783f900061a6447581b511ba0a1c23f8814800724440dc806b1eca219c001807a80df06e4037807b9c8623aa037c007121e06e403788a70996060c03d88bb031e023c488841f0ba6360415c84e480f701bc4538007121e) (ReplayFast.packedGroup 6 0x10620e8002807f0fec001403d8bae000a01cc357000500de2e98002806b10cc0014031885a000a017c42b000500b6214800280571004001402987fa000a013c0a31b0d008e0118cad02d6327a011c19b0146327200fc00308523a140998c92802f005c6568165195d005e0cd81a9197500560ed806b0a15003e0018357000e38d40378d5d0a0a357a005c1170006003c0058107002a003c04c80031eca1fda00ac003003a005c136881d001e005406e8357038a007c4078e130a2632ea00fc45b058e203a00ece430005005e001800f0016041c007809900d6206a00ac003001e03741ab81471f0a107434584ed002a32fc0cd8cb2802b000c06e8157028e16cc00784991cfe0b4c0228098801f000c00781c501ba0d5c0038e85002e007c09e81390a2614340018157038a03741ab83fd000e205c00e8dd71bb2377c7b4814703aa12ec3c984ff1c9e394473f82ab1bba057c03280450a9e153469c8061019a012c1808014802f000c0078e8502ae071406e8357002e1314011801d1baa049c0908d9300c603ec14f8141103d008e00181c501ba0d5c003801e802f000c0078e85038a03741ab8007002e007e6b3801d810e205a00bc003000e091c0078e85038a03741ab8817010e37546eb80171012339c2788dd8802f000c0078e8501ba0d5c0e28817010e375400c83fd000e005c165832901aa0c7401b80610cd6012c12c867706c201641f184ed083e207200bc00301ba005c0298038802f000c0ab80dd06ae001c030804505c2203a00ac2cf101d003e16080028017000c1dc84ff01ba0d5c0e28cbe800b177c001c00f000a3bd400140058046007c014800504a2005400b800b0062003c2d7800304e208c4003807700e1005e0058031001e16bc05b800504620edc0458602802b0014005803f006203ac06d400f800a002c00182310632003c21e8e0d002a030c00e80db004605ec07b40158006003c21e827d0082032450083cd01723afc002808500a1003e00e800500aa001413d80510632002c0018231003e03d4086804e800b000c1188015029202fc002800e802b000c00381770006005c0978005000e0a6c08f82310016026c00f80d1004e10f400a81950af620840c3818b052a042a013c29b0006002c13e80411c1a03cc03380c8802f001400b80c5004e064c0014027803e0134005823101ce007200bc09b050a001c00b843d181d005e0018231001f3afc095400b844a003c001800b000e007c0788027005a010402d80b7087a05fc1078028801f088c0074015802e08c2007c0071c02007c70c8015001e000c00580f1019e39ea013c015000609dc003801f0142077c15e8502802b000c00380451c76091470c800f0006001c00f801500a2178407f810e802b000c13b82b3000e011471d824b01e2003c0058015044a0014094903d1cde054a00ac00301fe02fa007c6ef001e000e001801d002a009c005807f044e00bc2ea8005050a026c62a85172096313a00ac027002a01fc015802f805e02f200ac015016e000c00f88f1023610f405a804302a100be00a80b7003e00a40be8eb5007d00ae2ea80050311005600a80030039009e001801d017a007c00a80b7005219643638e1d035e061200ac01f007a00a2001c02f002a00ac11880bd04ba0c640b78003016e05f40118207025a3b7401a865080070a7401380bf000a02f40178015005608c4003801f0996008c0968003006a19441ea814f0156098c07284e51e0a2f9a01ac4cb04ba1b240a28aa902e600c2001c12d099640bc7f981d70ca20fc4016814500062b0c018402f804e068c0158231005e062404d80bd000e007c014817d032e132c10380e302620aac739402f800a009e013802b830602f2013c29d003e178418c803f00560884013402b800e3bfa013c007003e17847278e5b1b01002e08c800a802f01cc60f400f813a009c028400b8016001c0938121001e08c40178f4b002e02dc0ff8195004e059c00e8319098a044a00bc007003e09f40208e0d08d9003e090800b096e049c007805104e2005c003801f020612d415b85b1029615fc2bc84fb005606ac24d80dd03ce0492007c01f0092036405b8e650bc20c6421e849d037a00c2005c00b0b6a049c007802f000e007c03c8171006901e6093800f005e001c03c80930ace066412c900c80f3003c0058007003e3c1404b80bb034e01e411c8297042603a468580b480f3049c007802f001612d425b8121000e007c0fc818f0aea056c0cc80f905be058414180530182032c2e38e6304e60424421402f8ac20a6400280c703f9003e00584b5024e12dc003800f00a216cc002814703120a1404d8213187e0a6c0ae8afb0165003e2da800b805e002c2d7811101ba05a40dc400b824e15e40178101096a12dc003801f0bc216cc00281470d16026c03c821302ba0a6c005800e80f3001c0ee80df0469003e2bc835f0255002e0938579005e040400f85e1000a026c14285b3028e02e425a84b70476092c00580ef001e111c5638079030230ea007c00702ba06b41098ac303ba0762005c24b0476003c00385070e2a002c0ae82128203007c0fe81010bc20a6400280c783f2069c04b402f8af2049c003802f00860a440f481f88087007c05f85e0805f02dc2bf81270242007c015817d027e10f419980430246031c018827309ca))) (q (q (ReplayFast.packedGroup 5 0xc5cd800b000e0c8401680190012003405880ad014e0094123802f0352301c62880131b4500be0398d6a804b0024001832100722e6c003802500e635b46b44025808e00e40018b9b00160c840038009001a029c0588019005a06a40128b2b007a36940098c52804b000c19080391736001c00481a9008e002c00680a7015a02c400c802d0a122aec6a68be51866004e1bc85571e090036643807303523312004c00300720b6c01d80468007016c01c80070012000c0058013013e012400681f280270024023803f0232004c24c80550afe12dc72884ff06fa0f2c0b083610149004e0238009002616140058057000e05d402a857f07063c141854013805a0d7409a4009800e004c02c8013008e012c02d803900120094093802f003a01840058f0500d60492012c0070026009402b803302da02442868dd0806701a46ff40259bca37b42868d728027004c023803900ea005402a8e7e8027015c00984c5008e016c01c80070242018c05082a880271314023836900b6001c0078b7f1af62efc6e4802502860c54009846b0be600ca032c06d00ca01da035c00b062232e40b58caa80b3045409d8deb02d6373a01eccc7015a3022006c03d001a01ac72e8080807b00f402c84fe801f003c03a8513000e38d4070400f800e003c2828513038e357a007c09f00e2003a03bce030a1a3602036c0651bf901a619d8bbe80cb019428285131b0501966ff85091af5012604f81050a12144c039816b1b8d011e0ac800a807701547274037889a110c0468e78805f001c02b81cc801b00e41548049061e132406b400980920552001c4c5000e091c03b800300120754272805b00ae025c0b180770006131400382470012025c0ea807900ca0252004c02d001201b418480468007075403b8079006e253c2728049000e001402d8057064203740178003010a1614090846d0ef20472001c02d00ae016c1cb800307b20032017c07701ba0c8402d81d500f21314003824709ca0124002802f010a00ec0018082805f00bc2c2857f024213f40348088810b07cc03fc1bb00bd01e62858e8280ef07542858e830d8a01bc23a82db0046161400d80b1001501ce168850d0a123782038c1c70a1a372a037c07102ca01ba038c0710336028c6da40719b7a05ac6ea406f8352071c6d9403b808200fc01d40278b0a00d200dc01b0336009a00dcd8902d6364a007c1c7001d000e00d8002808f011c00140218042000a033c1ef00050196047800280c703f40014061831a000a02cc1070005015625f800280a307dc001404f9f0a000a026cf690005012e207800280933d9400140459e36000a021c4e90005) (ReplayFast.packedGroup 4 0x39fc06a80ed00fa03ec00e800b0d16017c008805d0002050415f4013801a003c782800b0012003434580d5000600d402180050af2161409280130042017c00f80a9182e066c60a4013801a1a2c001800700f6143c06f400f801203545cd800f07a23cb4001857f0069003e004804f173500360048041001a013c16c400d80060112004c009002a00340058003001e2fe40578012801f002400a800d02d6002c00c80ad015e000c0078c928033000c7448bfc801b0054004800b0006003405680190006327a00cc0030012002c00a800d015a071c65d40158006005403780191d5a3c1402080511d823c541958e9e8033000c0048015001600646208dbd014e07d200cc0030012005400581c71896029c65d40159d12002c00180148013002c00180091d120056093801b0162008a004c01502ca028c001806f0016328400480a7005600fc7608c42802b0594051800b002a2fec0568ca0802b002c00a80a3016202bc5e740158146004e005800f17d602b4647400f8006009a006cbf9038e300a004c003006201047424003808e016c01c800700ae000c73e8e891d063a140c88e3505d61224221801500820d7478e8067006e0b6c00781791af22df46e38bbd1a82034c6fc4003808e00e4003800317360c8416d800900760192004c0470072)) (q (ReplayFast.packedGroup 1 0xa406a8003002612640268e7f1ca204dc029800b0376004c0048b9b001e2e1c093800300520134728800d1e0a13fc0038fdb1d86046424c81210d26) (ReplayFast.packedGroup 0 0x3474280010006005c0018035001a002c0dd8021000a01fa000c0091736))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24577 : (runProg 6 (evenMask 217) (s24577,get4 s24577 0) p24577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h39 h44 h56 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u72 (R u68 Z173 68) 72) 84)
  have u66 := (R u84 (R u72 (R u68 Z179 68) 72) 84)
  have u76 := (R u84 (R u72 (R u68 Z184 68) 72) 84)
  have u100 := (R u84 (R u72 (R u68 Z186 68) 72) 84)
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24577 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4916 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1413,Z6134,Z1413,Z1413⟩,⟨(R u109 Z2359 109),(R Z7264 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3430,Z7844,Z3430,Z3430⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z5132,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨(R u93 Z1536 93),(R Z6397 u64 64),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2556 113),(R Z7426 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3725⟩,⟨⟨(R Z959 u20 20),(R (R Z5278 u15 15) u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6572,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7533,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R Z4094 u76 76)⟩,⟨⟨(R u56 Z1210 56),Z5603,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2185 u108 108),Z7029,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3091 124),(R Z7681 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4956 u76 76) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1450 84),Z6224,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2420 109),Z7307,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3501⟩,⟨⟨Z568,(R (R Z5211 u15 15) u79 79),Z568,Z568⟩,⟨Z1627,Z6444,Z1627,Z1627⟩,⟨(R u113 Z2612 113),(R Z7447 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3797⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z5426,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1962,Z6624,Z1962,Z1962⟩,⟨(R u113 Z2921 113),Z7569,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4147⟩,⟨⟨(R u93 Z1281 93),Z5688,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2244 44),Z7091,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3181 u64 64),(R Z7711 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩,Z4442⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z5005 u76 76),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1488 93),(R Z6296 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2505 49),Z7354,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3582⟩,⟨⟨Z682,(R (R Z5233 u15 15) u79 79),Z682,Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6476,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2720 113),(R Z7466 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3861⟩,⟨⟨Z1108,(R Z5471 u100 100),Z1108,Z1108⟩,⟨(R u39 Z2001 39),(R Z6700 u64 64),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z2987 124),Z7619,(R u124 Z2987 124),(R u124 Z2987 124)⟩,(R (R (R Z4214 u15 15) u79 79) u100 100)⟩,⟨⟨Z1330,Z5805,Z1330,Z1330⟩,⟨(R u45 Z2303 45),Z7165,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3246,Z7746,Z3246,Z3246⟩,Z4536⟩⟩,⟨⟨⟨(R (R u72 Z403 72) u80 80),(R (R Z5062 u15 15) u79 79),(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z6348 u64 64) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2522,(R Z7400 u80 80),Z2522,Z2522⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5253 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z6524,Z1765,Z1765⟩,⟨(R Z2782 u120 120),Z7501,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3886⟩,⟨⟨Z1149,Z5537,Z1149,Z1149⟩,⟨(R u109 Z2116 109),(R Z6958 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3032 124),Z7649,(R u124 Z3032 124),(R u124 Z3032 124)⟩,(R (R Z4251 u15 15) u79 79)⟩,⟨⟨Z1370,Z6070,Z1370,Z1370⟩,⟨(R u109 Z2326 109),Z7210,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3314 u120 120),Z7782,(R Z3314 u120 120),(R Z3314 u120 120)⟩,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4923 u15 15) u76 76) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1425,Z6154,Z1425,Z1425⟩,⟨(R u109 Z2363 109),Z7279,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3455⟩,⟨⟨(R (R Z511 u66 66) u76 76),(R Z5150 u100 100),(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨(R u29 Z1555 29),Z6408,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,(R Z7431 u80 80),Z2575,Z2575⟩,Z3739⟩,⟨⟨(R u84 Z969 84),(R (R Z5284 u15 15) u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1920 u103 103),Z6584,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2844 56),(R Z7538 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩,(R Z4114 u76 76)⟩,⟨⟨Z1229,(R Z5616 u100 100),Z1229,Z1229⟩,⟨(R u44 Z2197 44),(R Z7069 u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7689,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4964 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1468 29),Z6240,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2469,(R Z7319 u64 64),Z2469,Z2469⟩,Z3527⟩,⟨⟨(R u44 Z575 44),(R (R Z5216 u15 15) u79 79),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R Z1631 u64 64),Z6450,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2616 113),(R Z7451 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3826⟩,⟨⟨(R u84 Z1037 84),Z5436,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1969,Z6656,Z1969,Z1969⟩,⟨Z2965,Z7578,Z2965,Z2965⟩,Z4182⟩,⟨⟨(R u93 Z1293 93),Z5723,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2251 44),(R Z7117 u64 64),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3205,Z7724,Z3205,Z3205⟩,Z4470⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z5015 u76 76) u100 100),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u93 Z1492 93),(R Z6302 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2509 113),(R Z7369 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3595⟩,⟨⟨(R Z718 u80 80),(R (R (R Z5237 u15 15) u79 79) u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6484,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u56 Z2748 56),(R Z7477 u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3874⟩,⟨⟨Z1119,Z5494,Z1119,Z1119⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6900 u64 64),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2997,Z7633,Z2997,Z2997⟩,(R (R Z4219 u15 15) u79 79)⟩,⟨⟨Z1350,Z5845,Z1350,Z1350⟩,⟨(R u109 Z2314 109),(R Z7188 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3261,(R Z7758 u64 64),Z3261,Z3261⟩,(R Z4555 u100 100)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z5067 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1508 29),Z6356,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2526 49),(R Z7407 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3649⟩,⟨⟨Z883,(R (R Z5259 u15 15) u79 79),Z883,Z883⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6536,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R Z2786 u120 120),(R Z7511 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R (R (R Z4056 u15 15) u76 76) u79 79)⟩,⟨⟨Z1167,Z5554,Z1167,Z1167⟩,⟨Z2136,(R Z6981 u64 64),Z2136,Z2136⟩,⟨Z3038,Z7654,Z3038,Z3038⟩,Z4322⟩,⟨⟨Z1386,Z6086,Z1386,Z1386⟩,⟨(R u45 Z2331 45),Z7234,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3335,Z7789,Z3335,Z3335⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z4927 u15 15) u76 76) u79 79) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1438 u20 20) u60 60),Z6184,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2383 45),(R Z7296 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3488⟩,⟨⟨(R Z537 u15 15),Z5163,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u93 Z1580 93),Z6420,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2588 49),(R Z7435 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3761⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R (R Z5297 u15 15) u79 79),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1937,Z6596,Z1937,Z1937⟩,⟨(R u56 Z2852 56),Z7543,(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R (R Z4122 u15 15) u79 79)⟩,⟨⟨(R u72 Z1235 72),Z5633,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2234,(R Z7080 u80 80),Z2234,Z2234⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7696 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4386⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4978 u76 76),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u29 Z1474 29),Z6260,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2485 u80 80),Z7334,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3545⟩,⟨⟨(R u44 Z584 44),(R (R Z5222 u15 15) u79 79),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1654,Z6456,Z1654,Z1654⟩,⟨(R u56 Z2640 56),(R Z7456 u80 80),(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3843⟩,⟨⟨(R u93 Z1076 93),Z5445,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,Z6668,Z1975,Z1975⟩,⟨(R u124 Z2973 124),Z7588,(R u124 Z2973 124),(R u124 Z2973 124)⟩,(R (R Z4196 u15 15) u79 79)⟩,⟨⟨Z1309,Z5745,Z1309,Z1309⟩,⟨(R u44 Z2260 44),(R Z7127 u64 64),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3209,(R Z7731 u64 64),Z3209,Z3209⟩,Z4510⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u79 79) u103 103),(R Z5037 u76 76),(R (R (R Z352 u67 67) u79 79) u103 103),(R (R (R Z352 u67 67) u79 79) u103 103)⟩,⟨(R u93 Z1496 93),(R Z6310 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2513 113),Z7383,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3615⟩,⟨⟨Z722,(R (R Z5242 u15 15) u79 79),Z722,Z722⟩,⟨Z1736,(R Z6492 u64 64),Z1736,Z1736⟩,⟨Z2768,(R Z7481 u80 80),Z2768,Z2768⟩,Z3878⟩,⟨⟨Z1141,Z5502,Z1141,Z1141⟩,⟨(R u56 Z2042 56),(R Z6936 u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3022 u60 60),Z7640,(R Z3022 u60 60),(R Z3022 u60 60)⟩,(R (R Z4230 u15 15) u79 79)⟩,⟨⟨Z1357,(R Z6042 u80 80),Z1357,Z1357⟩,⟨(R u109 Z2318 109),(R Z7194 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3294,(R Z7765 u64 64),Z3294,Z3294⟩,(R Z4570 u100 100)⟩⟩,⟨⟨⟨Z471,Z5088,Z471,Z471⟩,⟨(R u93 Z1528 93),Z6368,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),(R Z7413 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3674⟩,⟨⟨(R u84 Z920 84),(R (R Z5266 u15 15) u79 79),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u44 Z1823 44),Z6548,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7517,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,(R Z4070 u76 76)⟩,⟨⟨Z1195,Z5580,Z1195,Z1195⟩,⟨(R u44 Z2152 44),(R Z6991 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3051,Z7658,Z3051,Z3051⟩,(R Z4332 u100 100)⟩,⟨⟨Z1403,(R Z6110 u80 80),Z1403,Z1403⟩,⟨(R u45 Z2335 45),Z7243,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3373,Z7810,Z3373,Z3373⟩,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z4932 u15 15) u76 76) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u124 Z1443 124),Z6200,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2394 45),(R Z7301 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3495⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z5186,(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨(R u93 Z1592 93),Z6432,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2602 113),(R Z7442 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3765⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),(R (R Z5305 u15 15) u79 79),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z1946,Z6608,Z1946,Z1946⟩,⟨(R (R u56 Z2864 56) u64 64),Z7559,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,Z4134⟩,⟨⟨(R u84 (R u72 Z1244 72) 84),Z5658,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R Z2238 u108 108),Z7084,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7702,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4426⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z4996 u76 76),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1484 93),Z6284,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2492 49),(R Z7342 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3566⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5226 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1658 u80 80),Z6464,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2682 49),(R (R Z7460 u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3854⟩,⟨⟨Z1095,(R Z5464 u100 100),Z1095,Z1095⟩,⟨(R u39 Z1987 39),Z6678,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2983 124),Z7597,(R u124 Z2983 124),(R u124 Z2983 124)⟩,(R (R Z4206 u15 15) u79 79)⟩,⟨⟨Z1322,(R Z5777 u100 100),Z1322,Z1322⟩,⟨(R u45 Z2297 45),Z7139,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3234 u64 64),Z7737,(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4526⟩⟩,⟨⟨⟨(R u72 (R u68 Z391 68) 72),(R (R Z5058 u15 15) u79 79),(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨Z1500,(R Z6318 u80 80),Z1500,Z1500⟩,⟨(R u113 Z2517 113),(R Z7394 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3620⟩,⟨⟨Z796,(R (R (R Z5248 u15 15) u79 79) u100 100),Z796,Z796⟩,⟨(R (R Z1760 u66 66) u100 100),Z6504,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2778,(R Z7486 u80 80),Z2778,Z2778⟩,Z3882⟩,⟨⟨Z1145,(R Z5522 u100 100),Z1145,Z1145⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z6944 u80 80),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u124 Z3028 124),Z7644,(R u124 Z3028 124),(R u124 Z3028 124)⟩,(R (R Z4236 u15 15) u79 79)⟩,⟨⟨Z1362,Z6054,Z1362,Z1362⟩,⟨(R u109 Z2322 109),(R Z7199 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3302 124),Z7772,(R u124 Z3302 124),(R u124 Z3302 124)⟩,Z4594⟩⟩,⟨⟨⟨Z483,(R Z5117 u100 100),Z483,Z483⟩,⟨(R u93 Z1532 93),Z6384,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2551 113),(R Z7421 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3682⟩,⟨⟨(R Z934 u66 66),(R (R (R Z5271 u15 15) u79 79) u100 100),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u44 Z1832 44),Z6564,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7523,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R (R Z4082 u76 76) u100 100)⟩,⟨⟨Z1199,Z5593,Z1199,Z1199⟩,⟨Z2180,Z7004,Z2180,Z2180⟩,⟨(R u124 Z3083 124),Z7674,(R u124 Z3083 124),(R u124 Z3083 124)⟩,Z4344⟩,⟨⟨Z1408,Z6122,Z1408,Z1408⟩,⟨(R u45 Z2339 45),Z7249,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3385,Z7833,Z3385,Z3385⟩,(R Z4906 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4919 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1414,Z6146,Z1414,Z1414⟩,⟨(R u109 Z2360 109),Z7266,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3451,(R Z7845 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z5133,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨Z1552,(R Z6400 u64 64),Z1552,Z1552⟩,⟨(R u113 Z2557 113),(R Z7428 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3729⟩,⟨⟨(R Z960 u20 20),(R (R Z5279 u15 15) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 Z1905 109),Z6578,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2839 u103 103),Z7534,(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u56 Z1216 56),(R Z5610 u100 100),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2186 u108 108),(R Z7030 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3093 124),(R Z7684 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4959 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u124 Z1452 124),Z6228,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2435,Z7309,Z2435,Z2435⟩,Z3503⟩,⟨⟨(R u44 Z569 44),(R (R (R Z5212 u15 15) u79 79) u100 100),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1628 u64 64),(R Z6445 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2613 113),(R Z7448 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3799⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),Z5432,(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨Z1963,(R Z6626 u64 64),Z1963,Z1963⟩,⟨(R u113 Z2933 113),Z7573,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4155⟩,⟨⟨(R u93 Z1286 93),Z5693,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2246 44),Z7093,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3182 u64 64),Z7718,(R Z3182 u64 64),(R Z3182 u64 64)⟩,Z4450⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z5006 u76 76),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1489 93),(R Z6298 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),Z7356,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3585⟩,⟨⟨Z694,(R (R Z5234 u15 15) u79 79),Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6478,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2731,(R (R Z7467 u64 64) u80 80),Z2731,Z2731⟩,Z3866⟩,⟨⟨Z1111,Z5475,Z1111,Z1111⟩,⟨(R u39 Z2002 39),Z6704,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z2988 124),Z7625,(R u124 Z2988 124),(R u124 Z2988 124)⟩,(R (R (R Z4215 u15 15) u79 79) u100 100)⟩,⟨⟨Z1332,Z5809,Z1332,Z1332⟩,⟨(R u45 Z2305 45),(R Z7171 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3258,(R Z7747 u64 64),Z3258,Z3258⟩,Z4546⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R (R Z5063 u15 15) u79 79) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1505 29),Z6350,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2523 49),(R Z7402 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5256 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u39 Z1770 39),Z6528,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2783 u120 120),Z7502,(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z4050 u76 76)⟩,⟨⟨Z1154,(R Z5544 u100 100),Z1154,Z1154⟩,⟨(R u109 Z2121 109),(R Z6970 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3033 124),Z7650,(R u124 Z3033 124),(R u124 Z3033 124)⟩,Z4314⟩,⟨⟨Z1375,Z6078,Z1375,Z1375⟩,⟨(R u109 Z2328 109),Z7227,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,Z7783,Z3318,Z3318⟩,Z4615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4924 u15 15) u76 76) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1434 u20 20),Z6156,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2364 109),Z7284,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3456⟩,⟨⟨Z512,(R Z5156 u100 100),Z512,Z512⟩,⟨(R u29 Z1557 29),Z6410,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2577 49),(R Z7432 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3756⟩,⟨⟨(R u84 Z971 84),(R (R Z5292 u15 15) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1924,Z6586,Z1924,Z1924⟩,⟨(R u56 Z2846 56),Z7540,(R u56 Z2846 56),(R u56 Z2846 56)⟩,(R Z4116 u76 76)⟩,⟨⟨(R u72 Z1230 72),Z5620,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u44 Z2198 44),(R Z7070 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7691,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩,Z4378⟩⟩,⟨⟨⟨Z244,(R (R Z4969 u76 76) u100 100),Z244,Z244⟩,⟨(R u29 Z1469 29),Z6244,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2475,Z7320,Z2475,Z2475⟩,Z3528⟩,⟨⟨Z577,(R (R Z5217 u15 15) u79 79),Z577,Z577⟩,⟨(R Z1632 u64 64),Z6451,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2617 113),(R (R Z7452 u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3827⟩,⟨⟨Z1042,Z5437,Z1042,Z1042⟩,⟨Z1972,Z6658,Z1972,Z1972⟩,⟨(R Z2969 u60 60),Z7579,(R Z2969 u60 60),(R Z2969 u60 60)⟩,Z4183⟩,⟨⟨(R u93 Z1299 93),Z5732,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2253 44),Z7118,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3206,Z7725,Z3206,Z3206⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨Z300,(R (R Z5016 u76 76) u100 100),Z300,Z300⟩,⟨(R u93 Z1493 93),(R Z6303 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),Z7371,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3596⟩,⟨⟨(R Z719 u80 80),(R (R Z5238 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1712,Z6486,Z1712,Z1712⟩,⟨(R u56 Z2749 56),(R (R Z7478 u64 64) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3875⟩,⟨⟨Z1128,Z5497,Z1128,Z1128⟩,⟨(R u39 Z2035 39),Z6921,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2999,Z7634,Z2999,Z2999⟩,(R (R Z4220 u15 15) u79 79)⟩,⟨⟨Z1354,Z5855,Z1354,Z1354⟩,⟨(R u109 Z2315 109),(R Z7190 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3263,Z7759,Z3263,Z3263⟩,(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R Z5068 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1509 29),Z6360,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2528 49),(R Z7409 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3652⟩,⟨⟨(R Z905 u20 20),(R (R Z5261 u15 15) u79 79),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6538,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2787,Z7512,Z2787,Z2787⟩,(R Z4062 u76 76)⟩,⟨⟨Z1170,Z5575,Z1170,Z1170⟩,⟨Z2144,Z6982,Z2144,Z2144⟩,⟨Z3042,Z7655,Z3042,Z3042⟩,Z4326⟩,⟨⟨Z1394,Z6092,Z1394,Z1394⟩,⟨(R u45 Z2332 45),Z7238,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3337,(R Z7790 u64 64),Z3337,Z3337⟩,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z4928 u15 15) u76 76) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1439 u20 20) u60 60),Z6186,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7297 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3489⟩,⟨⟨Z554,Z5172,Z554,Z554⟩,⟨(R u93 Z1581 93),Z6426,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2589 49),(R Z7436 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3762⟩,⟨⟨(R u84 Z1019 84),(R (R Z5298 u15 15) u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1940,(R Z6598 u64 64),Z1940,Z1940⟩,⟨(R u56 Z2853 56),Z7544,(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R (R Z4123 u15 15) u79 79)⟩,⟨⟨(R u84 Z1238 84),Z5638,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2235,(R (R Z7081 u64 64) u80 80),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7697,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4388⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z4981 u76 76) u100 100),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1475 29),Z6272,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7337,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3546⟩,⟨⟨Z618,(R (R Z5223 u15 15) u79 79),Z618,Z618⟩,⟨(R Z1655 u80 80),Z6458,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7457 u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3847⟩,⟨⟨(R u93 Z1077 93),Z5449,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1976,(R Z6672 u64 64),Z1976,Z1976⟩,⟨(R u124 Z2975 124),Z7589,(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R (R Z4198 u15 15) u79 79)⟩,⟨⟨Z1311,Z5746,Z1311,Z1311⟩,⟨(R (R u44 Z2263 44) u60 60),Z7128,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3211,Z7733,Z3211,Z3211⟩,Z4518⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),(R Z5041 u76 76),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u93 Z1497 93),(R Z6312 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2514 113),Z7384,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3617⟩,⟨⟨Z789,(R (R Z5245 u15 15) u79 79),Z789,Z789⟩,⟨Z1737,Z6494,Z1737,Z1737⟩,⟨Z2769,(R (R Z7482 u64 64) u80 80),Z2769,Z2769⟩,Z3879⟩,⟨⟨Z1142,Z5515,Z1142,Z1142⟩,⟨(R u56 Z2044 56),(R Z6937 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3023 u60 60),Z7641,(R Z3023 u60 60),(R Z3023 u60 60)⟩,(R (R Z4231 u15 15) u79 79)⟩,⟨⟨Z1358,Z6046,Z1358,Z1358⟩,⟨(R u109 Z2319 109),(R Z7196 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3296 124),(R Z7767 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩,(R Z4572 u100 100)⟩⟩,⟨⟨⟨Z472,(R Z5092 u100 100),Z472,Z472⟩,⟨(R u93 Z1529 93),Z6370,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2532 49),(R Z7415 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3675⟩,⟨⟨(R u84 Z922 84),(R (R Z5267 u15 15) u79 79),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u44 Z1826 44),Z6550,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u39 Z2807 39),Z7520,(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R Z4074 u76 76)⟩,⟨⟨Z1196,(R Z5588 u100 100),Z1196,Z1196⟩,⟨Z2156,Z6992,Z2156,Z2156⟩,⟨(R u124 Z3079 124),(R Z7659 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩,Z4334⟩,⟨⟨Z1405,Z6114,Z1405,Z1405⟩,⟨(R u45 Z2336 45),Z7244,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3375,(R Z7811 u64 64),Z3375,Z3375⟩,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R (R Z4935 u15 15) u76 76) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1444 84),Z6212,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7303 u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3496⟩,⟨⟨(R (R (R Z563 u67 67) u76 76) u79 79),(R (R Z5208 u15 15) u79 79),(R (R (R Z563 u67 67) u76 76) u79 79),(R (R (R Z563 u67 67) u76 76) u79 79)⟩,⟨(R u93 Z1594 93),Z6434,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2603 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3774⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),(R (R Z5306 u15 15) u79 79),(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨Z1948,Z6610,Z1948,Z1948⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7560 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩,Z4136⟩,⟨⟨Z1254,(R Z5667 u100 100),Z1254,Z1254⟩,⟨(R Z2239 u108 108),Z7086,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3158,Z7703,Z3158,Z3158⟩,(R Z4429 u100 100)⟩⟩,⟨⟨⟨(R u72 Z277 72),(R Z4997 u76 76),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1485 93),Z6288,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2493 49),Z7348,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3569⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5228 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6470,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2708 113),(R Z7462 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3855⟩,⟨⟨Z1101,(R Z5466 u100 100),Z1101,Z1101⟩,⟨(R u39 Z1996 39),Z6680,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2984 124),Z7599,(R u124 Z2984 124),(R u124 Z2984 124)⟩,(R (R Z4210 u15 15) u79 79)⟩,⟨⟨Z1323,(R Z5778 u100 100),Z1323,Z1323⟩,⟨(R u45 Z2299 45),(R Z7144 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3235 u64 64),(R Z7740 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4528⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),(R (R Z5059 u15 15) u79 79),(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨(R u29 Z1501 29),(R Z6328 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2518 113),(R Z7396 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3632⟩,⟨⟨(R Z803 u8 8),(R (R Z5249 u15 15) u79 79),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1761 u66 66) u100 100),Z6512,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2779,(R (R Z7488 u64 64) u80 80),Z2779,Z2779⟩,Z3883⟩,⟨⟨Z1146,Z5526,Z1146,Z1146⟩,⟨(R u45 Z2084 45),(R (R Z6945 u64 64) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3029 124),Z7646,(R u124 Z3029 124),(R u124 Z3029 124)⟩,(R (R Z4246 u15 15) u79 79)⟩,⟨⟨Z1365,Z6062,Z1365,Z1365⟩,⟨(R u109 Z2323 109),(R Z7200 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3303 124),Z7773,(R u124 Z3303 124),(R u124 Z3303 124)⟩,Z4595⟩⟩,⟨⟨⟨Z491,Z5121,Z491,Z491⟩,⟨(R u93 Z1533 93),Z6388,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2553 113),(R (R Z7422 u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3684⟩,⟨⟨Z936,(R (R (R Z5272 u15 15) u79 79) u100 100),Z936,Z936⟩,⟨(R u44 Z1835 44),(R Z6566 u64 64),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2835 u120 120),Z7525,(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R Z4083 u76 76) u100 100)⟩,⟨⟨Z1201,(R Z5598 u100 100),Z1201,Z1201⟩,⟨Z2182,(R Z7008 u64 64),Z2182,Z2182⟩,⟨(R u124 Z3085 124),(R Z7677 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩,Z4346⟩,⟨⟨Z1409,Z6124,Z1409,Z1409⟩,⟨(R u109 Z2356 109),Z7251,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3417,Z7835,Z3417,Z3417⟩,(R Z4910 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4920 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1416,Z6148,Z1416,Z1416⟩,⟨(R u109 Z2361 109),(R Z7271 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3452,(R Z7847 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R Z5138 u100 100),(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨Z1553,Z6402,Z1553,Z1553⟩,⟨(R u113 Z2558 113),(R Z7429 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3732⟩,⟨⟨Z962,(R (R Z5280 u15 15) u79 79),Z962,Z962⟩,⟨(R u109 Z1906 109),Z6580,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2841 56),Z7535,(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z4102 u76 76)⟩,⟨⟨(R (R Z1222 u8 8) u20 20),(R Z5611 u100 100),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R Z2188 u108 108),(R Z7035 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3096 124),(R Z7686 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩,Z4366⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4960 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z6232 u64 64),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u44 Z2453 44),Z7312,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3505⟩,⟨⟨Z571,(R (R Z5213 u15 15) u79 79),Z571,Z571⟩,⟨(R Z1629 u64 64),(R Z6448 u64 64),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2614 113),(R Z7449 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3800⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),(R Z5433 u100 100),(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨Z1966,(R Z6628 u64 64),Z1966,Z1966⟩,⟨Z2942,Z7576,Z2942,Z2942⟩,Z4162⟩,⟨⟨(R u93 Z1287 93),Z5700,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2247 44),(R Z7094 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3183,Z7719,Z3183,Z3183⟩,Z4462⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z5007 u76 76),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1490 93),(R Z6300 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),(R Z7361 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3589⟩,⟨⟨Z695,(R (R Z5235 u15 15) u79 79),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6480,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2734,(R Z7474 u80 80),Z2734,Z2734⟩,Z3868⟩,⟨⟨Z1114,Z5476,Z1114,Z1114⟩,⟨Z2030,(R Z6708 u64 64),Z2030,Z2030⟩,⟨Z2990,(R Z7626 u64 64),Z2990,Z2990⟩,(R (R (R Z4216 u15 15) u79 79) u100 100)⟩,⟨⟨Z1341,Z5810,Z1341,Z1341⟩,⟨(R u45 Z2312 45),(R Z7173 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3259,Z7754,Z3259,Z3259⟩,Z4547⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z5064 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1506 29),Z6352,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2524 49),(R Z7403 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5257 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,(R Z6532 u64 64),Z1789,Z1789⟩,⟨(R Z2784 u120 120),Z7503,(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R (R (R Z4054 u15 15) u76 76) u79 79)⟩,⟨⟨Z1155,(R Z5545 u100 100),Z1155,Z1155⟩,⟨(R u109 Z2122 109),Z6972,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3034 124),(R Z7651 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩,Z4316⟩,⟨⟨Z1380,Z6080,Z1380,Z1380⟩,⟨Z2329,Z7232,Z2329,Z2329⟩,⟨Z3324,(R Z7786 u64 64),Z3324,Z3324⟩,Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4925 u15 15) u76 76) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1435 u20 20) u60 60),Z6164,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2365 109),Z7285,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3458⟩,⟨⟨Z522,Z5158,Z522,Z522⟩,⟨(R u29 Z1566 29),Z6412,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2578 49),(R (R Z7433 u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3758⟩,⟨⟨Z980,(R (R Z5293 u15 15) u79 79),Z980,Z980⟩,⟨Z1931,Z6588,Z1931,Z1931⟩,⟨(R u56 Z2847 56),Z7541,(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R Z4118 u76 76)⟩,⟨⟨(R u84 Z1232 84),Z5623,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u44 Z2199 44),(R Z7077 u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7692,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩,(R Z4382 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z4974 u76 76),Z247,Z247⟩,⟨(R u29 Z1471 29),Z6248,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7331 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3531⟩,⟨⟨(R u44 Z578 44),(R (R Z5220 u15 15) u79 79),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1650,Z6452,Z1650,Z1650⟩,⟨Z2628,(R Z7453 u80 80),Z2628,Z2628⟩,Z3829⟩,⟨⟨(R u29 Z1044 29),Z5441,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1973,Z6660,Z1973,Z1973⟩,⟨(R Z2970 u60 60),Z7583,(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4187⟩,⟨⟨Z1304,Z5733,Z1304,Z1304⟩,⟨(R u44 Z2255 44),Z7119,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3207,(R Z7726 u64 64),Z3207,Z3207⟩,Z4494⟩⟩,⟨⟨⟨(R (R Z321 u8 8) u15 15),(R Z5027 u76 76),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u93 Z1494 93),(R Z6304 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2511 113),Z7375,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3613⟩,⟨⟨(R Z720 u80 80),(R (R Z5240 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1723,Z6488,Z1723,Z1723⟩,⟨(R u56 Z2750 56),(R Z7479 u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3876⟩,⟨⟨Z1137,Z5498,Z1137,Z1137⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6932 u80 80),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z3011,Z7637,Z3011,Z3011⟩,(R (R Z4226 u15 15) u79 79)⟩,⟨⟨Z1355,Z5935,Z1355,Z1355⟩,⟨(R u109 Z2316 109),(R Z7191 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3291 124),Z7761,(R u124 Z3291 124),(R u124 Z3291 124)⟩,(R Z4562 u100 100)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z5071 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1510 29),Z6362,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2529 49),(R (R Z7410 u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3671⟩,⟨⟨(R Z906 u20 20),(R (R Z5262 u15 15) u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u44 Z1820 44),Z6540,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7513,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,(R Z4064 u76 76)⟩,⟨⟨Z1181,Z5576,Z1181,Z1181⟩,⟨(R u44 Z2150 44),Z6983,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3043,Z7656,Z3043,Z3043⟩,Z4327⟩,⟨⟨Z1396,(R Z6098 u64 64),Z1396,Z1396⟩,⟨(R u45 Z2333 45),Z7239,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3339,(R Z7793 u64 64),Z3339,Z3339⟩,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R Z4930 u15 15) u76 76) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1440,Z6188,Z1440,Z1440⟩,⟨(R u45 Z2385 45),(R Z7298 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3491⟩,⟨⟨(R (R (R Z559 u67 67) u76 76) u79 79),Z5173,(R (R (R Z559 u67 67) u76 76) u79 79),(R (R (R Z559 u67 67) u76 76) u79 79)⟩,⟨(R u93 Z1583 93),Z6428,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2590 49),(R Z7439 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3763⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),(R (R Z5301 u15 15) u79 79),(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨Z1943,(R Z6600 u64 64),Z1943,Z1943⟩,⟨(R u56 Z2856 56),(R Z7545 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩,(R (R Z4124 u15 15) u79 79)⟩,⟨⟨(R u84 (R u72 Z1239 72) 84),Z5646,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R Z2236 u108 108),Z7082,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7699,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4414⟩⟩,⟨⟨⟨(R Z273 u8 8),(R Z4986 u76 76),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u29 Z1477 29),Z6276,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7338,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3547⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5224 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1656 u80 80),Z6460,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7458 u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z3849⟩,⟨⟨(R u93 Z1082 93),(R Z5454 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1983 39),Z6674,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z2976 124),Z7591,(R u124 Z2976 124),(R u124 Z2976 124)⟩,(R (R Z4200 u15 15) u79 79)⟩,⟨⟨Z1316,(R Z5754 u100 100),Z1316,Z1316⟩,⟨(R (R u44 Z2265 44) u60 60),Z7131,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R Z3232 u64 64),Z7735,(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4519⟩⟩,⟨⟨⟨(R u72 (R u68 Z385 68) 72),(R Z5046 u76 76),(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨(R u93 Z1498 93),(R Z6314 u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2515 113),(R Z7387 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3618⟩,⟨⟨Z790,(R (R Z5246 u15 15) u79 79),Z790,Z790⟩,⟨Z1755,Z6496,Z1755,Z1755⟩,⟨Z2770,(R Z7484 u80 80),Z2770,Z2770⟩,Z3880⟩,⟨⟨Z1143,Z5516,Z1143,Z1143⟩,⟨(R u56 Z2047 56),(R Z6938 u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3024 u60 60),(R Z7642 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩,(R (R Z4234 u15 15) u79 79)⟩,⟨⟨Z1359,Z6050,Z1359,Z1359⟩,⟨(R u109 Z2320 109),(R Z7197 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3297 124),Z7770,(R u124 Z3297 124),(R u124 Z3297 124)⟩,(R Z4582 u100 100)⟩⟩,⟨⟨⟨Z475,Z5097,Z475,Z475⟩,⟨(R u93 Z1530 93),Z6380,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2549 113),(R Z7418 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3677⟩,⟨⟨(R u84 Z924 84),(R (R (R Z5268 u15 15) u79 79) u100 100),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u44 Z1829 44),Z6554,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2828,(R Z7521 u64 64),Z2828,Z2828⟩,(R Z4078 u76 76)⟩,⟨⟨Z1197,Z5589,Z1197,Z1197⟩,⟨Z2161,Z6995,Z2161,Z2161⟩,⟨(R u124 Z3080 124),Z7662,(R u124 Z3080 124),(R u124 Z3080 124)⟩,Z4336⟩,⟨⟨Z1406,Z6118,Z1406,Z1406⟩,⟨(R u45 Z2337 45),(R Z7247 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3378,(R Z7814 u64 64),Z3378,Z3378⟩,Z4731⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R (R Z4936 u15 15) u76 76) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u124 Z1446 124),Z6216,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2409 109),(R Z7305 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3498⟩,⟨⟨(R (R Z564 u67 67) u79 79),(R (R Z5209 u15 15) u79 79),(R (R Z564 u67 67) u79 79),(R (R Z564 u67 67) u79 79)⟩,⟨Z1606,Z6436,Z1606,Z1606⟩,⟨(R u113 Z2604 113),(R Z7444 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3793⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R (R Z5312 u15 15) u79 79),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨Z1956,Z6612,Z1956,Z1956⟩,⟨(R u49 Z2895 49),Z7567,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4138⟩,⟨⟨(R u29 Z1255 29),(R Z5671 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2240 u108 108),Z7087,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3179 u64 64),(R Z7704 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R Z4430 u100 100)⟩⟩,⟨⟨⟨Z281,(R Z5000 u76 76),Z281,Z281⟩,⟨(R u93 Z1486 93),(R Z6292 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2494 49),Z7349,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3575⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5229 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6472,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2713 113),(R Z7463 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3856⟩,⟨⟨Z1102,(R Z5467 u100 100),Z1102,Z1102⟩,⟨(R u39 Z1998 39),(R Z6688 u64 64),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z2985 124),(R Z7604 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩,(R (R Z4211 u15 15) u79 79)⟩,⟨⟨Z1327,Z5797,Z1327,Z1327⟩,⟨(R u45 Z2300 45),Z7159,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3237,Z7742,Z3237,Z3237⟩,Z4530⟩⟩,⟨⟨⟨(R u72 Z395 72),(R (R Z5060 u15 15) u79 79),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u29 Z1502 29),(R Z6336 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2519 113),(R Z7398 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5251 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1762 u66 66) u100 100),Z6516,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z2780,Z7493,Z2780,Z2780⟩,Z3884⟩,⟨⟨Z1147,Z5527,Z1147,Z1147⟩,⟨(R u109 Z2110 109),Z6948,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3030 124),Z7647,(R u124 Z3030 124),(R u124 Z3030 124)⟩,(R (R Z4247 u15 15) u79 79)⟩,⟨⟨Z1368,Z6066,Z1368,Z1368⟩,⟨(R u109 Z2324 109),(R (R Z7201 u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3306,Z7774,Z3306,Z3306⟩,Z4602⟩⟩,⟨⟨⟨Z492,Z5122,Z492,Z492⟩,⟨(R u93 Z1534 93),Z6392,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2554 113),(R Z7423 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3708⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5275 u15 15) u79 79) u100 100),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1841 u4 4),(R Z6568 u64 64),(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7530 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4086 u76 76)⟩,⟨⟨Z1203,Z5601,Z1203,Z1203⟩,⟨(R Z2183 u108 108),Z7023,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3087 124),Z7678,(R u124 Z3087 124),(R u124 Z3087 124)⟩,Z4350⟩,⟨⟨Z1410,Z6128,Z1410,Z1410⟩,⟨(R u109 Z2357 109),Z7257,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3422,(R Z7836 u64 64),Z3422,Z3422⟩,(R (R Z4911 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4922 u15 15) u76 76) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1419,Z6150,Z1419,Z1419⟩,⟨(R u109 Z2362 109),Z7278,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3454⟩,⟨⟨(R Z510 u66 66),Z5143,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u29 Z1554 29),Z6404,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2574,(R Z7430 u80 80),Z2574,Z2574⟩,Z3735⟩,⟨⟨(R u84 Z967 84),(R (R Z5283 u15 15) u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u109 Z1917 109),Z6582,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2843 56),Z7537,(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R Z4104 u76 76)⟩,⟨⟨(R u84 Z1228 84),(R Z5615 u100 100),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2189,(R Z7068 u80 80),Z2189,Z2189⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7688,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩,Z4370⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4961 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z6236 u80 80),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R Z2459 u64 64),Z7318,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3506⟩,⟨⟨(R u44 Z572 44),(R (R Z5215 u15 15) u79 79),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R Z1630 u64 64),Z6449,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2615 113),(R Z7450 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3823⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),Z5434,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1967,Z6654,Z1967,Z1967⟩,⟨Z2946,(R Z7577 u64 64),Z2946,Z2946⟩,Z4170⟩,⟨⟨(R u93 Z1292 93),Z5701,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2249 44),(R Z7106 u64 64),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3195,Z7723,Z3195,Z3195⟩,Z4466⟩⟩,⟨⟨⟨Z293,(R (R Z5014 u76 76) u100 100),Z293,Z293⟩,⟨(R u93 Z1491 93),(R Z6301 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),Z7362,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3591⟩,⟨⟨Z696,(R (R Z5236 u15 15) u79 79),Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6482,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2743,(R Z7475 u80 80),Z2743,Z2743⟩,Z3873⟩,⟨⟨Z1117,Z5479,Z1117,Z1117⟩,⟨(R u39 Z2032 39),(R Z6712 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2991,(R Z7631 u64 64),Z2991,Z2991⟩,(R (R Z4218 u15 15) u79 79)⟩,⟨⟨Z1349,Z5816,Z1349,Z1349⟩,⟨(R u109 Z2313 109),Z7176,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3260,Z7755,Z3260,Z3260⟩,Z4550⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R Z5066 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1507 29),Z6354,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2525 49),(R Z7406 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3647⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5258 u15 15) u79 79) u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6534,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2785,Z7504,Z2785,Z2785⟩,(R (R (R Z4055 u15 15) u76 76) u79 79)⟩,⟨⟨Z1158,(R Z5550 u100 100),Z1158,Z1158⟩,⟨(R u109 Z2128 109),Z6973,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3035 124),Z7652,(R u124 Z3035 124),(R u124 Z3035 124)⟩,Z4318⟩,⟨⟨Z1383,Z6082,Z1383,Z1383⟩,⟨(R u45 Z2330 45),Z7233,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3328,Z7787,Z3328,Z3328⟩,Z4619⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R Z4926 u15 15) u76 76) u79 79),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R Z1437 u20 20) u60 60),Z6180,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2382,(R Z7295 u80 80),Z2382,Z2382⟩,Z3470⟩,⟨⟨Z536,Z5160,Z536,Z536⟩,⟨(R u29 Z1568 29),Z6416,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2579 49),(R Z7434 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3759⟩,⟨⟨(R Z988 u67 67),(R (R Z5296 u15 15) u79 79),(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1936,Z6592,Z1936,Z1936⟩,⟨(R u56 Z2850 56),Z7542,(R u56 Z2850 56),(R u56 Z2850 56)⟩,(R Z4119 u76 76)⟩,⟨⟨(R u84 (R u72 Z1233 72) 84),Z5632,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨Z2209,(R Z7078 u80 80),Z2209,Z2209⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7694,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R Z4384 u100 100)⟩⟩,⟨⟨⟨Z267,(R Z4977 u76 76),Z267,Z267⟩,⟨(R u29 Z1473 29),Z6252,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7332,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3536⟩,⟨⟨(R u44 Z581 44),(R (R Z5221 u15 15) u79 79),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1653 u80 80),Z6454,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u56 Z2634 56),(R Z7455 u80 80),(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3830⟩,⟨⟨(R u93 Z1070 93),Z5443,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1974,Z6664,Z1974,Z1974⟩,⟨(R Z2972 u60 60),(R Z7587 u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩,(R (R Z4194 u15 15) u79 79)⟩,⟨⟨Z1307,Z5738,Z1307,Z1307⟩,⟨(R u44 Z2257 44),Z7123,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3208,(R Z7729 u64 64),Z3208,Z3208⟩,Z4506⟩⟩,⟨⟨⟨(R u72 Z329 72),(R Z5036 u76 76),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1495 93),(R Z6308 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2512 113),(R Z7376 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3614⟩,⟨⟨(R Z721 u80 80),(R (R Z5241 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1735,(R Z6489 u64 64),Z1735,Z1735⟩,⟨Z2754,(R Z7480 u80 80),Z2754,Z2754⟩,Z3877⟩,⟨⟨Z1139,Z5501,Z1139,Z1139⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6934 u80 80),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z3018,Z7638,Z3018,Z3018⟩,(R (R Z4227 u15 15) u79 79)⟩,⟨⟨Z1356,Z6030,Z1356,Z1356⟩,⟨(R u109 Z2317 109),(R Z7192 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3293,(R Z7762 u64 64),Z3293,Z3293⟩,(R Z4564 u100 100)⟩⟩,⟨⟨⟨Z459,(R (R Z5072 u15 15) u79 79),Z459,Z459⟩,⟨(R u93 Z1527 93),Z6366,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),(R Z7411 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3672⟩,⟨⟨(R Z907 u20 20),(R (R Z5263 u15 15) u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1821,Z6546,Z1821,Z1821⟩,⟨(R u56 Z2796 56),Z7514,(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R Z4068 u76 76)⟩,⟨⟨Z1193,Z5579,Z1193,Z1193⟩,⟨(R u44 Z2151 44),Z6987,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3044,Z7657,Z3044,Z3044⟩,(R Z4330 u100 100)⟩,⟨⟨Z1402,(R Z6100 u64 64),Z1402,Z1402⟩,⟨(R u45 Z2334 45),Z7242,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3372,(R Z7795 u64 64),Z3372,Z3372⟩,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R Z4931 u15 15) u76 76) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1441 84),Z6192,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7299 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3493⟩,⟨⟨(R (R (R Z560 u67 67) u76 76) u79 79),Z5185,(R (R (R Z560 u67 67) u76 76) u79 79),(R (R (R Z560 u67 67) u76 76) u79 79)⟩,⟨(R u93 Z1590 93),Z6430,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2591 49),(R Z7440 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3764⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R (R Z5302 u15 15) u79 79),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨Z1945,Z6606,Z1945,Z1945⟩,⟨(R u56 Z2859 56),Z7558,(R u56 Z2859 56),(R u56 Z2859 56)⟩,Z4130⟩,⟨⟨(R u72 Z1241 72),Z5657,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2237 u108 108),Z7083,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7700,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4422⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4989 u76 76),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1483 29),Z6280,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2490 49),Z7341,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3564⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z5225 u15 15) u79 79) u100 100),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1657 u80 80),Z6462,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7459 u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3850⟩,⟨⟨(R u93 Z1083 93),Z5459,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1984 39),Z6676,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2979,(R Z7596 u64 64),Z2979,Z2979⟩,(R (R Z4202 u15 15) u79 79)⟩,⟨⟨Z1321,(R Z5772 u100 100),Z1321,Z1321⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z7136 u64 64),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R Z3233 u64 64),Z7736,(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4520⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),(R Z5049 u76 76),(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨(R u93 Z1499 93),(R Z6316 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2516 113),Z7390,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3619⟩,⟨⟨Z793,(R (R Z5247 u15 15) u79 79),Z793,Z793⟩,⟨(R Z1759 u100 100),Z6500,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2777,(R (R Z7485 u64 64) u80 80),Z2777,Z2777⟩,Z3881⟩,⟨⟨Z1144,Z5521,Z1144,Z1144⟩,⟨(R u72 Z2071 72),(R Z6941 u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z3026 124),Z7643,(R u124 Z3026 124),(R u124 Z3026 124)⟩,(R (R Z4235 u15 15) u79 79)⟩,⟨⟨Z1360,Z6052,Z1360,Z1360⟩,⟨(R u109 Z2321 109),(R Z7198 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3300,Z7771,Z3300,Z3300⟩,(R Z4587 u100 100)⟩⟩,⟨⟨⟨Z478,Z5110,Z478,Z478⟩,⟨(R u93 Z1531 93),Z6382,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),(R Z7419 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3680⟩,⟨⟨Z927,(R (R (R Z5270 u15 15) u79 79) u100 100),Z927,Z927⟩,⟨Z1830,Z6556,Z1830,Z1830⟩,⟨Z2831,Z7522,Z2831,Z2831⟩,(R Z4080 u76 76)⟩,⟨⟨Z1198,Z5592,Z1198,Z1198⟩,⟨Z2171,Z7003,Z2171,Z2171⟩,⟨(R u124 Z3082 124),(R Z7666 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩,Z4342⟩,⟨⟨Z1407,Z6120,Z1407,Z1407⟩,⟨(R u45 Z2338 45),Z7248,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3382,(R Z7816 u64 64),Z3382,Z3382⟩,(R (R (R Z4904 u15 15) u76 76) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4955 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6220,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2411 109),(R (R Z7306 u64 64) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3500⟩,⟨⟨Z566,(R (R Z5210 u15 15) u79 79),Z566,Z566⟩,⟨Z1623,Z6440,Z1623,Z1623⟩,⟨(R u113 Z2605 113),(R Z7445 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3794⟩,⟨⟨(R u84 Z1030 84),(R Z5421 u100 100),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1961,Z6616,Z1961,Z1961⟩,⟨(R u49 Z2902 49),Z7568,(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4146⟩,⟨⟨(R u29 Z1267 29),Z5675,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u44 Z2243 44),Z7089,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3180 u64 64),Z7706,(R Z3180 u64 64),(R Z3180 u64 64)⟩,Z4434⟩⟩,⟨⟨⟨Z283,(R (R Z5002 u76 76) u100 100),Z283,Z283⟩,⟨(R u93 Z1487 93),(R Z6294 u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2496 49),(R Z7352 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3581⟩,⟨⟨Z671,(R (R Z5230 u15 15) u79 79),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6474,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2719 113),(R Z7464 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3857⟩,⟨⟨Z1107,(R Z5468 u100 100),Z1107,Z1107⟩,⟨(R u39 Z2000 39),Z6696,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u124 Z2986 124),(R Z7611 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R (R Z4212 u15 15) u79 79)⟩,⟨⟨Z1328,Z5800,Z1328,Z1328⟩,⟨(R u45 Z2301 45),(R Z7162 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3242,Z7745,Z3242,Z3242⟩,Z4534⟩⟩,⟨⟨⟨(R u72 (R u68 Z398 68) 72),(R (R Z5061 u15 15) u79 79),(R u72 (R u68 Z398 68) 72),(R u72 (R u68 Z398 68) 72)⟩,⟨(R u29 Z1503 29),(R Z6340 u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2521 113),(R Z7399 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5252 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1763 u66 66),Z6520,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2781 u120 120),(R Z7500 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3885⟩,⟨⟨Z1148,(R Z5532 u100 100),Z1148,Z1148⟩,⟨(R u109 Z2115 109),Z6951,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3031 124),Z7648,(R u124 Z3031 124),(R u124 Z3031 124)⟩,(R (R Z4250 u15 15) u79 79)⟩,⟨⟨Z1369,Z6068,Z1369,Z1369⟩,⟨(R u109 Z2325 109),Z7207,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3309 124),(R Z7775 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩,Z4604⟩⟩,⟨⟨⟨Z504,Z5125,Z504,Z504⟩,⟨(R u93 Z1535 93),Z6396,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2555 113),(R Z7425 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3710⟩,⟨⟨(R Z958 u20 20),(R (R (R Z5276 u15 15) u79 79) u100 100),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6570,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7531,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R Z4087 u76 76)⟩,⟨⟨(R u56 Z1205 56),Z5602,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2184 u108 108),(R Z7026 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3089 124),Z7680,(R u124 Z3089 124),(R u124 Z3089 124)⟩,Z4352⟩,⟨⟨Z1411,Z6130,Z1411,Z1411⟩,⟨(R u109 Z2358 109),Z7259,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3427,(R Z7839 u64 64),Z3427,Z3427⟩,(R Z4912 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24577 ok24577)
