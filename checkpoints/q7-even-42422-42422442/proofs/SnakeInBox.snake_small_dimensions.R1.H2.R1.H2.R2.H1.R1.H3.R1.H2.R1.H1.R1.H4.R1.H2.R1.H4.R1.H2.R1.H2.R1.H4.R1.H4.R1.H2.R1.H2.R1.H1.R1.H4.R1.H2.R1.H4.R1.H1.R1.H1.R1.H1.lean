import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s34128 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 138001998282800) (lf 57349)) (node (lf 10268876937) (lf 1335420) (lf 792723697592205344) (lf 10268876937)) (node (lf 2056363) (lf 9371729699350954491928) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 7896017207143898185774) (lf 6510338079) (lf 6510338079))) (node (node (lf 40133852274697) (lf 3391829) (lf 1130537662861443182) (lf 40133852274697)) (node (lf 1368227) (lf 1008911876090257472) (lf 9076590809066900946982) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 7895981168451274506268) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 7896125297933001785398) (lf 1892455) (lf 1892455))) (node (node (lf 783705509597364358) (lf 864780748316999696) (lf 8781713103371979554824) (lf 783705509597364358)) (node (lf 61026049777679) (lf 9371630615761105649680) (lf 1108015263993741420) (lf 61026049777679)) (node (lf 1504253957957566478) (lf 9371729702649489375262) (lf 1504253957957566478) (lf 1504253957957566478)) (node (lf 893033) (lf 1130511267736879112) (lf 893033) (lf 893033))) (node (node (lf 86321931657349) (lf 918820090991370268) (lf 936830091722489876) (lf 86321931657349)) (node (lf 9002857885867424645268) (lf 954842291477479440) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134423) (lf 12885491776) (lf 14430134423) (lf 14430134423)) (node (lf 9408965512754617893054) (lf 1130500273559961622) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597575) (lf 3359023) (lf 1130531062167699512) (lf 1597575)) (node (lf 85837127663780156267462668) (lf 107213927448620) (lf 936849882931986464) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 7896071238244798824472) (lf 12685058221) (lf 12685058221)) (node (lf 6510321697) (lf 918829986596061230) (lf 6510321697) (lf 6510321697))) (node (node (lf 9597722763) (lf 3318163) (lf 6789077433839769534472) (lf 9597722763)) (node (lf 10847144912192639614982) (lf 139651063988296) (lf 1062958375522631728) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 7822239228152575868956) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 9371864829330008408128) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 1144021517400522768) (lf 1107962482066194444) (lf 44531361882121)) (node (lf 35737416622125) (lf 7084261372214724771856) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436448841) (lf 864777998195752990) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 698140415009931276) (lf 2007157) (lf 2007157))) (node (node (lf 30238247673875) (lf 774708756708950046) (lf 8707745989688981749780) (lf 30238247673875)) (node (lf 135801968320663) (lf 6420169582758764707864) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101239449) (lf 14228095060) (lf 15101239449) (lf 15101239449)) (node (lf 3293443) (lf 90168208162848) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 1130537660042870852) (lf 4630683653)) (node (lf 105014031999119) (lf 98966985834548) (lf 1044949469739221024) (lf 105014031999119)) (node (lf 17114341567) (lf 963853891463200792) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 1144009971320455214) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093899) (lf 3342709) (lf 6493992579054663139336) (lf 112710479093899)) (node (lf 8633859947400709554314) (lf 1144030864524427348) (lf 9076680890955053170744) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 7822338307344378200092) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 1144031961552699464) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114910844559501) (lf 878307490654584856) (lf 108861180870670) (lf 114910844559501)) (node (lf 105564995961004) (lf 9664692240) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839167571) (lf 95669054717996) (lf 5839167571) (lf 5839167571)) (node (lf 17114783959) (lf 137998239006734) (lf 17114783959) (lf 17114783959))) (node (node (lf 100615582834823) (lf 954870333990141982) (lf 108861717741590) (lf 100615582834823)) (node (lf 12416639157) (lf 7084261376612771282968) (lf 12416639157) (lf 12416639157)) (node (lf 2056413) (lf 7822230229749414133804) (lf 2056413) (lf 2056413)) (node (lf 3260685) (lf 129750627352608) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 1071971070926241872) (lf 2617319431)) (node (lf 18143888220177) (lf 954870335600754742) (lf 8707655926492527198244) (lf 18143888220177)) (node (lf 869299194305118384) (lf 94568469331996) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693637) (lf 954862085371232308) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980976582788) (lf 3473791) (lf 9076680864566774104072) (lf 7527046286980976582788)) (node (lf 103915728511117) (lf 139646433460291) (lf 8707800059272789360708) (lf 103915728511117)) (node (lf 114912724033677) (lf 112160789856286) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452463) (lf 129752774959212) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 711654507528044572) (lf 8781713106670514438158) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 7527082309176361648144) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832804037) (lf 11677958190) (lf 14832804037) (lf 14832804037)) (node (lf 1908921) (lf 738675560972320788) (lf 1908921) (lf 1908921))) (node (node (lf 31337759301653) (lf 13087703092) (lf 7674728322658879438870) (lf 31337759301653)) (node (lf 417835) (lf 10201563160) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 1144008871808401452) (lf 6510321693) (lf 6510321693)) (node (lf 3522841) (lf 882796796832153638) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 1130531061630828592) (lf 155659)) (node (lf 1269787) (lf 783720904101576748) (lf 1071946878649925664) (lf 1269787)) (node (lf 4362575917) (lf 7527082313574408159256) (lf 4362575917) (lf 4362575917)) (node (lf 1040479) (lf 7084369475098456277038) (lf 1040479) (lf 1040479))) (node (node (lf 9740205143286557491204) (lf 3539285) (lf 891789701160206344) (lf 9740205143286557491204)) (node (lf 10773348927598900822020) (lf 107215269625920) (lf 1062958374851543078) (lf 10773348927598900822020)) (node (lf 954875284410613892) (lf 6641611578635998052380) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7986864231) (lf 8265105215404137693238) (lf 7986864231) (lf 7986864231))) (node (node (lf 1187857) (lf 107212047974416) (lf 666609712812425228) (lf 1187857)) (node (lf 97318524477583) (lf 6641530507245635469328) (lf 8781713142954398154832) (lf 97318524477583)) (node (lf 1504262754990112782) (lf 8264952079822667284510) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 892977) (lf 1130517864806744072) (lf 892977) (lf 892977))) (node (node (lf 99516339626117) (lf 963856087936163868) (lf 1098959680723746836) (lf 99516339626117)) (node (lf 65424767508503) (lf 1143993478645612560) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577650839) (lf 123158187999296) (lf 16577650839) (lf 16577650839)) (node (lf 1040481) (lf 138001998069782) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1335443) (lf 3506479) (lf 138001998446660) (lf 1335443)) (node (lf 990878240020267148) (lf 95662343831587) (lf 108864805044256) (lf 990878240020267148)) (node (lf 4362592311) (lf 954846689523990552) (lf 4362592311) (lf 4362592311)) (node (lf 15101305041) (lf 1144009971320029230) (lf 15101305041) (lf 15101305041))) (node (node (lf 13624500363) (lf 3514795) (lf 8559964864919107715080) (lf 13624500363)) (node (lf 819750800901554310) (lf 1008918473160097859) (lf 8707800048277673082928) (lf 819750800901554310)) (node (lf 12101532530700077006856) (lf 864776895194464284) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7449976939) (lf 963875881695756352) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398537) (lf 734173610880778264) (lf 936857583540109324) (lf 44533509398537)) (node (lf 4362477615) (lf 711647914283483152) (lf 4362477615) (lf 4362477615)) (node (lf 5436448785) (lf 963857187447832606) (lf 5436448785) (lf 5436448785)) (node (lf 16443547829) (lf 747682759690207244) (lf 16443547829) (lf 16443547829))) (node (node (lf 30238650327059) (lf 810734798842003486) (lf 1062958373643583508) (lf 30238650327059)) (node (lf 9076626847213796245654) (lf 702645109585575960) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 139652339056726) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 107756703186971) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 127556637646952) (lf 11074084997)) (node (lf 999903581552459918) (lf 963877534721294388) (lf 1062977062656868384) (lf 999903581552459918)) (node (lf 12819226783) (lf 1143997876692549656) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 864790089333997620) (lf 1925315) (lf 1925315))) (node (node (lf 95118293082253) (lf 3342711) (lf 8707655911099364409352) (lf 95118293082253)) (node (lf 59926672416805) (lf 117658683932758) (lf 1071965575314260024) (lf 59926672416805)) (node (lf 100344827885064449117683724) (lf 7896161312436369653788) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1067481769849749676) (lf 7896161338824648720460) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7674638247921714299016) (lf 918841536568459288) (lf 1107963581577822222) (lf 7674638247921714299016)) (node (lf 105564995944592) (lf 774698305577123856) (lf 105564995944592) (lf 105564995944592)) (node (lf 14430134419) (lf 112161729380396) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421719) (lf 882790748645785614) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615985488007) (lf 1008913529518686238) (lf 1071939182068498454) (lf 100615985488007)) (node (lf 106115288703129) (lf 8264852997332330070040) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056415) (lf 7896026213243641315372) (lf 2056415) (lf 2056415)) (node (lf 3375377) (lf 138005219033120) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 1062977065811017832) (lf 9597689991)) (node (lf 53328528777233) (lf 107214598537270) (lf 7674728330355460833316) (lf 53328528777233)) (node (lf 106115490054320) (lf 105563585773596) (lf 106115490054320) (lf 106115490054320)) (node (lf 6778560549) (lf 9371909858729212428340) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154255887) (lf 878285499884830736) (lf 1071965572093034504) (lf 3154255887)) (node (lf 6936768500368374268044) (lf 83572547584016) (lf 9076843027138708570180) (lf 6936768500368374268044)) (node (lf 130306960629957) (lf 10604216350) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654017663150) (lf 698139315229851656) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 29139004497941) (lf 774708756574732316) (lf 891795199523733524) (lf 29139004497941)) (node (lf 64324987297813) (lf 7084369458605781860368) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 12080185396) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089211) (lf 108862054236180) (lf 2089211) (lf 2089211))) (node (node (lf 18143619751945) (lf 13087801408) (lf 936857584211197974) (lf 18143619751945)) (node (lf 1548467) (lf 7527046284777389129752) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 918828890305691692) (lf 8389369933) (lf 8389369933)) (node (lf 3473693) (lf 936839992360697894) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 1130534360165761072) (lf 1106053)) (node (lf 1302683) (lf 878307491996762156) (lf 828759092217905184) (lf 1302683)) (node (lf 4094074909) (lf 7084369463003828371480) (lf 4094074909) (lf 4094074909)) (node (lf 17114603743) (lf 819750798014988334) (lf 17114603743) (lf 17114603743))) (node (node (lf 84122371432581) (lf 3473751) (lf 5534689829625983565832) (lf 84122371432581)) (node (lf 1026919682631049378) (lf 112163272884296) (lf 891813893100732464) (lf 1026919682631049378)) (node (lf 127008023044231) (lf 783712105391308828) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 954868679756546112) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361898509) (lf 963877532305375248) (lf 738667307118886924) (lf 44531361898509)) (node (lf 131403384938639) (lf 7526974222785304559632) (lf 9076861061328427384936) (lf 131403384938639)) (node (lf 663629) (lf 7527091324072197799966) (lf 663629) (lf 663629)) (node (lf 7047094321) (lf 1130533257969762312) (lf 7047094321) (lf 7047094321))) (node (node (lf 6641530511650192507012) (lf 89620667662364) (lf 7231916391796985692180) (lf 6641530511650192507012)) (node (lf 135802102669491) (lf 9371864802941729341456) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 14227767368) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024065) (lf 1130531059885998102) (lf 1024065) (lf 1024065)))) (node (node (node (lf 872488965) (lf 3424565) (lf 1044942876092203076) (lf 872488965)) (node (lf 1302559) (lf 963877534318641198) (lf 1071964470836232224) (lf 1302559)) (node (lf 4228309023) (lf 1143997876692123672) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 9371864819434403758126) (lf 843843) (lf 843843))) (node (node (lf 42333143965709) (lf 3178857) (lf 828737101985218568) (lf 42333143965709)) (node (lf 8486322024707295297670) (lf 1144026463994478659) (lf 9003056039848619868208) (lf 8486322024707295297670)) (node (lf 13758980235) (lf 8265006121918684200988) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1144019866925105216) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 13087473688) (lf 8781713105571002810380) (lf 79724190736521)) (node (lf 3288702993) (lf 98965710602256) (lf 3288702993) (lf 3288702993)) (node (lf 123709085556881) (lf 7896125284738862252062) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826975260759) (lf 138001997987852) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 84023517546408279848181778) (lf 864780749256523806) (lf 8707800032884510294036) (lf 84023517546408279848181778)) (node (lf 35737953558581) (lf 8264843990133075312664) (lf 35737953558581) (lf 35737953558581)) (node (lf 778323) (lf 783720897994670124) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 13287817243) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 130855172530286) (lf 13221601413)) (node (lf 35736342749213) (lf 1144013272338382900) (lf 1108015258624950304) (lf 35736342749213)) (node (lf 35737953509409) (lf 6715326497336932417564) (lf 35737953509409) (lf 35737953509409)) (node (lf 1597603) (lf 9371810779537410097204) (lf 1597603) (lf 1597603))) (node (node (lf 112710479093893) (lf 3391869) (lf 7674674271766769500168) (lf 112710479093893)) (node (lf 90673421184014633310388236) (lf 1144031966183538774) (lf 8781695115361749106744) (lf 90673421184014633310388236)) (node (lf 114912724082885) (lf 9371909845535072895004) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 1008918475039309900) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 1008889885857701912) (lf 8707745986390446866446) (lf 1204243)) (node (lf 12148170899) (lf 7084333429808762830864) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 11543740460) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896681) (lf 1044920335231418382) (lf 16577896681) (lf 16577896681))) (node (node (lf 7895918115861830975622) (lf 1144001175226966046) (lf 891809493309325334) (lf 7895918115861830975622)) (node (lf 864792845495992472) (lf 95667712540696) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 7896071249239915102252) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 882795697320525860) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134610055) (lf 3539277) (lf 1130537662458789992) (lf 10134610055)) (node (lf 53330676293657) (lf 918841539252813888) (lf 8707800041680603316260) (lf 53330676293657)) (node (lf 1614019) (lf 117658213859356) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 864791188845625398) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365067) (lf 711647910458277904) (lf 8707800026287440527368) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 6715299469142098378768) (lf 1062963874557165648) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 774706002158518302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976913) (lf 85221278220296) (lf 7449976913) (lf 7449976913))) (node (node (lf 83417800140907063963435012) (lf 810733699330375708) (lf 8781325800401094754324) (lf 83417800140907063963435012)) (node (lf 101716973740181) (lf 819734305340571664) (lf 101716973740181) (lf 101716973740181)) (node (lf 1540295950055694418) (lf 12080611380) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 114852565098911132447113276) (lf 1044920335634071572) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10330428900450345598996) (lf 13691805772) (lf 1107994370051588118) (lf 10330428900450345598996)) (node (lf 1564851) (lf 774702707113295896) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 963864886579478572) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 1062940781927301158) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 1130511270958104632) (lf 1597573)) (node (lf 18143888187405) (lf 1008900885470511148) (lf 1062946276330831904) (lf 18143888187405)) (node (lf 8389107741) (lf 9371765728147973521432) (lf 8389107741) (lf 8389107741)) (node (lf 17114587295) (lf 7822284274044454305838) (lf 17114587295) (lf 17114587295))) (node (node (lf 83572548509830) (lf 3391835) (lf 7674512142180183867400) (lf 83572548509830)) (node (lf 1368103) (lf 10939760712) (lf 8707746005082144538672) (lf 1368103)) (node (lf 1035945575395639430) (lf 7896017197248293535772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1144019866924679232) (lf 16040911047) (lf 16040911047))) (node (node (lf 26940249612303) (lf 79173159247888) (lf 936825693675978764) (lf 26940249612303)) (node (lf 8781505959783715651726) (lf 9371648630159615164432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436416017) (lf 864777994706092062) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 1130537656016338952) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230220957683957892) (lf 1144021518205829148) (lf 891813891221684244) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 1143993478646038544) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843415) (lf 17046683720) (lf 1843415) (lf 1843415)) (node (lf 3187075) (lf 1130534358420930582) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 1071964473856475204) (lf 1409392645)) (node (lf 86441664234464075638292494) (lf 819754099167117364) (lf 129755660517408) (lf 86441664234464075638292494)) (node (lf 8523341855) (lf 7896161310237346398232) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 963865986091106350) (lf 1990885) (lf 1990885))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 1044909887320227848) (lf 81000834017446539126980612)) (node (lf 11611234443) (lf 1008922871206674499) (lf 9076861030542101807152) (lf 11611234443)) (node (lf 44535388921869) (lf 963856087936204828) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 963886874261880904) (lf 8389501005) (lf 8389501005))) (node (node (lf 114908697059465) (lf 819744752580083736) (lf 891795199121080334) (lf 114908697059465)) (node (lf 97318524526737) (lf 112159850332176) (lf 97318524526737) (lf 97318524526737)) (node (lf 123159329734800) (lf 963857189998084126) (lf 123159329734800) (lf 123159329734800)) (node (lf 17114783987) (lf 1062934733606715404) (lf 17114783987) (lf 17114783987))) (node (node (lf 118207768879251) (lf 107212987498526) (lf 9003074038853966594068) (lf 118207768879251)) (node (lf 1405154423445291032) (lf 6346391613663047041048) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1007691) (lf 783720901484331052) (lf 1007691) (lf 1007691)) (node (lf 3326217) (lf 114359611818016) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 138005219688566) (lf 7231862348606289805445)) (node (lf 53328528793625) (lf 100066497462326) (lf 7231916400593078714404) (lf 53328528793625)) (node (lf 96716463925156082222497824) (lf 7895918118056491204636) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852597349) (lf 7822338320538517733428) (lf 7852597349) (lf 7852597349))) (node (node (lf 7526974222789667537028) (lf 3506557) (lf 891820487486242824) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 1144037461594194016) (lf 1062958376864809028) (lf 97318390292621)) (node (lf 112713566560397) (lf 95668115193886) (lf 112713566560397) (lf 112713566560397)) (node (lf 909359) (lf 1144030862041382996) (lf 909359) (lf 909359))) (node (node (lf 14161191059) (lf 1144003925751349272) (lf 8560226076996030562318) (lf 14161191059)) (node (lf 16308920467) (lf 783705508321542160) (lf 16308920467) (lf 16308920467)) (node (lf 12544308438262509879316) (lf 11677532206) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577798329) (lf 1130534357884059662) (lf 16577798329) (lf 16577798329))) (node (node (lf 7896026205551422750854) (lf 11677319203) (lf 7674674279463350894614) (lf 7896026205551422750854)) (node (lf 499739) (lf 10201137176) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 918828887084433452) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 1062939682415673380) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355901063) (lf 3457359) (lf 1130537662727225452) (lf 13355901063)) (node (lf 87046201075363972785569808) (lf 963875884313002048) (lf 8707908128071660404772) (lf 87046201075363972785569808)) (node (lf 1613893) (lf 6715389547731715719196) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 8265006136212335362102) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911371) (lf 783705504496336912) (lf 8707908112678497615880) (lf 96217938911371)) (node (lf 61026184060967) (lf 7822104113566684741648) (lf 1062977068696698984) (lf 61026184060967)) (node (lf 8707854109071898083468) (lf 783713201413275678) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449944113) (lf 1130494775062216712) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108257235091) (lf 864776894858919964) (lf 792714901499150356) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 8265006115321614434320) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1540295950055694358) (lf 116560447045686) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 1148555360443678942) (lf 85222217744406) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10268893333) (lf 14362894422) (lf 9076734915458884042774) (lf 10268893333)) (node (lf 1466539) (lf 783709902878392344) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 1144008871808827436) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 828759098861748272) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 936845489918836784) (lf 155653)) (node (lf 12416393365) (lf 1015875) (lf 936838887815544864) (lf 12416393365)) (node (lf 2056347) (lf 6715425574329711493144) (lf 2056347) (lf 2056347)) (node (lf 778327) (lf 8264952088618760306734) (lf 778327) (lf 778327))) (node (node (lf 9739988966106397196292) (lf 3424597) (lf 1130538762373087342) (lf 9739988966106397196292)) (node (lf 1400995) (lf 1008913531800387648) (lf 7231952430489609371686) (lf 1400995)) (node (lf 125908377247941) (lf 8264916049926136627228) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 918834387863830582) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206245908618) (lf 864770297789153296) (lf 9076861008551869251592) (lf 783713206245908618)) (node (lf 91277957943850287122169894) (lf 5829873768000938803216) (lf 8707908152260916215888) (lf 91277957943850287122169894)) (node (lf 1504262754050588686) (lf 6715425577628246376478) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7315726417) (lf 108862054137864) (lf 7315726417) (lf 7315726417))) (node (node (lf 99516339658901) (lf 918841536836894748) (lf 1044916484389994516) (lf 99516339658901)) (node (lf 1499191) (lf 963849490866438160) (lf 1499191) (lf 1499191)) (node (lf 14967038151) (lf 112163071557696) (lf 14967038151) (lf 14967038151)) (node (lf 1040509) (lf 882790749182656534) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1204363) (lf 3408175) (lf 1062950677531951160) (lf 1204363)) (node (lf 103914386137229) (lf 878301994572759086) (lf 1062950674377408544) (lf 103914386137229)) (node (lf 12685058205) (lf 8265006119719660945432) (lf 12685058205) (lf 12685058205)) (node (lf 6510223393) (lf 963865983540854830) (lf 6510223393) (lf 6510223393))) (node (node (lf 13624254603) (lf 3375457) (lf 7231799291609604079624) (lf 13624254603)) (node (lf 88859811120685952352403462) (lf 954875276826345539) (lf 1071965574777389104) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 7896026204447548293148) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 7896161332227578953792) (lf 1908841) (lf 1908841))) (node (node (lf 26940249612301) (lf 734172511369134104) (lf 6493992581253686394892) (lf 26940249612301)) (node (lf 26941189365777) (lf 711647910793822224) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535388905489) (lf 9371810767442782191646) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329169461) (lf 85221546655756) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650343447) (lf 774706001822973982) (lf 9076680871163843870740) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 6641530511643681980440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1745049) (lf 139652204838996) (lf 1745049) (lf 1745049)) (node (lf 3318163) (lf 91269867290656) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3178809) (lf 1130538759554515012) (lf 4630814725)) (node (lf 855771350710796430) (lf 98960878886964) (lf 1062963868517138464) (lf 855771350710796430)) (node (lf 12819292335) (lf 9371909843336049639448) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 7084369478396991160372) (lf 1892547) (lf 1892547))) (node (node (lf 86321394720901) (lf 3211639) (lf 7674584199774221926408) (lf 86321394720901)) (node (lf 1417261) (lf 1144030862041055299) (lf 936857586492899384) (lf 1417261)) (node (lf 59928551661581) (lf 7896125283639350624284) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 123153624596552) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114910844559497) (lf 83567716098072) (lf 936826793187606542) (lf 114910844559497)) (node (lf 97318457409680) (lf 139647641436176) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430150867) (lf 100067101294636) (lf 14430150867) (lf 14430150867)) (node (lf 17114783927) (lf 738675560569667598) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782161559) (lf 963857187447791646) (lf 936831191234117654) (lf 118209782161559)) (node (lf 106115288719513) (lf 711652308840333336) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 8264952087519248678956) (lf 1810587) (lf 1810587)) (node (lf 3162383) (lf 138004547862560) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543626759) (lf 3375433) (lf 1130534362313244752) (lf 1543626759)) (node (lf 35736342732825) (lf 1008906378532118582) (lf 9002803831672416895012) (lf 35736342732825)) (node (lf 106115624304824) (lf 95667980976156) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693605) (lf 9371900851529957670964) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3506559) (lf 936857583271673864) (lf 1171471)) (node (lf 130304007577741) (lf 139651063988348) (lf 8781587035567761784900) (lf 130304007577741)) (node (lf 130306960662733) (lf 116558836432926) (lf 130306960662733) (lf 130306960662733)) (node (lf 139654017663206) (lf 698134917183275016) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1220629) (lf 878288799225069596) (lf 9076861011850404134926) (lf 1220629)) (node (lf 31339638464533) (lf 7822230214356251344912) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832803989) (lf 139649654702126) (lf 14832803989) (lf 14832803989)) (node (lf 135256306679992) (lf 792718756500865044) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 18143619768329) (lf 12215148598) (lf 8560172038198548529174) (lf 18143619768329)) (node (lf 417819) (lf 139648178307096) (lf 417819) (lf 417819)) (node (lf 6241820749) (lf 7822338316140471222316) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 1130511269750145062) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548875) (lf 3162407) (lf 1062946279485440048) (lf 548875)) (node (lf 237595) (lf 819749701120606252) (lf 1107975676205760544) (lf 237595)) (node (lf 4362575901) (lf 7896017195049270280216) (lf 4362575901) (lf 4362575901)) (node (lf 778271) (lf 819750794525327406) (lf 778271) (lf 778271))) (node (node (lf 9740205143287027277830) (lf 3359063) (lf 639585916024897544) (lf 9740205143287027277830)) (node (lf 99517413499013) (lf 1144019869408149568) (lf 8707800042780114944038) (lf 99517413499013)) (node (lf 1026932878448541828) (lf 7084333436405832597532) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927719) (lf 963870384137617462) (lf 7449927719) (lf 7449927719))) (node (node (lf 9346855575561) (lf 918841536031588368) (lf 7674512144379207122956) (lf 9346855575561)) (node (lf 131403519221927) (lf 6715317483540607893520) (lf 9003074071839315427408) (lf 131403519221927)) (node (lf 1712209) (lf 810734802667208734) (lf 1712209) (lf 1712209)) (node (lf 7315529777) (lf 1044920334828765192) (lf 7315529777) (lf 7315529777))) (node (node (lf 117108525670533) (lf 963877533110681628) (lf 1107966880112705556) (lf 117108525670533)) (node (lf 65424633159703) (lf 7822338300747308433424) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 12885917760) (lf 135804116164807) (lf 135804116164807)) (node (lf 1040449) (lf 936833944711200790) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1597587) (lf 3522863) (lf 936856480001851419) (lf 1597587)) (node (lf 990895282651873428) (lf 95668450951214) (lf 936856480001851424) (lf 990895282651873428)) (node (lf 4362592303) (lf 963853888912949272) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 7822338317239982850094) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 8707538817509052563464) (lf 7453250302387237781643)) (node (lf 1035927981531652258) (lf 112161125793868) (lf 8781587024572645507120) (lf 1035927981531652258)) (node (lf 1663051) (lf 7527136358968959959068) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 9371909865326282195008) (lf 16040960235) (lf 16040960235))) (node (node (lf 82209907429036952849072140) (lf 711652308504789016) (lf 1062958373106712588) (lf 82209907429036952849072140)) (node (lf 3288719377) (lf 9371657637358869921808) (lf 3288719377) (lf 3288719377)) (node (lf 53331750363153) (lf 1008893184392626206) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443416757) (lf 792718755963994124) (lf 16443416757) (lf 16443416757))) (node (node (lf 47832447049751) (lf 878300893987373086) (lf 1071965572898340884) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 7526974227183351070744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 15033401440) (lf 761939) (lf 761939)) (node (lf 3514795) (lf 107762541953056) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 138004280164456) (lf 13221568645)) (node (lf 8191210140077751713934) (lf 1008905279020490804) (lf 1071984262045827104) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 86871887822876) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 7822284277342989189172) (lf 1925283) (lf 1925283))) (node (node (lf 112710479126669) (lf 3449251) (lf 8781442887394336833544) (lf 112710479126669)) (node (lf 59926672416781) (lf 117656066375747) (lf 8560226100085774745656) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 954848891231698972) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307833036972) (lf 954875279510765644) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 936845489248256140) (lf 954852741401444376) (lf 7674584203072756809742) (lf 936845489248256140)) (node (lf 1466419) (lf 7527046280379342618640) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 116559775957036) (lf 16309182611) (lf 16309182611)) (node (lf 140204310323415) (lf 108862054187022) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118208171532423) (lf 89620801880094) (lf 1107967979624333334) (lf 118208171532423)) (node (lf 12953526453) (lf 711652312329994264) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 819749698503360556) (lf 1826971) (lf 1826971)) (node (lf 3408145) (lf 747687708499165220) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134560903) (lf 3440973) (lf 1130533264412213352) (lf 10134560903)) (node (lf 53330676293661) (lf 1144014369366499382) (lf 936857585150722084) (lf 53330676293661)) (node (lf 565315) (lf 10469572636) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1008905280899776564) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750411) (lf 734172510832263184) (lf 1098987169857306632) (lf 25840603750411)) (node (lf 8707709976289488486564) (lf 6346364587667236257808) (lf 8781713136357328388164) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 139648580960286) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654017630382) (lf 1130484879457419272) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46731190542357) (lf 783715955829489692) (lf 7674521155976508391444) (lf 46731190542357)) (node (lf 93089501971846011145191444) (lf 819734301850910736) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 116560312827956) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056435) (lf 138001998053396) (lf 2056435) (lf 2056435))) (node (node (lf 31338296188949) (lf 1335368) (lf 1044943975268286486) (lf 31338296188949)) (node (lf 1548459) (lf 7822194189957278826520) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 9371864818334892130348) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 1130517866820010022) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 1098975076504469552) (lf 1138821)) (node (lf 1269907) (lf 107213927022636) (lf 108863462703136) (lf 1269907)) (node (lf 8389107765) (lf 7822239225953552613400) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 9371765740242601426990) (lf 15101321375) (lf 15101321375))) (node (node (lf 684626317392527492) (lf 3490135) (lf 666607513789169672) (lf 684626317392527492)) (node (lf 1026915284114751620) (lf 116561319460936) (lf 7674674293757002055728) (lf 1026915284114751620)) (node (lf 126458200121538) (lf 9371729701549977747484) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638257863) (lf 963875879145504832) (lf 15638257863) (lf 15638257863))) (node (node (lf 18143082831881) (lf 1008895936393117712) (lf 792710503452639244) (lf 18143082831881)) (node (lf 7010555477762724118670) (lf 7822122127965194256400) (lf 9076870070726705397868) (lf 7010555477762724118670)) (node (lf 5436448785) (lf 8264961087021922041886) (lf 5436448785) (lf 5436448785)) (node (lf 663601) (lf 1071941932593037320) (lf 663601) (lf 663601))) (node (node (lf 7822122132367603810436) (lf 85770229014556) (lf 7674638249566820237332) (lf 7822122132367603810436)) (node (lf 105015777091735) (lf 8265096187314162008080) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 14362001480) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389402689) (lf 1062934734277804054) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1409359877) (lf 3506485) (lf 1130531062973005892) (lf 1409359877)) (node (lf 18144022421519) (lf 1008901980485607470) (lf 1107993268392067104) (lf 18144022421519)) (node (lf 8523341879) (lf 7822338305145354944536) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 7896161322331974303790) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217707533) (lf 3211625) (lf 882780298318970888) (lf 42334217707533)) (node (lf 1400875) (lf 1144026468625399884) (lf 9076843016143592292400) (lf 1400875)) (node (lf 1053954476615417994) (lf 864776898684125212) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15772246187) (lf 1008918473160097864) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015053) (lf 774708756306296856) (lf 9076861010750892507148) (lf 97316511015053)) (node (lf 4362477585) (lf 100065222246416) (lf 4362477585) (lf 4362477585)) (node (lf 15034097868) (lf 918821193724297246) (lf 15034097868) (lf 15034097868)) (node (lf 69826975031351) (lf 936833944040112140) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84023517546404981246148614) (lf 864777994370547742) (lf 8781587009179482718228) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 702645113075236888) (lf 31339772813337) (lf 31339772813337)) (node (lf 778315) (lf 7527055302971760164908) (lf 778315) (lf 778315)) (node (lf 3227913) (lf 13288824864) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 138004682817646) (lf 11074183301)) (node (lf 53328528793629) (lf 864791194952532022) (lf 1108016358136594464) (lf 53328528793629)) (node (lf 4362543153) (lf 7084261378811794538524) (lf 4362543153) (lf 4362543153)) (node (lf 8929278100447367282850) (lf 954862082686779444) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835717) (lf 3416479) (lf 8560117987306438590472) (lf 112711552835717)) (node (lf 90673421238059478307651596) (lf 123156242071648) (lf 8781713129760258621496) (lf 90673421238059478307651596)) (node (lf 130306155323595) (lf 9371954881531346681884) (lf 130306155323595) (lf 130306155323595)) (node (lf 909419) (lf 1144026463994871884) (lf 909419) (lf 909419))) (node (node (lf 1543675923) (lf 89620399226904) (lf 936857583674327054) (lf 1543675923)) (node (lf 16308936883) (lf 783705504831881232) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 98967723868206) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023669) (lf 1130531059349127182) (lf 2023669) (lf 2023669))) (node (node (lf 7896026205551489900690) (lf 1144021518340046878) (lf 8560081966206000955414) (lf 7896026205551489900690)) (node (lf 516157) (lf 98966247473176) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 8265006130714777223212) (lf 2056395) (lf 2056395)) (node (lf 3293461) (lf 108862658273316) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 1130538761970434152) (lf 11208351879)) (node (lf 53330676293649) (lf 954868685058244672) (lf 8781587017975575740452) (lf 53330676293649)) (node (lf 1630403) (lf 123155772080156) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 7527136373262611120182) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365063) (lf 878288798419763216) (lf 8781587002582412951560) (lf 87420906365063)) (node (lf 8707709976289488437388) (lf 7084234350616960499728) (lf 1071971073811923024) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 7527046288075924013086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976881) (lf 137997836353544) (lf 7449976881) (lf 7449976881))) (node (node (lf 83418980840614172431630340) (lf 819740898585133084) (lf 9002686729286012026900) (lf 83418980840614172431630340)) (node (lf 103916265447573) (lf 864770298124697616) (lf 103916265447573) (lf 103916265447573)) (node (lf 1540282755446358038) (lf 105565330604086) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 2089087) (lf 1130531059751780372) (lf 2089087) (lf 2089087))) (node (node (lf 10330428900450345582600) (lf 14228414548) (lf 8560226081394077073430) (lf 10330428900450345582600)) (node (lf 1564843) (lf 9371720692151699734552) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 9371909854331165917228) (lf 15101304989) (lf 15101304989)) (node (lf 3440927) (lf 1130533259983028262) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 108864000450616) (lf 1138823)) (node (lf 85837127537679366701088780) (lf 1008900880973979692) (lf 1071953475719790624) (lf 85837127537679366701088780)) (node (lf 12953559221) (lf 864774696171208728) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 7896071250339426730030) (lf 1843297) (lf 1843297))) (node (node (lf 83572548509828) (lf 3440987) (lf 8707529810309797806088) (lf 83572548509828)) (node (lf 56628540203047) (lf 8322089027) (lf 8781532981377116962864) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 810733703155580956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 7896125303430559924288) (lf 16040911015) (lf 16040911015))) (node (node (lf 44532435656719) (lf 107212048400400) (lf 1044912086343483404) (lf 44532435656719)) (node (lf 8781505959783715618958) (lf 86871082516496) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 794705) (lf 7527136360068471586846) (lf 794705) (lf 794705)) (node (lf 16577880243) (lf 1130538755527983112) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230220957885309060) (lf 10940039198) (lf 7674674278363839266836) (lf 7822230220957885309060)) (node (lf 135801968418967) (lf 5829873772398985314328) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101255833) (lf 117661435084876) (lf 15101255833) (lf 15101255833)) (node (lf 3195139) (lf 1107970730551590934) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 1130534361507938372) (lf 2483134469)) (node (lf 86441664369572614550798358) (lf 878301994975412276) (lf 130855172161568) (lf 86441664369572614550798358)) (node (lf 12953575607) (lf 954846692208443416) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 9371909855430677545006) (lf 1876163) (lf 1876163))) (node (node (lf 86321394720907) (lf 3482023) (lf 1062924286098145288) (lf 86321394720907)) (node (lf 15772000427) (lf 116559172304980) (lf 891820490707468344) (lf 15772000427)) (node (lf 51132727140421) (lf 1008892084880998428) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389500973) (lf 116556554731592) (lf 8389500973) (lf 8389500973))) (node (node (lf 114910844559503) (lf 819738699561877528) (lf 8781325797102559870990) (lf 114910844559503)) (node (lf 106114751783057) (lf 116557896908816) (lf 106114751783057) (lf 106114751783057)) (node (lf 15034097808) (lf 9371909846634584522782) (lf 15034097808) (lf 15034097808)) (node (lf 16577880279) (lf 1071941932861472780) (lf 16577880279) (lf 16577880279))) (node (node (lf 87421443301511) (lf 918821190502998046) (lf 9076861015148939018260) (lf 87421443301511)) (node (lf 1405158271937331224) (lf 6420178589958019465240) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 104576584825608356753915930) (lf 9371729710346070769708) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178765) (lf 127553751547936) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3195205) (lf 1044949473161969744) (lf 1105927)) (node (lf 35736342749201) (lf 100060390514742) (lf 891809494248849444) (lf 35736342749201)) (node (lf 106115691389105) (lf 8264852999531353325596) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258181) (lf 7896125296833490157620) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 8707745983091911983112) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 1144037459110920259) (lf 1071965576119566404) (lf 103915728511141)) (node (lf 130305886871693) (lf 100066161770526) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735147) (lf 1144031961553010774) (lf 8523735147) (lf 8523735147))) (node (node (lf 12013723795) (lf 1143997876692082712) (lf 8707800029585975410702) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 9371729694952907980816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916741) (lf 112161863598126) (lf 14295916741) (lf 14295916741)) (node (lf 2023609) (lf 698140415546802196) (lf 2023609) (lf 2023609))) (node (node (lf 1253401) (lf 11678277678) (lf 8707691947592964833302) (lf 1253401)) (node (lf 516139) (lf 112160387203096) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 963864884029227052) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 1071946881670430756) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 1108015258624950299) (lf 13356032135)) (node (lf 303139) (lf 963875879145463872) (lf 8781695104366632828964) (lf 303139)) (node (lf 46734412161093) (lf 7084324429206577840156) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 864791192335286326) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911367) (lf 878297594512916496) (lf 8781695088973470040072) (lf 96217938911367)) (node (lf 61026184060943) (lf 7895891089861657165840) (lf 1071984267951456360) (lf 61026184060943)) (node (lf 7449747471) (lf 7822203200455068467230) (lf 7449747471) (lf 7449747471)) (node (lf 909393) (lf 792718755695558664) (lf 909393) (lf 909393))) (node (node (lf 99516339626131) (lf 878307490923020316) (lf 828743699054985236) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 864770301614358544) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672278) (lf 117659958689846) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1148555360443678910) (lf 137998775877654) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10268893321) (lf 15033720928) (lf 8707908120375079010326) (lf 10268893321)) (node (lf 1466523) (lf 7895990173451506008088) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 810743595270570030) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 882802294390292528) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 1130517867491098672) (lf 90119)) (node (lf 12416393353) (lf 17046986878) (lf 1044925280483049504) (lf 12416393353)) (node (lf 9224227824150015983770) (lf 7084360455804573614104) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 810743598760230958) (lf 8523604055) (lf 8523604055))) (node (node (lf 79791760533807327459983364) (lf 3473749) (lf 5460866824533992112136) (lf 79791760533807327459983364)) (node (lf 1466531) (lf 105564056027200) (lf 891813892429643814) (lf 1466531)) (node (lf 117111747289221) (lf 774704906136551452) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986815079) (lf 7896161326730020814902) (lf 7986815079) (lf 7986815079))) (node (node (lf 783713206245908614) (lf 878307490117713936) (lf 639588115048153100) (lf 783713206245908614)) (node (lf 91277957943850287122169870) (lf 85771570872336) (lf 8781695128555888640080) (lf 91277957943850287122169870)) (node (lf 12322920488879407054862) (lf 7084360459103108497438) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7315726385) (lf 138001997955080) (lf 7315726385) (lf 7315726385))) (node (node (lf 117108525703317) (lf 954848888547205148) (lf 1062930883167911956) (lf 117108525703317)) (node (lf 31339772698647) (lf 1008885487811231760) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650887) (lf 116561118134336) (lf 16577650887) (lf 16577650887)) (node (lf 8523849825) (lf 1130511268676403222) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1335435) (lf 3440943) (lf 108864805044251) (lf 1335435)) (node (lf 121506572181645) (lf 864786796906020910) (lf 1071957873766367264) (lf 121506572181645)) (node (lf 12684992669) (lf 864774699660869656) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738600452128) (lf 1008901980485648430) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 11476787339) (lf 3408225) (lf 891795198718427144) (lf 11476787339)) (node (lf 100617059360903) (lf 954875284275494988) (lf 1107994371796418608) (lf 100617059360903)) (node (lf 1477224663142137864) (lf 819740902410338332) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1621353597059760200) (lf 954868682440998976) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 26940249612297) (lf 702645109250031640) (lf 7674584201973245181964) (lf 26940249612297)) (node (lf 3288719405) (lf 7526983229984559317008) (lf 3288719405) (lf 3288719405)) (node (lf 6510223437) (lf 918821190503039006) (lf 6510223437) (lf 6510223437)) (node (lf 13724904574675183108148) (lf 76974068596748) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47830836387863) (lf 878297595452440606) (lf 936857584076980244) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 6715317487938654404632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843353) (lf 123159664394326) (lf 1843353) (lf 1843353)) (node (lf 3350935) (lf 96767425511456) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3211577) (lf 114362498113616) (lf 9463472261)) (node (lf 999886538786652302) (lf 918833285130903604) (lf 1071971067906097184) (lf 999886538786652302)) (node (lf 12819292319) (lf 1008889887736987672) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 8264961099116549947444) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743109) (lf 3252619) (lf 8781397851398063046664) (lf 95117487743109)) (node (lf 26941055131685) (lf 1144030866671910996) (lf 1044943977549987896) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 918820094212669468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307833233612) (lf 1144037459110920264) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 792713258540826760) (lf 107212584845336) (lf 1044913185855111182) (lf 792713258540826760)) (node (lf 864788446912544912) (lf 6641602564839673528336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 105564659515436) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 747682759824424974) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985488019) (lf 963877533244899358) (lf 1044917583901622294) (lf 100615985488019)) (node (lf 12953526455) (lf 7526983234382605828120) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 810742499248603180) (lf 1827027) (lf 1827027)) (node (lf 3211535) (lf 134148203479067) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617368583) (lf 3457353) (lf 1098992666072973339) (lf 2617368583)) (node (lf 53328528777241) (lf 100066497888310) (lf 9076590807967389319204) (lf 53328528777241)) (node (lf 106115624304816) (lf 98966515908636) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852564549) (lf 8265105214304626065460) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603766799) (lf 734170311808974864) (lf 1044943974328762376) (lf 25840603766799)) (node (lf 130303739076749) (lf 5756068777307456864272) (lf 9076734940747651481668) (lf 130303739076749)) (node (lf 121510062301325) (lf 117658348077086) (lf 121510062301325) (lf 121510062301325)) (node (lf 1144045712696983726) (lf 698136016694919176) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 29139004465171) (lf 10940022812) (lf 675621310113693716) (lf 29139004465171)) (node (lf 64325255864357) (lf 8264952072126085890064) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443416773) (lf 100067638165556) (lf 16443416773) (lf 16443416773)) (node (lf 1024123) (lf 828747553519894548) (lf 1024123) (lf 1024123))) (node (node (lf 31338296188951) (lf 13087719478) (lf 8707745990788493377558) (lf 31338296188951)) (node (lf 94905178124558540946620442) (lf 7084324427007554584600) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 7896125292435443646508) (lf 8389369941) (lf 8389369941)) (node (lf 3391773) (lf 108862792491046) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548883) (lf 3211559) (lf 1130533260654116912) (lf 548883)) (node (lf 253979) (lf 864785697394393132) (lf 108862791532576) (lf 253979)) (node (lf 8389140541) (lf 810731504132325400) (lf 8389140541) (lf 8389140541)) (node (lf 8523603999) (lf 7822239238048180518958) (lf 8523603999) (lf 8523603999))) (node (node (lf 9740205143287027277828) (lf 3408215) (lf 8559928836122088685576) (lf 9740205143287027277828)) (node (lf 125906229502117) (lf 1144019866924638272) (lf 8707908129171172032550) (lf 125906229502117)) (node (lf 1026937276495052932) (lf 7822203199355556839452) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798631) (lf 9371909859828724056118) (lf 7986798631) (lf 7986798631))) (node (node (lf 18143082831885) (lf 954842291477438480) (lf 8707529812508821061644) (lf 18143082831885)) (node (lf 131403519221903) (lf 7084252365015470014480) (lf 9076861048134287851600) (lf 131403519221903)) (node (lf 5436448841) (lf 7084369466302363254814) (lf 5436448841) (lf 5436448841)) (node (lf 860241) (lf 1130531058946473992) (lf 860241) (lf 860241))) (node (node (lf 117110136348821) (lf 1008892084880957468) (lf 6493992585651732906004) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 8265060158517142978576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 139650862661696) (lf 135804116164759) (lf 135804116164759)) (node (lf 8523620417) (lf 1130517865746268182) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 936856485035114564) (lf 7158066364012550996100)) (node (lf 990895282651873420) (lf 95662344003630) (lf 1044942872669356064) (lf 990895282651873420)) (node (lf 4362592287) (lf 1008889885857742872) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 7896125293534955274286) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3195235) (lf 8781325793804024987656) (lf 1155085)) (node (lf 1035923583015338118) (lf 112158508154947) (lf 8707908134668730171440) (lf 1035923583015338118)) (node (lf 630859) (lf 7822284264148849655836) (lf 630859) (lf 630859)) (node (lf 15906726091) (lf 1008911877969543232) (lf 15906726091) (lf 15906726091))) (node (node (lf 82209907429036952849072136) (lf 878288798956634136) (lf 8707800028486463782924) (lf 82209907429036952849072136)) (node (lf 35737416605713) (lf 94567664025616) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436416017) (lf 86869740683294) (lf 5436416017) (lf 5436416017)) (node (lf 1103514964915290292) (lf 882790748511567884) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84022336846697872777953286) (lf 819741998096760862) (lf 1098987170662613012) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 7822122132363240767512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 139653010145376) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 107760394469408) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 129755660902508) (lf 10000375941)) (node (lf 18144022470681) (lf 98966986260532) (lf 1108013059601661984) (lf 18144022470681)) (node (lf 17114325151) (lf 6346391615862070296604) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 7896071253637961613364) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 3187075) (lf 7231952413996934955016) (lf 112711552868493)) (node (lf 59926403915789) (lf 117660831416406) (lf 8707800052675719594040) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 9371900838335818137628) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1067481769849749676) (lf 963882478765523020) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 936845489248256136) (lf 954846689523949592) (lf 891809492772454414) (lf 936845489248256136)) (node (lf 3691421747) (lf 8264916043329066860560) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 117659287601196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310192311) (lf 138001998004238) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782210711) (lf 86869740642334) (lf 6493992586751244533782) (lf 118209782210711)) (node (lf 12416622745) (lf 9371657641756916432920) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 864785691287486508) (lf 1728715) (lf 1728715)) (node (lf 3457297) (lf 792723704772952100) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 1071984265065775208) (lf 11208302727)) (node (lf 35736342700049) (lf 107215269199936) (lf 1062958374717325348) (lf 35736342700049)) (node (lf 614467) (lf 112160655638556) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 9371954894725486215220) (lf 16443580645) (lf 16443580645))) (node (node (lf 3154370575) (lf 702640711203520528) (lf 1107994369112064008) (lf 3154370575)) (node (lf 8707655931444491223180) (lf 6420151563962208682000) (lf 9076861041537218084932) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 6420241643651337650206) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976937) (lf 698140414741495816) (lf 7449976937) (lf 7449976937))) (node (node (lf 46732801155093) (lf 878297595318222876) (lf 8559964871516177481748) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 7527091316375616405520) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 117659824472116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056427) (lf 936833944576983060) (lf 2056427) (lf 2056427))) (node (node (lf 31337759285257) (lf 589891) (lf 1062958373777801238) (lf 31337759285257)) (node (lf 1548443) (lf 7895981166252251250712) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 7896161321232462676012) (lf 8389369885) (lf 8389369885)) (node (lf 3522845) (lf 1044926383417786406) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 1107982275759226928) (lf 1204357)) (node (lf 1269899) (lf 918828892922937388) (lf 936845484885409824) (lf 1269899)) (node (lf 4094009373) (lf 8264961083723387158552) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 864786790799114286) (lf 17114587351) (lf 17114587351))) (node (node (lf 79174032212100) (lf 3539287) (lf 6789068426640514777096) (lf 79174032212100)) (node (lf 1026919682161262724) (lf 117653516124227) (lf 8560118009296671146032) (lf 1026919682161262724)) (node (lf 117661100425350) (lf 7084360458003596869660) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638257831) (lf 1008911876090298432) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854089) (lf 1008885487811190800) (lf 882782497342226444) (lf 26939175854089)) (node (lf 8781505959783715651750) (lf 8264843985735028801552) (lf 9076897092324469669996) (lf 8781505959783715651750)) (node (lf 6510223433) (lf 819742001921966110) (lf 6510223433) (lf 6510223433)) (node (lf 7986913395) (lf 1130534357481406472) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230220957885309074) (lf 107212853706780) (lf 8707655917696434176020) (lf 7822230220957885309074)) (node (lf 135802505339063) (lf 1008885489690476560) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101255893) (lf 15033172040) (lf 15101255893) (lf 15101255893)) (node (lf 794689) (lf 1130533258909286422) (lf 794689) (lf 794689)))) (node (node (node (lf 2483101701) (lf 3522869) (lf 1062957274601717828) (lf 2483101701)) (node (lf 34636831121423) (lf 95665833664558) (lf 114362497499168) (lf 34636831121423)) (node (lf 4228243487) (lf 918817895189413912) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 954858786836348974) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 3309929) (lf 108860778217480) (lf 42334217805837)) (node (lf 3154485291) (lf 963886874261880899) (lf 8781713125362212110384) (lf 3154485291)) (node (lf 1679437) (lf 9371810766343270563868) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 112158508154952) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697059469) (lf 810737553325326360) (lf 666610812324053006) (lf 114908697059469)) (node (lf 11215908654132681342992) (lf 105562780467216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123159329734800) (lf 9371864810638310735902) (lf 123159329734800) (lf 123159329734800)) (node (lf 13798732086116386390102) (lf 1044920335097200652) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 84023517546408279848181766) (lf 878307491057238046) (lf 8707908119275567382548) (lf 84023517546408279848181766)) (node (lf 35737953558553) (lf 9371648634557661675544) (lf 35737953558553) (lf 35737953558553)) (node (lf 680011) (lf 7822203208151649861676) (lf 680011) (lf 680011)) (node (lf 3260681) (lf 13288562720) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 134153707094043) (lf 13221666949)) (node (lf 18144022437905) (lf 864791188510081078) (lf 1108019656671526944) (lf 18144022437905)) (node (lf 4362543137) (lf 711654507863588892) (lf 4362543137) (lf 4362543137)) (node (lf 1876069) (lf 98964368588852) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 3441021) (lf 8707691939896383438856) (lf 112711552966797)) (node (lf 90673421238059478307602444) (lf 123153624596547) (lf 9076861034940148318264) (lf 90673421238059478307602444)) (node (lf 114912724082829) (lf 1144000075715805212) (lf 114912724082829) (lf 114912724082829)) (node (lf 1040495) (lf 963886876812034132) (lf 1040495) (lf 1040495))) (node (node (lf 10134659219) (lf 83571205759000) (lf 1044943974731415566) (lf 10134659219)) (node (lf 12282388627) (lf 7527055287578597376016) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879364) (lf 100067235512366) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577896633) (lf 1062934733740933134) (lf 16577896633) (lf 16577896633))) (node (node (lf 7896026202252887867526) (lf 11544059948) (lf 8781442895090918227990) (lf 7896026202252887867526)) (node (lf 499763) (lf 100065759117336) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 864785694777147436) (lf 1663131) (lf 1663131)) (node (lf 3326229) (lf 138001998184484) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 1071986464089030764) (lf 13355835527)) (node (lf 87046200935750735069642768) (lf 954868679756505152) (lf 9002947946860493013028) (lf 87046200935750735069642768)) (node (lf 1663171) (lf 10469998620) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 7822284278442500816950) (lf 15906676933) (lf 15906676933))) (node (node (lf 96216999387271) (lf 10939924496) (lf 9002947931467330224136) (lf 96216999387271)) (node (lf 1433647) (lf 684626313029550096) (lf 1098992671576195152) (lf 1433647)) (node (lf 8707854109071898132620) (lf 774706005648179230) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909417) (lf 738675560167014408) (lf 909417) (lf 909417))) (node (node (lf 86321931657363) (lf 878301993364799516) (lf 738671705165398036) (lf 86321931657363)) (node (lf 101716973625493) (lf 7527136352371890192400) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 12214403126) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523800687) (lf 1062934734143586324) (lf 8523800687) (lf 8523800687))) (node (node (lf 84122774184073) (lf 14228676692) (lf 8707800033984021921814) (lf 84122774184073)) (node (lf 1564827) (lf 6715398552731947221016) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 1008900882853265452) (lf 14832804045) (lf 14832804045)) (node (lf 3473695) (lf 1071947981182058534) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 138001998348344) (lf 1204359)) (node (lf 85837127663781805736280084) (lf 94568939749420) (lf 1107982273275625504) (lf 85837127663781805736280084)) (node (lf 12953559213) (lf 7527136356769936703512) (lf 12953559213) (lf 12953559213)) (node (lf 53332689952801) (lf 864786794288775214) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1006739467) (lf 3473755) (lf 8781316786604770230280) (lf 1006739467)) (node (lf 10846928735012479320070) (lf 13087244360) (lf 936857585956028464) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 9371756723147742019612) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 8265060184905422045248) (lf 16577781959) (lf 16577781959))) (node (node (lf 18143082815497) (lf 1144003925214478352) (lf 1062926485121400844) (lf 18143082815497)) (node (lf 8781505959233624260750) (lf 6420178585559972954128) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223377) (lf 7896071241543333707806) (lf 6510223377) (lf 6510223377)) (node (lf 16309182643) (lf 698136016963354636) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 10603749406) (lf 8707691946493453205524) (lf 1237015)) (node (lf 105015642742935) (lf 85772107743256) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761433) (lf 123158993305676) (lf 1761433) (lf 1761433)) (node (lf 3219847) (lf 1130538756467507222) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3473719) (lf 1098986069003108379) (lf 4630618117)) (node (lf 86441664369572614550798350) (lf 864790095440904244) (lf 134153707094048) (lf 86441664369572614550798350)) (node (lf 12953575599) (lf 9371900836136794882072) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 1008901982364893230) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743115) (lf 3178869) (lf 1071931485487104008) (lf 95117487743115)) (node (lf 11745452171) (lf 116556554731587) (lf 7674728341350577111096) (lf 11745452171)) (node (lf 59928820162629) (lf 85770229055516) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 1144030862041055304) (lf 7315497005) (lf 7315497005))) (node (node (lf 97316510998665) (lf 864780748853870616) (lf 792711602964267022) (lf 97316510998665)) (node (lf 106114751766673) (lf 117657408552976) (lf 106114751766673) (lf 106114751766673)) (node (lf 123159329734800) (lf 9371954882630858309662) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577880247) (lf 1098955282677194764) (lf 16577880247) (lf 16577880247))) (node (node (lf 100615985504407) (lf 918841536971112478) (lf 828744798566613014) (lf 100615985504407)) (node (lf 106115288719541) (lf 6641539518842936737816) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 7084360466799689891884) (lf 1827037) (lf 1827037)) (node (lf 3195149) (lf 138004279394336) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1130531063778312272) (lf 1006706695)) (node (lf 53328528793617) (lf 918834384642531382) (lf 7674638258362913259556) (lf 53328528793617)) (node (lf 106115557171377) (lf 711654511353249820) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258149) (lf 918833288352202804) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046286980976582794) (lf 3383707) (lf 8781532959386884407304) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 1144037463741677664) (lf 1098987173883838532) (lf 97318390243469)) (node (lf 121510062301381) (lf 105563719991326) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 1144037459111149664) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 1144021517937393688) (lf 8781587005880947834894) (lf 14161207443)) (node (lf 1482805) (lf 7084360451406527102992) (lf 1482805) (lf 1482805)) (node (lf 14295916693) (lf 117659421818926) (lf 14295916693) (lf 14295916693)) (node (lf 2007273) (lf 85222083526676) (lf 2007273) (lf 2007273))) (node (node (lf 18143619768341) (lf 13087653934) (lf 8781478923887937257494) (lf 18143619768341)) (node (lf 516123) (lf 117657945423896) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 1008900880974020652) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 792724804284579878) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7305658333200028598407) (lf 3539279) (lf 1108015261108060268) (lf 7305658333200028598407)) (node (lf 319523) (lf 963877535526600768) (lf 9076861023945032040484) (lf 319523)) (node (lf 46734143692805) (lf 7527046286976412385308) (lf 46734143692805) (lf 46734143692805)) (node (lf 15369543845) (lf 963870381587365942) (lf 15369543845) (lf 15369543845))) (node (node (lf 6420178585566483398790) (lf 810737552788455440) (lf 9003056017858387312648) (lf 6420178585566483398790)) (node (lf 25841409253391) (lf 8264825971336519286800) (lf 1108013064970485864) (lf 25841409253391)) (node (lf 7449698319) (lf 7895990176750040891422) (lf 7449698319) (lf 7449698319)) (node (lf 909361) (lf 1130500272620437512) (lf 909361) (lf 909361))) (node (node (lf 117108525670547) (lf 85766739353628) (lf 882786895388737556) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 9371810759746200797200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134471) (lf 123157516910646) (lf 14430134471) (lf 14430134471)) (node (lf 1148555360443547838) (lf 747682760361295894) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12416393367) (lf 15033172035) (lf 8781695096670051434518) (lf 12416393367)) (node (lf 2056371) (lf 8264925054926368129048) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 7527082325669036064814) (lf 6510338135) (lf 6510338135)) (node (lf 3244321) (lf 1130511270421233712) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 1044931880975925296) (lf 155655)) (node (lf 828746454143238280) (lf 17047249022) (lf 1062939679260966944) (lf 828746454143238280)) (node (lf 4362575925) (lf 810731500642664472) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 9371756733043346669614) (lf 6376054815) (lf 6376054815))) (node (node (lf 9740205138888510980100) (lf 3490133) (lf 630578716770140168) (lf 9740205138888510980100)) (node (lf 10773348923200854310916) (lf 105561438314560) (lf 8707745999584586399782) (lf 10773348923200854310916)) (node (lf 1026937276964839618) (lf 9371720694350722990108) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7047274535) (lf 954863184882860086) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 79169669586960) (lf 5534689831825006821388) (lf 783713206178758790)) (node (lf 97318524510351) (lf 6346382602065745772560) (lf 9076843033735778336848) (lf 97318524510351)) (node (lf 1504262754990161934) (lf 810734799177547806) (lf 1504262754990161934) (lf 1504262754990161934)) (node (lf 893009) (lf 936833943771676680) (lf 893009) (lf 893009))) (node (node (lf 117108257235077) (lf 954870333855924252) (lf 1071938082556870676) (lf 117108257235077)) (node (lf 65424767508519) (lf 79173159288848) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430036119) (lf 117660629778496) (lf 14430036119) (lf 14430036119)) (node (lf 8523849793) (lf 108862054252566) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1597579) (lf 3457327) (lf 108864805756996) (lf 1597579)) (node (lf 846763051944411276) (lf 864786790463569966) (lf 1107986671322202144) (lf 846763051944411276)) (node (lf 1564735) (lf 9371810764144247308312) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 95665833705518) (lf 15101321425) (lf 15101321425))) (node (node (lf 13624270987) (lf 3473761) (lf 7674521149379438624776) (lf 13624270987)) (node (lf 127005875364007) (lf 963882476215304259) (lf 8560226095687728234544) (lf 127005875364007)) (node (lf 1477237857281671176) (lf 9371765730346996776988) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 15638249700) (lf 9371900858127027437632) (lf 15638249700) (lf 15638249700))) (node (node (lf 44532435656713) (lf 878287699444989976) (lf 8707655913298387664908) (lf 44532435656713)) (node (lf 35737416622097) (lf 8264852992934283558928) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395921) (lf 954849988058873886) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662517) (lf 738675560435449868) (lf 16443662517) (lf 16443662517))) (node (node (lf 47832447000599) (lf 810737553727979550) (lf 1044943975134068756) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 7084252369413516525592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159665344664) (lf 14362312790) (lf 123159665344664) (lf 123159665344664)) (node (lf 3449251) (lf 101165472088096) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 3277113) (lf 138002669551696) (lf 10000343173)) (node (lf 999903581552459926) (lf 963869282075697204) (lf 1107999865461932064) (lf 999903581552459926)) (node (lf 17114325175) (lf 9371954879332323426328) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 819754096549871668) (lf 1990891) (lf 1990891))) (node (node (lf 112709673787525) (lf 3277175) (lf 891809492369801224) (lf 112709673787525)) (node (lf 26941055082509) (lf 1008923970718318659) (lf 1062958376059502648) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 9371864809538799108124) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307833233580) (lf 139646433460296) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936828446616682632) (lf 918817891968114712) (lf 1071934784021987342) (lf 936828446616682632)) (node (lf 105564995960976) (lf 7084324422609508073488) (lf 105564995960976) (lf 105564995960976)) (node (lf 16309215443) (lf 11543314476) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 792718756098211854) (lf 16577650871) (lf 16577650871))) (node (node (lf 118208171532435) (lf 1008893184392585246) (lf 1062931982679539734) (lf 118208171532435)) (node (lf 12416639129) (lf 7822131139562495524888) (lf 12416639129) (lf 12416639129)) (node (lf 1827019) (lf 819749695013699628) (lf 1827019) (lf 1827019)) (node (lf 3244303) (lf 135250333057056) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617434119) (lf 3375437) (lf 1130537660848177232) (lf 2617434119)) (node (lf 35736342732817) (lf 100063880175670) (lf 7674674287159932289060) (lf 35736342732817)) (node (lf 106115624272048) (lf 100066027552796) (lf 106115624272048) (lf 106115624272048)) (node (lf 7852564517) (lf 963869284625989684) (lf 7852564517) (lf 7852564517))) (node (node (lf 2080514063) (lf 684626312694005776) (lf 1062958372838277128) (lf 2080514063)) (node (lf 130304812884109) (lf 5829855753602429288464) (lf 8707908145663846449220) (lf 130304812884109)) (node (lf 130306155323533) (lf 123155906297886) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 1130481580922486792) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801122323) (lf 13087506460) (lf 6789077440436839301140) (lf 46732801122323)) (node (lf 64325255864341) (lf 810727106085814288) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295802005) (lf 105565196386356) (lf 14295802005) (lf 14295802005)) (node (lf 1040507) (lf 882790749048438804) (lf 1040507) (lf 1040507))) (node (node (lf 31337759301641) (lf 12886237248) (lf 8781532967083465801750) (lf 31337759301641)) (node (lf 1564861) (lf 774702703623634968) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 8265060173910305767468) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 138001998200870) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 1071953478740197424) (lf 77978150488493595035746308)) (node (lf 1286299) (lf 864785690951942188) (lf 1107976775717404704) (lf 1286299)) (node (lf 4094074925) (lf 9371756720948718764056) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 7896026214343152943150) (lf 15101321431) (lf 15101321431))) (node (node (lf 84122371432583) (lf 3424599) (lf 8781289765007005958152) (lf 84122371432583)) (node (lf 810742502000967812) (lf 1144021520621748288) (lf 9076861025044543668262) (lf 810742502000967812)) (node (lf 8412670172895966150788) (lf 7895990175650529263644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 918839882200711232) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175854093) (lf 963849490866397200) (lf 8707538819708075819020) (lf 26939175854093)) (node (lf 131403384971407) (lf 702640711539064848) (lf 8781713156148537688168) (lf 131403384971407)) (node (lf 6510223437) (lf 819741998432305182) (lf 6510223437) (lf 6510223437)) (node (lf 860209) (lf 1062934733338279944) (lf 860209) (lf 860209))) (node (node (lf 117110136283269) (lf 1008913529384468508) (lf 7674584206371291693076) (lf 117110136283269)) (node (lf 101717107957911) (lf 918813497142902800) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068487) (lf 13690830920) (lf 135804653068487) (lf 135804653068487)) (node (lf 1024097) (lf 1044920335768289302) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1089541) (lf 3375413) (lf 1044942872669356059) (lf 1089541)) (node (lf 8117414155484147122316) (lf 107214061240366) (lf 1062957271447273504) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 83571205799960) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 918829989817319470) (lf 942181) (lf 942181))) (node (node (lf 24740957921293) (lf 3342691) (lf 9076473698983914684424) (lf 24740957921293)) (node (lf 1035927981061849222) (lf 112163273277516) (lf 8781695110963702595632) (lf 1035927981061849222)) (node (lf 15772262603) (lf 7896071240443822080028) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 9371954901322555981888) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429036952849055752) (lf 10939990040) (lf 8707908114877520871436) (lf 82209907429036952849055752)) (node (lf 4362477613) (lf 95667175669776) (lf 4362477613) (lf 4362477613)) (node (lf 6510223377) (lf 1144001175227007006) (lf 6510223377) (lf 6510223377)) (node (lf 2023543) (lf 108862054170636) (lf 2023543) (lf 2023543))) (node (node (lf 84023517438318590189256710) (lf 878301993499017246) (lf 1107994369917370388) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 7895909108658213191704) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 17046683772) (lf 761883) (lf 761883)) (node (lf 3178761) (lf 138001863180320) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3506491) (lf 138004548599916) (lf 11074117765)) (node (lf 18144022470673) (lf 98964368547892) (lf 1071986461069115424) (lf 18144022470673)) (node (lf 1581121) (lf 6420178592157042720796) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 864790092823658548) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049477) (lf 3219847) (lf 891813890416377864) (lf 95118293049477)) (node (lf 90673421238059478307651620) (lf 1144031961552699459) (lf 8781587028970692018232) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 963856090486456348) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307430383788) (lf 9371909871923351961676) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 936845489248239752) (lf 963853888912908312) (lf 8781478919489890746382) (lf 936845489248239752)) (node (lf 12282405043) (lf 774698309066784784) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 123156845821996) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 936833944174329870) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6715326495144419672198) (lf 107212987924510) (lf 7674584207470803320854) (lf 6715326495144419672198)) (node (lf 12953526425) (lf 94568200896536) (lf 12953526425) (lf 12953526425)) (node (lf 2056403) (lf 7527136367765052981292) (lf 2056403) (lf 2056403)) (node (lf 3522833) (lf 1130500274499485732) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3490125) (lf 1130534363923857512) (lf 13355786375)) (node (lf 53328528744465) (lf 918839882200670272) (lf 8560226089090658467876) (lf 53328528744465)) (node (lf 680003) (lf 116558702215196) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 1144013269855338548) (lf 15638241477) (lf 15638241477))) (node (node (lf 81604190059559036492267526) (lf 878287698908119056) (lf 8560226073697495678984) (lf 81604190059559036492267526)) (node (lf 8707709976289488486540) (lf 6641512492847125954576) (lf 1044949476047650896) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 7084324430306089467934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909421) (lf 1130485978969063432) (lf 909421) (lf 909421))) (node (node (lf 46732801187861) (lf 810737553593761820) (lf 8707538824106122330132) (lf 46732801187861)) (node (lf 101716973740197) (lf 8264961079325340647440) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 123157382692916) (lf 1761367) (lf 1761367)) (node (lf 8389566573) (lf 1130517865612050452) (lf 8389566573) (lf 8389566573))) (node (node (lf 31338296188937) (lf 1597512) (lf 1071965573032558614) (lf 31338296188937)) (node (lf 2056381) (lf 8264916047727113371672) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 954857687324721196) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 1130531060959739942) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 882806686598234139) (lf 1335429)) (node (lf 1286173) (lf 918841537910636588) (lf 1044931877552914464) (lf 1286173)) (node (lf 8389107757) (lf 819738703387082776) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 7527136368864564609070) (lf 14967038111) (lf 14967038111))) (node (node (lf 83572078723204) (lf 3359067) (lf 891794099206782984) (lf 83572078723204)) (node (lf 8412526040113556504708) (lf 117660831105096) (lf 891820490170597424) (lf 8412526040113556504708)) (node (lf 126457193447558) (lf 810733699665920028) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577847527) (lf 105561438355520) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898505) (lf 89619862355984) (lf 108861046652940) (lf 44531361898505)) (node (lf 8781442908838841073806) (lf 702640715028725776) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 663625) (lf 9371765731446508404766) (lf 663625) (lf 663625)) (node (lf 16443662547) (lf 1098953083653939208) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230218758660702340) (lf 1144000075715338268) (lf 8781442893991406600212) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 9371954874934276915216) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761493) (lf 1015880) (lf 1761493) (lf 1761493)) (node (lf 3162371) (lf 1071941933532561430) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 1130533261996294212) (lf 4630585349)) (node (lf 86440483642843358226989070) (lf 1144021519413788718) (lf 127556637229088) (lf 86440483642843358226989070)) (node (lf 8523341871) (lf 9371864807339775852568) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 9371900848231422787630) (lf 1925349) (lf 1925349))) (node (node (lf 81000833945388945089052676) (lf 3342697) (lf 936823494652723208) (lf 81000833945388945089052676)) (node (lf 11745468587) (lf 963886881576763476) (lf 9003074054247129382960) (lf 11745468587)) (node (lf 44535388921925) (lf 954848888547246108) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 1144026463994478664) (lf 1941613) (lf 1941613))) (node (node (lf 97316511015049) (lf 810731500307120152) (lf 675618011578810382) (lf 97316511015049)) (node (lf 106114751783085) (lf 9664266256) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027423888) (lf 8265105202209998159902) (lf 14027423888) (lf 14027423888)) (node (lf 13798700558169410289718) (lf 1130531059214909452) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 87421443301523) (lf 86866250981406) (lf 8781695095570539806740) (lf 87421443301523)) (node (lf 35737953542169) (lf 86871619387416) (lf 35737953542169) (lf 35737953542169)) (node (lf 679963) (lf 7895990184446622285868) (lf 679963) (lf 679963)) (node (lf 3293449) (lf 16845946912) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 134153707413620) (lf 13221798021)) (node (lf 35736342749209) (lf 878307492667850806) (lf 7674593222366639472676) (lf 35736342749209)) (node (lf 4362477601) (lf 7526983236581629083676) (lf 4362477601) (lf 4362477601)) (node (lf 7315726437) (lf 1144013269854912564) (lf 7315726437) (lf 7315726437))) (node (node (lf 6346382602072256233604) (lf 3473789) (lf 8781478916191355863048) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 123158389555296) (lf 936857587298205764) (lf 97318390292645)) (node (lf 130305886871749) (lf 94568603549726) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523735087) (lf 9371909876321398472788) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 107212585271320) (lf 1062958373240930318) (lf 12013707411)) (node (lf 16308953267) (lf 8264925050528321617936) (lf 16308953267) (lf 16308953267)) (node (lf 12544200348022960848916) (lf 105564793733166) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023657) (lf 1071941932995690510) (lf 2023657) (lf 2023657))) (node (node (lf 7896026205551489900678) (lf 13087637548) (lf 891813891355901974) (lf 7896026205551489900678)) (node (lf 499755) (lf 105563317338136) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 9371810775139363586092) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162391) (lf 1044925283906158628) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 1099008061853302892) (lf 11208417415)) (node (lf 87046201075363972919787536) (lf 954870336271843392) (lf 9076734923155465437220) (lf 87046201075363972919787536)) (node (lf 1728707) (lf 6641602571436743295004) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 7896071254737473241142) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938927759) (lf 783715955024183312) (lf 9076734907762302648328) (lf 96217938927759)) (node (lf 26941189316623) (lf 7526956208386795044880) (lf 1107999870830952528) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 7084333437505344225310) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944145) (lf 747682759421771784) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516071190675) (lf 864780749122306076) (lf 747678904554356756) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 7822284257551779889168) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1540295949585891350) (lf 112162400469046) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 115457101795695841518534718) (lf 1130538756333289492) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 101715094462613) (lf 14362632278) (lf 8781587010278994346006) (lf 101715094462613)) (node (lf 2056383) (lf 7084333434206809341976) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 9371954890327439704108) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 1130534359494672422) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 1130517868027969592) (lf 1335431)) (node (lf 85837127663781805736280076) (lf 94566322036780) (lf 108863999639584) (lf 85837127663781805736280076)) (node (lf 12953559197) (lf 7822284261949826400280) (lf 12953559197) (lf 12953559197)) (node (lf 6510321745) (lf 9371810776238875213870) (lf 6510321745) (lf 6510321745))) (node (node (lf 2885804043) (lf 3539291) (lf 675614713043927048) (lf 2885804043)) (node (lf 10847144907794593103878) (lf 139646433034307) (lf 1044943977013116976) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 7084369465202851627036) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 918839885421969472) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175837705) (lf 1143993478645571600) (lf 1071933684510359564) (lf 26939175837705)) (node (lf 1450033) (lf 6715326490739862650896) (lf 1450033) (lf 1450033)) (node (lf 663569) (lf 8265006123018195828766) (lf 663569) (lf 663569)) (node (lf 9224480056519836713138) (lf 698139315498287116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 17044108140563) (lf 13087522846) (lf 891820488291549204) (lf 17044108140563)) (node (lf 135802505322647) (lf 6346382606463792283672) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843413) (lf 13691224140) (lf 1843413) (lf 1843413)) (node (lf 3260675) (lf 90170355646496) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 1098986071620747332) (lf 2483200005)) (node (lf 86441664369572064459407374) (lf 864790088998453300) (lf 135253218738208) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 8265105198911463276568) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 9371954891426951331886) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 3228021) (lf 1107960283042938888) (lf 95118293049483)) (node (lf 15772016811) (lf 116561319788628) (lf 8560172056890246201400) (lf 15772016811)) (node (lf 44535388872717) (lf 1144000075715379228) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 117656066375752) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114908697043081) (lf 864774695835664408) (lf 882783596853854222) (lf 114908697043081)) (node (lf 864788446912544912) (lf 123154966773776) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 1144001175227432990) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 85221680873486) (lf 17114783975) (lf 17114783975))) (node (node (lf 118208171548823) (lf 954849988058832926) (lf 882787994900365334) (lf 118208171548823)) (node (lf 101717107974297) (lf 6715326495137909162008) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 7527082324569524437036) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 129752774836256) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 1062963871671484496) (lf 1543577607)) (node (lf 53330676293663) (lf 954863182198366262) (lf 8560081973902582349860) (lf 53330676293663)) (node (lf 869299194305118384) (lf 9371657643955939688476) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852630117) (lf 7896161325630509187124) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046286980775231620) (lf 3441023) (lf 9002893888271801679880) (lf 7527046286980775231620)) (node (lf 130304007577765) (lf 139648916504700) (lf 1107994373138595908) (lf 130304007577765)) (node (lf 130306155323589) (lf 10603790366) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485231) (lf 107762542403652) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161436819) (lf 734173611149213724) (lf 8707908115977032499214) (lf 14161436819)) (node (lf 29140480991253) (lf 810727102596153360) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 123156980039726) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007225) (lf 137998641659924) (lf 2007225) (lf 2007225))) (node (node (lf 13745439023113) (lf 12080930868) (lf 891820488425766934) (lf 13745439023113)) (node (lf 1007679) (lf 123155503644696) (lf 1007679) (lf 1007679)) (node (lf 8389402717) (lf 94566322077740) (lf 8389402717) (lf 8389402717)) (node (lf 3424537) (lf 882796790993436699) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3375445) (lf 1108015258960576620) (lf 1122313)) (node (lf 1351843) (lf 1008911880586788928) (lf 6789194543922755797030) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 7822194192156302082076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 1144014369366540342) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 711647915559436422) (lf 819734301515366416) (lf 9076842994153359736840) (lf 711647915559436422)) (node (lf 34637770711055) (lf 684626316519211024) (lf 1071986466974711916) (lf 34637770711055)) (node (lf 1504262754990161994) (lf 783713204902936606) (lf 1504262754990161994) (lf 1504262754990161994)) (node (lf 7449747505) (lf 882790748243132424) (lf 7449747505) (lf 7449747505))) (node (node (lf 117110136283283) (lf 107212853280796) (lf 108861583523860) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 918813493921644560) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577650899) (lf 12214829110) (lf 16577650899) (lf 16577650899)) (node (lf 1148555359906676926) (lf 792718756635082774) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 101715094446217) (lf 15033983072) (lf 9076861016248450646038) (lf 101715094446217)) (node (lf 1400987) (lf 783709906368053272) (lf 1400987) (lf 1400987)) (node (lf 794719) (lf 7822230230848925761582) (lf 794719) (lf 794719)) (node (lf 3277089) (lf 108863463579696) (lf 3277089) (lf 3277089)))))))
set_option maxRecDepth 524288 in
private def p34128 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x516e00a8011039d516600881d0a8af1a1c03382a0a8ab11cc249545384fa054c0f08385054206cca28c811289f22e43ec544d80ea125a1c0c7410e86074a1bec38107d20df29bcc07b26f1230e2c284928e6b18cc39a88ad119e230a234c40d080e10246e241d788d21e4c3c68dae83a7075c00e81d28f471d0c3d1544b82aa0642367c02301824ce2365c6cf0c6e1b2a40dc8bb1035512611481552671207e42c881ea88f0ad4182455f8abe175aa22c0a101ad09261f683e70c260922158c44508920ac2a21d443127a096c494544384aa09b44d8544182aa0742a1fc6350c6e1b92a1dc51f287550f643488d310e950ee07486d922b950e621f8462850f09ec01d82cd050d50de0aa8196a86b028408054338142036aa18d35d080a1c6c1ad542fa5524aac37692a6a6a708449a985d6a85305f4a1442b982020ae405082f0a8571e3c6124ead9d5a50aaa16c38d11be20ee465883aa85750ac5d8824f179150ae12a826118b550a62fb9318a84f509ca14827304ba2f02a14d4271792096c611542784aa09bc1368d1e845b083c116419b833609cc1378269174d5096a12826d04b6099c5cd5425a84a2e9c1278bc0a84b09541308c52a847028406c5421842a083c06c541f814203faa0ec283057200b2a0dc3870541506621e845ea82f0bd4373541586161b9a846c11b21194f3e0fd93cea8270fb41ff82e8a82301540c9540f85021a6c329540d8542502e37487ae8b0305742c0854ca813021c401c803280f233c3d854058dd222c2a01c01d004603faa00c4a31e094ffe15b8312a7fb2354441c8cb11054fee23893f9809612329fbc6530ed61c642eb53f5801e20044668796a7e711ac23f53f184f60a1a9f7cca918aa095c5d4516783d2078c0f79166a7db2b9c1288af295f72bec57881ab15cd3d6e7dd8f7103d20774785806b1f1d3ba67ad8eed03ba3ba27adc1e903c63d6a9f4c76b27d14fae235865b093a11fa9f4c7170bad4f9e1b1865d007e0a229f2c3b927c7202c4668842a7c305540c953df848e4f76226844902094f6e25685dd098d038630c844d0efd037606e801301c14f66293825d02554cce22293328e9b1da430a874d0ef94f5e1068431034608ea9eac20d086a03b411e53d388821da439c877c848f084412344cf8c224f42264c4c90b5a133a9e8c76908821dfa76ec5751d5f1e9c3f94ead84de09a412e8b9a988b11a475787831d5911a63c587911db9119e62287911845066e0cd8bb104ce308a0cdc26104da32c20cac195002a066a04dc46907ce119a04cc09b002202629e7c06b01311e7602a84888f37003c3ce879aa79b1abc25953cb8146135406d449b80f2126a9b2c7690e721df42e2871e8fbf0cdc9b2459191961f7a24dc4730b221a7424d53c98cde121a9e3c6710d4d4f1632e8286a7872f4436e8be2a7830a0415647d385021f4a9dfc47327494ef614086a105591f4e1cb82ae8f47111c3bd4171900e05c43d187d2a777161424c53b985021a54156462f8e6e18bc35253b7869e0e929dac055032d21169d68844a76705540ea47818ed21e02423c8b9108d0aa614082a8a75311cc9d453b188e209fc02b802c89d319d427484869eb34ec43524f579eb23d5c2eb53b1a75a22ca9d7c67d00ae122a42fc8a110bd4eb64678802a7570ec45e953a98b0e12529d3c69327394e962c384989013055c20247a58f4a20223eac7a50fa94e8e01680ab842a02aa9d0c0a701fd4e7e2398494a73b11cc24b53958d420c529c6c47327291fbe9c687eea73714049ccc7a90fe94e5e35586e2a72b1a8424b539385020ac29c8c155039d4c7e2f9931ea71f1094115487390e64e3646e88a2a717062c0be802c830f05e40c3802c845717dc115538988e6126a9c3c6a109354dde1079376a70b0a0435082b0a707107c23253818a8615b23dfc8c50f7d4dfe1e78be2a6eb083c9ba537d91ba21ca3e8c8b90fa120d62f884f08f5b1eb441a537b919e216a9bcc6a1055d224e451888b91ba222a43cc7e511491ea63d488789033234c40c488f9152224a3d3c7a7111d20fe44988a9107d4dde2fc9375883e08b29b9c85f1142201a990c5f926414dc641888cb0fcd1dee3b4877aa6df084410a80fea6db0ccc1948b52a6d71aac36353699062232c46a53678c82191c37148d98c6a18dc37147ab8f5623629b2c41d08bd4d8e1e49322a6c30eb41fc831ca6bf0344116535d85060a1420247cf8b5a1f3c28287ad10f94d6e15b82eea66b10a499a53598f521f34095535790aa1f9646987e4a6ab03ec124535382ba091a9a8c47508ee175a9a7c5410ab14d3620b85ed26394d2e2a08574a693034c14582f0a68f1aec1695345869e4d0e15b842108094d0610585ed04394cfe62a8bc31a0e4cf6211818326314cee0768b22a67308b41148423032d4cde18283e107194cd61a6838ca66708440de8246915719e424646eb90021ba6466880a820b1ba431f86ea8207040c00d810490571eb441547998f3222ac3195331860a2384413c8bb104d208646e8820a65f0554016532d84220922468c8d311a14cae429932991ba1fba993c8e30fef22a43fb532587d20e92991c41b08bd4c8610780d5263f109411647ab8f561faa98ec20b015e087c98dc12b0fca234c3e5422b841e06141155319841e08aa98bc4af09dd1ad635a83ff0bad) (ReplayFast.packedGroup 6 0x16ea426c8970b75212e44c85ba87cb21341f2479f90960f92007c79f001d1e5e3cb800e8f431e8400753858c8e1b1a9abc20f29494d1634c9454875711cc1d5531f88e65132158c28105610a1e33182868b0311dc2c0527788ea4f3293ac60b27a91e76238879c8fbf10f43ef527380f24ea2274c47109d149c623893c88fa701dc3e9526f80f24efa935c695278d49a6107931e82c3084c0b0471f8ed61c7a160c28305811de63b487788efb1da43be477f8ed21dfa155c281055512ce23a84b2844f083c1134229841e08a2117c20f045d0a5e13f8296852b09fc14a429184fe0a42149c27f052512262388488891f11c4247435b850a0d6a2a6c4770a990a3e13f828e848b0844122424b8422092a121c2110485122e238848a890f11c4243526780e6525a3a6c4470e9903863b480e0a4bb01ec9c2525788e24eba901c4e10915473e0db802c85e703c401642ed85da0fac179449588e615bc24a42ad826e51fa046c2ad24d601bc046912524e5023637a808ca31f008c06b514b80de449634c939ca1871aac36248c78cea5242427c44326891fae3f583e51152213a40ac8511029230e25884f488ff00f4059847e916f04dc07f4881809651723edc06b040a075400a945c8fb3075401181008e6f029c08046cf8d2e1aac329468580da025a317d4050d49124e14082b1048512362fc86ce855b430c0468003094249a49358471055a016c030805f24ae473c35093a4855b430c0468003094249a4238926b24de49743ec856700aa123431e86350cea19e49389275092615bc2c2858724ee473c342862f0e2a1cdc46388b91022515c92b86ed00f60ab493947d9a186023400184a124d249ac3ec858708e2531a3ecd0c3231e00cc046926b239e054c0ef87db0ade161493b862f03661f6445c881128ae51a492b47db811a430c001926b094249a44409277116e01d403d914b24ae1f6ca3148b7811a430c001926b094249a42388494910311c4405c69d11851f6e40588cd0f5e020ca37810b0cea524489247b7914a15a646988808abf4d5c22c42a1a7d2175c0ae854c83fb15a42af4003a186023493581fd0ade16142c39277239e18bc15088510f721f6c001462f87060e2ca5692568007519400142a18d0a18ba0fed26b2186499ca62926724d6430c04694c9239e07f43db92770d0a480c03c808d27660e0c1cb925704fa532c15047b783fa49aca6491cf00f2499c8618399283651820fed26b2992473c03c926703fa11cc04687b90f6e520c42888a124ae22dc409827d0d0e0a841c181d5002a1a9432a86590cb649d4a399268890311ac24054cb902a214445b86a50cb25332a64d0c329925194a3054c9a4ce02343db88a11026520c92b94630eb649daa41d26b270f11cc9c35267a4d611cc86194cb24ce5324861948328c349ac23990c3011a022401b803328c249a48c785670f3a13b4a3754c9a4d611cc86194cb24d611cc3db88a11026533c03c849b24ee022ca6454d184fa0a82a67c7b71142204c9358473011a473ca4f9257270f01ec9c3549f84fa1a1ca4f54cd8ebe49d2a0dd3b32835232608580868c5f22dc464862ea6f30a049bc546b84fa51aaa65c05b00c253269c39256a98f01e424a54c580c253141409256a98b018402f9257239e4de61cb9378a9871a1ca4054c18146175a937c70f0119480e8c7803324060222046c08d0ec249baa54c1ff2951163ea0580828b17163c2c554bf902a18cc42888aea93301e4a4c54538aba175a9f1c06728a50eee9f183ba90871a4c24bc473092d0236935926f0d2611cc046849780de125a046d4bf24ae499c93590c3298201e48e7838503ce530c93b80610116202c46688430119530e3ab926ea98349ac9d3926ea97f49bc93594bd8d2652ee239807b092d52e634786a6a7cb0e1c9f2808a8f8723343e154b7840252a2a5ac66f290d52ce308862a801300240d654878ace521a424c8dd10920f92a40c27d290152c632386e6a95f08040238092a95b0a049bc54ab83ea025aa54c047012d529e238848ca94b17dc11454a38c6e1b9aa50c23319bd1f5e46687d6a93f0e14150549188e25242a4ec37306e21012045c27d01150e5617c8d6287230e441ca82e0a937054c0d954998d264efaa4bc3092771525632186450059524e239866b29230144276848a89d713ac26c85d68b17162c2eb53bb88e61a449dd548f8d561b8c39c8652915b233c4568632a837463c901c1e9240502361dd84552405022e346941a8003022c000808ca91b1aac37353b383ee4ecaa43c471290d522e3f287f0a80f0afc202485ba80e216aa44c27d0d1a0e2c150548780aa1232157c281055d5216238866f0919503613e81e7070a5034045548383de480aa40c2f7053d0ab618582aca8ff081404c547d889a51ee30c8246a8f322d43525477870a0d9c9f29456a8eb0044010867928e7159424654718ace064a170c2e105b21012a28c27d03ca0e140d69451054151be3809270a8db171c277546b85f20a7a9fcc47327f151a603d938ca8cf19e42b293fa915711c4455400380be06cc0018088a8cb078c90154638716515aa30c03500624492a2fc8a10f6d51760fd849980d6025a1d5c69d00de12621d4c3a907e20eaa0d7c063046606ba9f3c27b27cd515e13e9456901f09f417b829f0f8f03bc40788c50f8d)) (q (ReplayFast.packedGroup 6 0x4e9c0f3807b01064a3c3d7868b0dd22282a8dc4b52a2b19a49f955118d1600c40859510aa17199c14453a3aa1649f40079103274644cc018951b0ec21d7496a931506ca199c144880728be5454a8e53e58cd24f92a85c6712a15547e1a783a6aa3b003c88180310106042c98091632a331a4c98f53a3801e440ca8c802f006a4e8c93e5519aa2e546c989951d251e1a2c9808693263e1a9c8b18671060249f4a8c829eaa3b1d8496a95170d2a49ac353930124fa195433694ad262a0e0c1b28289108b21141dc551b801e440c030805d251e499c8b147d18fa205caa8bd5172a0d54660079103006a204ca2f80832602003c8818693263e540c8b15517801e440ca8ac1ef24a1544e3458061022e5446180950f810e502c14f550d82760402a85d3012a131a4c35355078ec24b52a82c2d70809540e0899250aa03078c92853a385ba4e8a13cc7612621003e0078279262153fe01d82c727e153f6a4c9300808301041b18288a9f7019c1c294d0801f003c38792b8a9f31564a7bc883113153d633d8294a9e753dc45954a5869e110c1d354a18c6a4e72a4fc42126b506e60dc8160a74719c4149400980c61f0c3eb800901dd06be0d79250a61b13849864e0b855e4f0414a884f052527ae33e8294900b2e0c57a81a51645003e0079300823719f4149400f82364a3c036800f2266011409e8094801f046c94794ad070601b4a7c91bb100a458c04e803913d6050c46e8095013215bc025804903b6070c976927d23fe11ac13d806302a6003c0d949eb900a458c986811b29e905c616e82928237046ca7c91bb02e2050c09e930d24a244cc4f592d5040a2f640ee91ff11024bb42798b0b897e363a4f5c17124a253e48dd81eb027a046c402916313de2f644f5808f012207ec9d194a123fd05c608d8299100a458ca3f92d5013207ec92891ff075208cc1c28d0f16d6090c22480e91c15046e08d930d02860264585927d02e24bb4334811b261a050ca3f92d529f246ec0208363051220043eb880522c601940fd925123fe08cc1c281ac9617046c986814300920254037930082e3046c986814328fe4b5414c94f9237620148b1817124fa495c33e84e111024fec89991ff07524d5c9288385021a08645854171a9f246ec08d930d028651fc96a9467262a0d9c025880522c6019401f866705122004374949f262219bc0b888af2265527ea79949f00d647fa13cc8432601046e14c94f9237620148b194fb262209e4a3f809925aa07ec92891ff0752046c22a8233070a2da4a408b1e84f353e48dd880522c6042409e92512266188c3b092d503d6115413c84b5097e529497654fb893a4c04976806f0096519c4408097262a47fc0ed820528ee4b52a7cc04704024c040378096a9ef4eb414454f5a51e518427d9312a9e7012c04981db28ce52bc0fd94f2900b04dc034880529ea4bb2402c13729ee00bc0248047008a49f48dd91330cd205c604c947f03b607ec96a925123fe0d8c10c815302e20a223e8c7d1100953de09b8069012953d60258094a9e747fc8dd9477262953c60c184230bf24c62a77c30d020153b632e86a489f320e41c644f389e616fc27c42f382aa0bcca205453888a0e9a2b1c56328a506b60a981e1035953ae1e1845ea9d3212c45254e782aa4ed2a72c63f0d89538e21f8464a9c31a3ca4654dfa6ce1d3aa6ec3eb04590e3e1c781d4a9b7019ca4f54d9887a118aa6bc44d29ab186499654d38cb61a92a67c5f109dd53360bf8160a77f00f49df54cb8cca1202a64d4c91a52068c73e54c9834e069468754c78ace529aa62c2711a55530e1f383aca94b012c337848aa92f171c315549184662efaa41c41f2631520621f8242a8e70d440b0546f8bf208a2a32c62d27e551860369334a74709142e293a2a8a3184c122456b8ad622aaa26c06f273d512603788d2a8371a5435353a3848609141f883f30b8e05849d154058c32092a7eacfd31faa175a007d44f001d4d862219360a7cb12fc9f953db8cd61a9a9eac06529854f36343829ea7931a649c4527b8e221bfc93d53c5a64a11829dfc4bf27d54ebe33a848aa7531c7c32953a5817600b23ffc61326591f06347939684f3027410c8039016e09e43ff87c0a6bf17cc211822ca6ab01ac0fd8092a68f17cc11453398c2217c4315533586164c7634d93c0a407308c5e4825117612376350938891a71a4c9c440eb81d61e6a150d3510541233e3439450901f019440748cd841e5122465c20f2671231620a931c88ff11ac23f44938422124a45dc06127c91ad63b686b49173105c9a348af88e2480a454c05d298522860309480913f09ec9e2489d8a1e4f6a10ec20b043908de1068236847b083411e489b8bf24d7a3b8c7650ee10a2613d8288843f082c10f42218416088210dc20b0435221e1d89334847f083411f423b841a08ea11cc20d04710a8e13e82a2853b09f414e429f84fa0a7a42cc44926a91dde3b387769083216442047f990b21fe23f6c8590fd91f8642c87e090f722a4443486f915221ea428c8a910dd1ee642887b88f4322843d0486d917621b2432c8bb10c91f3645d87cc9063232c418484b91a6212a3cfc8d30f3d21a64698868909b2374426483791ba20da3ffc8b90ffd1ff646287fc8f7b233c3de4797919a1e5a319c8af0c6516ee44f85ba9133226c2dd4897913a) (ReplayFast.packedGroup 6 0x55aaab9c54502c155b63f68888aad717cca654b6baad655b45b54b7f8c162dfaab8c181083a11941f982ef05d219dc14a556d867a0dc20abc41d2aa6083ca0b85f302ae4c62ab5cb6b2ad61694ab68441083a55be1e78462aadb3b1412e8b88aad70e445c1c789170555a60c1837aaa8f107419b9546aacb12b428254bb8c7252ea1c8c5a516d50dc61e7809a82af10743b484410c220b843be84630e36055c1b8839106b547e6616878f185d2dae4028bd8961f01a4083480583b6095c12682592aca20145b58b0f170655a4a6591f8aad317cc8fcc78319792e0e3c18ec296ff03b411f4b6ba7de55a42f98e94961f0cf458795531d892c3e19e9553197e0324a0b480584aa09345878259170a076cab285f32642095c5b988050a6e18aa5a9d3990a092016308860f100a2d4c99d81d317062e245b5873316fe14dc36a851123f247dca6fc69729bd4cee21d83c508bd2d4e5c48b7f066e041429b86d502062d4c288933b22b955a6ab293ef2996559c60d8d1904aa2dcaab3d56704b6095c57a5567978609b45915565883a10949f7d3ef2aca098c1288bc2aacb306c1268d18aac7184c99955618d723492aafc43b078a118aaaec437087233e2a9bc4492a6d556e34e9454aab3182c0d5939b047d21f643e8504aaaf05a410e5555a6d20db2aa9c44108c955462d984caaa9f063498c554d8796026aaa5c8830aa9550e05a9542aa930cecaa3c43d08c955162f99482aa8711ecaa09501099151ae2a0946b0989550620785e3016a54ee0b78220aa6f03dc3ff552989965404110550781ee0c62a81c8d9297121f69cc823e905720ac43e550190da1fa2a7fc049012d223e44788e2a9a712cc2eb54cb819208b23eec7e50fb952ee32386c4a64710ec1de9322a9230f1404d54178be64dd2a06c5f304594f7603c939ea7b310ec1e18462a65f02cc0728323047a4f64988c7cd0fe94c3633494fea60307d4a204aed95da03b457352ed8ce2012414952d58cde1a9a422d50b06ca211295cc05d022a020a020c1ed0082200c000528f809a066410782250bad49f60aa81f903a94946038932ea3ff055c1ad43e58cba00d43d887af275a1ba444f8289279a103c15a83e4a2c700d408f94092a610f963438061279a53441a6842f060a209c1f2400fa572003c44b9300a207113430c877ca0f710bc15a879f10460c941824bbf8c221df244bc075224915ae2a994ca84f31ea444b41af8cfa53f20d6c6870d49003e83d800f2206458c02e856b25da00dca9d808728be22d40d781ad29a64c420d6c761035906be0d694bb251e1a1c13c41ada0f6003c881916300ba15ac97680372a76021c3d786e929764a3c0d78383075206b4a6841af977e47fc9289417265a505c0d781550c2e4c340ea5251835e07e48ffd2d520f6003c881916300ba15ac97680372a76021c3d787d729764a3c8ff8385281a4c04340950125aa52ec94791ff070a003c88181e7177e458c928824329212efe96a907b001e440c8b1805d0ad64bb401b953b010e1ebc37494bb251e4ae493e925103de540c9ee91ff070a08cc14e8bbf05ea541a9eed50324fa4ae49ee9416aa0f11340825503a572110ca94527da5aa41ec007910322c601742b592ed006e54ec04387af0fae52ec947927d23fe0e14a0693010d02540692881db046606d42b79454a82f06bc0aa81cf261b01e4980527d83f206ba899c41f08c541ee8b1800f2206540c95c800f220615ac97684a126221a3c98094550ade52648ff94bb251e458c02e907b0f5e1f5c92881e3046606d41c29506a0ff027414e80ef03521e6a83dc56b25da003c881930109424c44a4c91ff006e458c02e95008ad706bca5d928f001e440c8b1805d20f641fc2b59133296a159c988941724fa00d417f9537010e128c986879c85ff197401a868700ba1ec43d793ad0dd2227c14488a9279a53441a6840f05fa0bfca9ec849102e0b4aa0bc1af262b015433e94c68ad754f498881af00aa15ac98a865929764a3c343800f2206458c085809d00ba4ae42b394a7091218d431b867d096a49f4aa0880d282e0a7aaa0c00f220600c43de93ad016e542c144821725aa0d74a9fc203032952c632094b0aa7b52d40d751bb809e0a4a0d6c6872602526498840eb8f5e1f5c37487b104fa53ec1c281530c620a7407581ac835f06bc8dd553baa6e458a0d7c00f2206458ca8181af22c5548e33e9522835f003c881803300ba4ae4980869924de51548ff856f02a6077c04187af0fae06baa9cc69924dd54de0079503220554860299520801308cc0044e0b8cfa015c7055535911a15c2a99c051091154c632e94feaa5f19f402b848eaa5b028c93b552b8d620b02a94c447020952ee95c869b29764c02a93c5d72a4b05642a648c980620174464552380ae529aa80d501010554762c1857d0bad1f463e88288a8f3517ca3c53138ace1e7295cd31325721bd498852b9a5724c02a8bc0550ad553f602888aea97b132ca35c86d112d4e8e345946aa57354649d192b92626003c881916329fa1ba4a8e928f297a4c02a7ed4fd25aa548c007910327464ae408a805d0f5e545c0415523801e440c0178035006649f48dd95218ce20dd414a54fd801e440ca7e803700664bb4a5a91baaa3b1a2c450550b86ca542aa7ec00f22064e8c95c811500ba4c4ca7e930123fe))) (q (q (ReplayFast.packedGroup 6 0x55c7d24085942a580480580851ff619846604291a4de4c7c1484cc1a00e3ffc89286ed201d198602b8f2b00aa0fb41ff82ef1f9a402c1668f6307da0fec3ae901306fe0da43b78dc485233dfc7a3810b2bf90216b008f2b201628541f683ff05de17542e184790cc2130c27b960b059a3f340298f6300923bec23c802f041e170c2e8960d2c124fcc42e88610f7e1ee4148867b202615b42a98e59198202bc0b48084ac131284b049006ac1b012477d805307da0fecb0684a1200e1d84b07c75d06f558360298f6300923bec01793f310ba21843df87b92c1a0214b03c11d1f49021604280052c0e02dab06c0531ec6012477d81e91f49582e2e185d508f213dcb008f2b20160fb41ff82ef09863522b04d3a71ffd581e10c8fa4ac0b0844b01c1571f7d580638495ff0e1e41a2affd3a7209957f602f81df0105216e42d8086905b4eb4416545b872e516aafdd5e7028957e62b783832bef017c0ef949aabc7085410895e2abeb16141d355e1abea578479c55f5858e0b2c7ec55f3abe60bec17b8ff4abe717542e585c30ba23d1417c8f56abcf08541088106942b0fb41ff82ef0baa084c2e182152bce402c79595f31f9a0b3450a95f509ed28567e682cd0426085450a84c31ff657d623889d5005957ce1f683ff05de57b2af8cfe105ee3d22af6c213042a57b2a87c2150422041c9b782f50212543aaf7d40b010d57b6149827f0c7600b250ac213042a285450b802cabd7084c10a89d513ae00b2af3c7092bcd57a609c936eabcf0fb41ff82ef0426085479c95e5005a09fc7ec82c713a95796239904cabc704e407e55e185923c9aaefc1a50471382e350807b1c1530b61398c2caba702d410f55018a1e177405a821f2a02574aaeec76d0d5e175aaedc5e12aad5766135827115c9072e0e381cb0059575e15e8318abab11c423a84eeaba7177467c55d1888a185c0e68246ab9f17841349582837b11140de8242ab9b1404ae5c7a9112106fe30b81bf048d571e22281c904850b56068822e85a30b541eb82d0ab071054057821ea7df2c341298b20985b09a412e8c529693127c867415799be055c12b95830f2230ba0abcb492b064fbc66f95c7185a17cc60d825516e6055c747853101964d1cae4c62b0b8e167c27a84f100aa561a8edc5e50e461dc49fe934e82af2d24ade8cdf1692560cae38c2d0c2212d40ab8dcd27de17cc107820d0c56142c30586bd1d2e1b2c3b284170bd25724a0683e708461df47248c1b0e861d041c0875b1ce253241d991daab931af42568769096a02b4265886710e2213440f853f267e175c70a952d2b6d571e12c825f183530b674a82571859560e5a48cdf0b4a55f412f9582ab83102419095c08c8f191c39642978cf60a5aae2c44b06371d0430a877c862f0c6c1f98316ab8706149ab559d88465672ae0c2b505a556fe2a0884cab7b3a643c18e96ab771e4476355b98c2256de225877eab6b17cc99e55b391be1b543bb55b18dba0c12ad7c0cb045156b622095a6a6631b7499887768d3f1a7c15555ab8e460db2ad4c41f2add371e30684390e66371aad3c41b0792118aad2c325056a1af4ad1c0b505a5568615a80ed0609567e8fd823322bd5666220846296932d2466f9599079e2e0c2208463083e3654129878f197956760c1822697072e0c762cec70f1e3b12acdc677052556662d28b4890fb10d436c860b095a03b443e559781da20ae182882b0a09531621e94c4ab2b1054aa087230fda236c6955561863e1192a75c15927231c642a65327872e01dc9c84ddd8836118a6e3c1ab0eee4c9c11f4b49aac2337c0ab8bd904aa09645a48b37083e557caa48d751ab2365421881a3056a0c942cc8d930c0e03b436c94ea9b634ddc1824b49883e557c6e38ddd169210c40d194170b3255240658ddb1b62376430380ed0db212b4288887cab2710f4ac8c3cb08c555c603b82a8a9d753ac1825561aac2337aab3c7430ef955865ec824d18d553ae11f93778fee20a243dc41f2abd20ce20d93d8905f032c9bb45b786da20bc419884910f616dc2ac54c586764d8a99fc2b5064a0b4a695c6bf0bd21dc2687c1630aad33e625684ca8723183c31541578722055c2278cf927de559c5e1956b298933e60ab83910b4a34ac3c98d2c98ab10eca7541578722055c6964b238a62534a0abc39102ae1e0c69741578722055c62a8d19083a1104aa9833d08c62c8c13083cf1785235619e846482af0e4468c9561072223545e1841d29962c8c1378d2b02ae34bcaa3955d19f2107446a8bc30dae557c2cf85991a1e349ca648d290c0a15043998777111e15d246ac1db042e23541ae933f2ac317cc683cd2b0f1e34b246ad38f1a4e341c69687232b2655c45918d07264234949c78d270bc61074209959111aa058c98c85f31a56149c1e7809b05ba0b8cab0853d011a0d8c96648d58bc62352ac9cd07264234949c78d270bc610741138d2d02c6104c39188d52b2355843b848d591aa220c2ac85410b3a34a2ab8c41d067a0324ab88226ab1f04dc05540bd818a02f4016558d869e0deaac5c5c709e9562627895878cea529aac2c36d100b1eb44444391900a097c1c895838f223b0a5b5c83f071920165b5880518361694abe55818b3e3a42abfc4ad098955f674a957b8f1e3a5aabcc6b9098955de34d82aaaaeb17cc98c556b884a) (ReplayFast.packedGroup 6 0x3f629dec215042201cc0834b27964e093458a538da00641849d18fe89f3706ac3998f9aa4f7078c2c751db80de3d2a79acf351e953f5e03d93bc9e6b13ec8284c618426083ca384b1d84222c6c1ff83f506322cbc0768f472be601ec7a5411980b2046477280751e05048e33594b88233016478180791dda3bec03d8ef705ee0fd407183ff0626046208fc69929190466071810f0422051477882331639043e087805902323cac08e810d1df601a47a34119824a048c08c8ee300d23c72087c0591f4a3c8c087811f1e7e01a47784b0b841e084447788f304a22412148c63b0c7a00b20e1c6750096583202cc29103862c2c79a805907fe0fb413f801705d259047eb41c38386476a42fc201012d070e5858f352a7e217caf48f51010a0ffc10983f5042a08447dd8c6104323dc40239495005a52344cf8313046609341578f8f1262070c9804c6196163cd4a9f805907fe084c1f6820f042a259c016804905d23f5c1638c60a3b72c2c79a953f00b2476c9c683ff07ea0c6493d538d90be57a4a9f527b96164ef482451dba0da0ffc1fa8fed062a0be4109820f042a318c4ee802d008e3eec10c8f709617217ca9f8059010a0ffc1f685cb07ea19ac353868f0d2a1a44a4a83150f020124af182e92be6358c6a086d51e760b1c7ed485f90be2c2c34d80850d56172c1fa9625055d2c2e585805923b6418437c905aa3b754fc42f82812c8a0214109821523b619dc0248295292a00b41578473264649ec9c684bf1e5d4e362399026a4f711cc2ea85c309e2083c1088983137a29c41288fb2a3b70164a9f885f1616476c140964507fe0fb4174938d0baa170c2788f2f204e12fc6ec849d2091476e16195ed24f6476aaf6c0492bd9538679a82c71fad49eeb1e82c724f5476e79982c701193cb6b1d8f2c9ab71a549ed4b0b90be1a54b0449e982da476a42fc85f2bce217c1f683ff2c720ba4a9f805913d2225ca70964693d3217c02c953f13d258e41f683ff05d258042ea85c309e2356c7918fab1f7612745854d5b9ab6225ca7055eb841e0844b1f54e18baa172c2e185d11e5e0b1c7ea4d5b841e57ac02388971ed258d4797485f87da0ffcb1c82e913d254fc02c808507ea0c4cb218d5b2be653847a182c72c6e54c4403885f2c8e4efcaf85647809657aab1bcf5105ee3fb27a1cfcb05ee3d0a6adc0592c860fd41ff831307da58e41748d5b0c8a2824163939d1fa5356e4f483f507fe0c4ca9f85d50426170c10a964509e258dc6ad802cac8b084c10a8471009600b2b21c3f507fe0c4c4f4953f00b23cbc7948f1d05ee11cc10982151ab6276c0164d5b8baa170c02584f11ab214346ad4b0b8422055c5858faaac830b1caf5563f925e2594126899aac03021435583ed07fe58e41749600abcf0ffc1fa95e6ac7b1c4479a563b858e3f42b1cc9e9042a084c9d885d50b8613c413f953f009200b4b1bc4732a7e0fb410783f504223cbc81384bf130626f47d98219049a09447b4894914e207fc22f4f6d84fe012401649e9aa7e0214109820f07ea08541088fb91eda09fc33b8049005a0a544b3899f049a0944498936313d13db6799953f00b20ffc1f682e9011a0b1c7b695ea92d3083c10889a112d209344994f6d841e011c7b6963584323182b19c213042a3c9c9d895faac6319ac9b5562b893e58ac986562dac5a3c1ab17c1571f5558b637f8f128b1f01842c793a29efb52647be562ba6e64f92b0fc145165d54fe148953f00b2587c37e906cabcf0c54af356298cd6539435355fb806200dc796553f80b258a4a9f961f010a19ac1ff83f52bf6506c18a55fbac3e0164afd95e7165e4ee4af95629ac3e3c4c37e8058ac4f1bac14f4f27806a00c47935625aace1b8ab11c2112c45587e148961f2c41588e0ab8fbaac434494824561f8eae021435585cb07ea1df434786e2a81f0844a07561da24a3c0c2509614ac37586c25084a32059586e783849d1dfd586637c9038a72b0ffc1fa82150422041c9ca931eac2f1be48285615a24a409ab09c4df2c1715942435607a64e3e0aa9fc125023e3c8aa07c1571de1330637c8f12960b114410c8c68942b1df437142918e1e0162048c6ab281d016650a9007198211fc02c802f1e5602141ff83ed0cc2024477d84a109463fec8018fff00ae015426f82e91f9a3d8c243960b0512201ca2f82910c7e1b22048c20f0096011c7fd8f63093a3ffc7d282192a7e3d1c086960701222c12b03c20f04224c9c7bf81dd04662e6aa9fd5e920054c9e10982110b0e074223fc65b0cba3fec02b8fcc830f1a849374059998200bc00b8019142a401c795808507fe0fb410a82110caa18d433a86770ce63fec1748fcd2026584c77d8059094211fc2a78187090221843dc87a52a163fe4b03808700c2017c993447fa00e3bec2508fcd041e11fc40382892a160d74a9f8ff888ff083ca2f885f27e611fc043805f1ffe49bc7bf447f88fe02c46305613a0263f347fd83ed0b860fec2e880471ec615b41bf855306d235aa660d4951981584633a960d89be122ab05c5670aca3d8c1b49012ac134f6c04256018cd61b1aa4ac213042a5252993cf7f264e3f7272cd00f1ec63fec1f685cb07ea170c1fd85d10eba1d5c3b090130ada1dfc80a8ff906f6154c3ba83671cc528560428a1527b533069ce8ffe942b1a4c7ff46618422)) (q (ReplayFast.packedGroup 6 0x8ccaf08cec81d7067414e8ff1010a40d4045905f041e0fd41fd821101d6026479c8fbf04662c0c10c8f7503fe408c1d18385163d0e5e04290350116417c08480eb1e7204347df4309810a40d4045905f0612042408580eb1e710d7e34992d48613019402d82111f7e078c11980830f661ff4674878f0f2209da14ecd7700c90a6e0d487ae810b0844b018065002200840428f0f094200dc834904d02ce01e47f88f93046a3f643b0875d204641dc0f38385108908d634993c6816f0bdc0f383852572502c14e408587ca01961f6820f07f657fc83480651e72021405b9035046a4dbc7aa960509423c3c023804928fe3dd47ec8fbf20460ddc10c810d06c62c2211ac08526de02dc81a808500ca3ce4aff906907fe084c1f682152c0a12848268f0f08e644940168f6d05e23d541408ff107fe083c1fa9075063a0c0447b896b015e282205bc2351e1e021405b8094846b021411a936f1ea908d610a821308e202dc01682811fe202140328f3907fe0fd4071810b209a449483a831d060223da05bc0651e72085410993b11fb200ec042804b00aa3c3c7ba8235096a4dbc7aa809d021601747df81e90432020c05b82758f7e1eca11ac0551eea012c78783ff00ca0fb410a821327620bc47ec80851e72083c1fd936f1eaa042c11a867920ee0dfc1b48b09168a02d45b04235842a084c9d88fd900963c3c02a8f7500ca3ce404283ed041e0fecb05907706fe0da47df811d04322c22042c065010a3ce4aff90690116417c1098215042204240a1813b1e1e3efc7aa963302ae027402e84a1209a40d49d88fd90cba57a402a8f7503d2086404187b10f7a4eb405b8289096a0da483b86792c150196aff90690116417c1ff821307da083c10a821100ca04fc0a08f0f1f7e055c25090352762014427093a880cb57fc834808b20be0844075903500ca011478784a12c050196aff90690116417c826912520ea1a0c23980eb206a196c109820f042a525406b8167005a4c7c1618ff104fe3d547ec80650602010c93d40eb80a21384a10409f827e011404a408ba09a027c14d8f3900a2022c03795e881170a6c79c809f00a211c41848f55072e3f6477082091e1e00d408b805d209a059c7f88235204603ac04387b10f5e0bfc9d686e920d2542c04590770ea241f2075c2352046027c238829b1e72014482681671fe23c3c1848f5500ba045c1cb8fd9006a128ca9c90691f2619bca6381e71eea03ac04142359e1e08d4251876120d108d604f847105363ce4028904d02ce3fc478783091eaa017408b83971fb200d47708209010e544c17f907520d21a6496a416784260854140807b0059027e1cb8fd9206a19a4021846b0a16170c2ea84ef06123d5413d829b1e723b84104820f042a22dc08493bd1e1e127c02e80870d6a1ec43d982c326f64eb43fe80df2a2a1204144804d097612dc2078f750aa20d7c0b6816f02ce1e6c04f814d1f7e0c7ca9e82d3046a205c13a861d10994ef61ff83ed041e0854022813d27530bac06f48b78a16170c2ea84ef206a0c247aa83971fb20a6c79c88b728420b0c0228f0f022e127c636c05d0d6b19a4021940927e10c261cb8fd905363ce428585d50b86085410886b5201604cc45b82c3209a01d463680fd206a13bc17a830d0612010c334942120ea3fc4022868b1e1e018493dd62727e1499e186810298db0a6c79c80510d6a402c0998215042201d407e9495061a41d496a86f720d11ad61cb8fd905363ce428583ff04260fb410a831f05d61ad445b810902623c3c7df8035209a01d4636802d05023fc49339539112e3e4c93d9074a4cf08440ab4c6d872e0a6c79c850b07fe0fb418f82eb116e04c47878fbf0422014481a849f02ad22de2ea820f0b86085406e80d700a213ba35ac20f0b86085400c95d501bd0e5eb02829b1e72013c1cb86b51e1e128c24f9069206a52d4a3a867107da0fec3b0837b05291ad61cb83e580de41321cbc29b1e72013c13f8213042a5794016429b87ca09fc14d8f550a1617542e180ad09ea084c10782150c624ec481a84bf13e231b40168053072e3efa318c07520990f9645b8f0f0062048414d8ee104123f64318906909461ad47f880610dee021c8b183e48d6b0a6c7aa80ad00e6021418493bc8c633f6493390352c0a19bc23888b71e1e142c2ea85c3015a13d42e583fb0ba218c42459271209a1ad400880170d264eec2b293a8a4cf22dc787803102420a6c7aa849f2c564f94805886124ce1ee47f88061010d22de14d8f55015a08541088069116e02127b6c213042a3db214dc29b1e1e13ec83a914b20990e5e10c8f74853702b414d839700b235de03d904c872f0a6ca2b8d76855301dc1cb82a8a8af0c2c7eb904c9aef13ec83a429b815a13ec83a86311192502c14d46318a1617542e184f50946127c8269069206a19bc24592710022165c9e4429b813a044402e8ff109f641d43188f930062142c2ea85c3015a13d41fa83fb11921ec43d7945f26f606a445a904d0d320a6ca6894570d1a41a4007875907464b546bb84bf20690a6e28585d50b8602b427a838505360e2c811800f0eb241a49df903524ae53b47ec553989464134a4c90688c6313ec83a9539209906a613e87c30dd20a7c14e80ef0c6206a43cb55ed8b365152af4d4952739578e306823caa7f004408354718236) (q (ReplayFast.packedGroup 6 0x1284b0d8ced204e0104008802f009a013cb0e8f671fa240e49ca83190cba3d2402e811505f6318c10480830b1e1ec43d78fe1275a1f5c35088dd24ba0a24937856f070605940d98f828413076c0ef9606808311cc01d820f042a059c25b80df1fc204d416182e50d0e3d247e888a1006a1bac44f400380021ecc01d88c715060ffc10783f5042240c401b849f2092416c239804102ce000c25b8fed026a0c4cb1b8fbb023e318c66c906d049a163a020d049006e0ffc1fa8011009a0104b108f7120da4e547a8831900ba0824041858f0f5e3fb43eb86a111ba4974937856f0706526c7c7420983b6077c9938f8e824b12d4a324041821204549b78f5080030004b114003821204a425b905a80031ecc03f803b041e08540008041005e00dc01a80028083000409287b30076010410482ff131e0824239816700a2585217fc7b3024a010423982ff02ce0144b0c8ffa85ff1ecc09280010082082401d82ff0622418437c900285ff3fec7f0856b00c23fec7a4811505fe021a188c67529f90bfe7fd95f30f49082601d8ced015a082410782150022016c03d807501be508445482e5021258447e880871dbe3f8417f8f488083000409287b300760ffc10783f5042a0c44020801100b601d418988a909ce047c25b80df02120b0c17280870d6a3f347a187a49153400c4548fe880830c4400081250f6600ec020898f93923fa4030898e93930ffc1fa811f18c20c4a4c7c687131d22a67a781152bde22a24c7c03b07fe0fd408f950f062501061888001024a1ecc1ff83f5062a01047ee900f272a28246ac40418ad657cc020805d0f4a200e08a80868f4b1ebc37493cd139115ae07180418df20102276c07b224911fe08a8f4e862304943d9807b0002449403d83ff07ea0c4418c8fd68623038c02086f918c2400a020c5d50b96170c2e88f5718c24182000c71109da11fc3d9804f1f9a01447fd831100221e940268f6300823fe47d281e900021ec49bd856b0ebe404a3d2c211021204a408b941f1e8d13b63d9831109da263c092847302ce200c3d2498f8076083c10a81090252035c77193731e1d1e963d28086900700ec3d8937b0e223c3a3d2c061131d13b6092847302ce0c443d98213041e085406f942105860424276889f100e517c043800100b601840ed802d2bd63e8a276c03b042a083c06f82e50e223f32188c7b300761c445a241258f6600ec1088ee11ffe04940178037006a00cc18884ed2c5d0c46107821501be0b947e88f610cea159c247400399da037c17288030005049603f803b041e085409287110622042406c84b701ae3c7416182e510c21e9400143118e2204941884f1d896a23dc6764803ac223f42188c03b041e085482284e7096e04d406f8f4b05860b9402e8fd3010e200c44f412580761aac00883111e3a12d4063812526f623dc3888cec8623013c00885d50b96170c2e882c3018a04949d6889f1fa9049618887b1010e04947d94311842a0844030805d1fca3d2c18880fc9e3b013c0268051041e084406e81091e3a1ec4043800100c2017c0ed90271ed23f4c7f28f870cb60104a2d901a9e3b00ec9d68f1d1ece3f4432e82890d920da4339903e9e3b4dec32d8f691fa601042b5901b0ebe415a787c4b509ce13b480193eb1ff53b8e01d82c305ca227c7e64b45841e08545a247a58f4a227a770d6171ffd35de16180de99db139c276902c968b00bc5a24c61826a4dba5a2c037006a3fec7e684ed163b0b9406f498f8e223f723d9c7b320921c3c7ff48f78cb64fca3d9c10f00b201fc1ff83f500f601d418988f728261ecc0a4898f165e0c9459647b380b201ec47b83f500ea0ffc189805b002200ec08f96110f663fb47e58fdd1e522c747f047b380b2016c3d9900f20da3f6c79d9039163b12848b147b39e4e504c02c805b021e1a2c409945f010e1ecc1808d4115063cb425094e09507401c2508ffa8d171a2c9d1829f14130c047a349c99fda1be47fa47b39ea212847a4429b9e9e3e2c7998fe90f6600c404e82f705351ece00088c90f65263e803870d200523de02c8075021e01fc4c790071392052447b8b1c93933cac02c80751e8e01ec7ee805b00762724a8888f7201d2726250896b1ff5263e02c83f500ea0ffc03d8313021e01fc47b95f32c3d25ae26f925691ef0fd402c807507fe01ec189811f007522de34c86e6915f0f041e681d285570ffc1fa807306320aaa318c04f0c61019602b8064902f3b8c0868ef08ffb041c0a347d180aa31823dec4fb1e251ece79181e31e411d46089811d1e3918c633b82e50525187630e825104be263a30ec97b04a62a0a25dc20f042212ea2a8c9b512c609ac4e444bb897626d413389628977093c12d897a896f139ca104481809201921cbd425072d0f963359508872f4fb4572430983260dfa148c213042a0a4214ec213042a1924325802c83ff1a5c37340eb8cd61a9c045c63f0d8d019616f959a8077019401d86311ea9021633383690fa100ee032803b1f2601e4826403b810a40d403280110116417c0ff803b1e1e00d40188fd91e7219f4457403b83fe021481a80650022022c82f83ff07da03ac09f81431e720bbc01d947081d70e5c07541ff81c60a747f88085206a0194008808b20be0ffc1f683f504220c24787839701d604fc0a1900b06260bbc7df82f70236) (ReplayFast.packedGroup 6 0x202e239880a915310fc3ff489b841e226a42cc21110b1228620f822a8237015c08d46cf88824f44367877c90b710fc0df48478bd6574a407d319045a02849c547c38bca05ac20c821c8f7b1844223877c8f6b102419684588f67179cac143b98bd60ee23d8c0c92b391e9606595c28ea3170411746918e860e9a345cedd047519a630381a50475198619888c48c5b12b42f185ba8bab10fcab74593a65a055a10fc5ed043d0bfe220844d1a32112c70a815702062dcc07282ff068e44f22c7c529025512de02a81fd2b0d11fe2fc822c877302c410f43698c161df43bc84270da22d4c11e42ff85fe0ca41958b7285ff4db470a42fb889a5012155c6030a8257342b9429b80c24f320fac06b02aa07d40ea42098d321b8a0b3c24d04b22c520a4c7511e46042c79f412986d20a22092c6752c25020e1198cd8808319a4020402f89762c2a000c001005e01bc04195e88233068c7bc400180023bec08c803b041e08540928f0b02523bd402782e501be58c4273962c825300bc00081251e165464000803b005e05240928f0b02523c1c77d81191dca059cb1887bc82cf526477680630076231c77f80430cd211cc16180c527e2059c4008ef70dd24e8c0918f1282530bfc08c41258292049400081190076231c77f8efb005e11cc10782152c36139c09a8ee50252059c06f8ef705860b949ea8ef5101a010c9d6889e8253000477d8129005d05260928001023200ec4638efb005e0f94785961b096e04a6008912519810496000940e805f00047818125005e3ffc3889044824b020c017803b024a0a6c02c81291ffe01ac0368fe51e5e3ecc7c3810f8d0e043a094c06923b500be0179048821f0274119880e8107004402280588083010c041402f807619aca0d803b0b960fd401786ab0d1e1d5c50a402f80760ffc2e583f507f6174418a8fff005e043c034806b2be64f6c34887610f020e942c98040824b04fc25b410f80023c0a017c001005d01061088cd91ac635747cd8d54805f3ffcaf383ff07ea0c5402c8f032be60114109821513b627740164001807600046ad803b000219aca5c803b024a04a482883ff07ea0c54020800100fe00bc10488c7296a0164087805b0556052403883b91026517c17d803100663c7a1dcd3a31fc90bee7b495fd1f0d0aae10881031e6a4112017c03b005e04a48288041000211fc14d8fe50b1e3ecc0f7876120350a6e08484b7021d04a601d83e500010496020802f007600041ff8213041e0fd410a82110252584423f812508e6059ca8c831302ae047caf98a2b005a016c03c829b09ce12dc06f810905860b943d2429b87ea0ffc18995f3145228b408780870f621ebc37487c30dfa17542e585c30ba23cec7fa8f5720fe3e5a092c03b000200bc094847f2c220104335902705360164087805b010e1ec43d7937b0dd20aac0398fe527464144355868f0dce0bd43628125053d0aae2e585c30baa174401d8001005e04a4b08902705363cbc020847f021e016402d80870f624eb49868fd50f6a211c3d787c30dd211ac33583ff07ea3d2c330809d20a20c6434582fb1fca03bc34a829500ee0aac4ec835d1f0e0e0c1e0879b2036067c1dc429b8076083c10a84e7096e04d406f81091e960b9402e829b1fa504a602081290e26411214dc035010e1ec49bd820f042a1ad43d9951482530a6c017800100760844239816729262284094936f021222a4b17847302ce0854109802d04fe216c1078037010e1ec49bd950f0c5a4fcc25a80df05861ad4288808c90b7216c7f048a980c2017c7be412988e600bc0b3812900c201747a2412987ea11cc017816707fe0c4c020821504262284016827f053a0a6c000803b29261a4c373812890b7083c10a8fcb10b61ecc35a48a18536000401d949308e600bc0b3804107fe0fd402d807506262284318812891431a4ca4641298252228437f902d271a00dcaf748a1841e08547ed9039006a1ad404382c30f62037c9bd951a90b73f2c7f0803510b6545214dc02f0082016408788a100b60084822816700f201d414d48a18e26010223fc035006e083c10a96112bf63f442738b1c825304a423f47a59f561ad47cf466180b2007c335868f00421aac32983fb0ba2198438f8727052a504c3634661803e19ac3478021291d020e9f9937327e101067ff8661008201d403c8f7f08e600bc0b38fdd00c20004349803b0426083c091900f0d16204ca2f87a5021e3cac01880832bfa076c7b181930b2e51523d2d4931ff6127c17f9002808311cc0178167000200ec109821500b200b414e94931ff601043d247b3896a35da3d2cfdd07ea0fec9dd9499202a0eb47bf838b14b10106335849f2006139c362402f8002004402c8051009a00bc7ff91251cb100be008800107fe0fd4017869500821e9418c93c08f4b004402c936f018a031c365803a8ad709ac12f8b9a81a7094c5d340418002004402c803b0cd6034a017c02f00823f92188c3f50efd00be020801100b200ec000866b062200bc069c6ab01a500be14c802f0022579c7a58061022a021c3d786e927464142188c01100b2014410482ff89ce58a2104d027093e4112069c6c501a61b1a020c041000105960b28aef02d62c220b2c16f02da2b92020c011274d000e40087d70365000603f803b07fe083c1fa87b30002231c54180030946))))) (q (q (q (ReplayFast.packedGroup 6 0x3114a6b80e3266e0dd478f834f021239e41a4853c9847138c8058449188a04241ba93371e3e18641238c231fb53a5618680e09cf332c428f934c9847402c2718449021206fc29d93dd0a3e48d25d8d33100920dda271cdab09c6406a29ecfa520160dd421193271e6614f490c44e3a016138c221841b077a118a29ec6bb1a9d138e80d83cb266e138c3c88e7889c74cdc74a8bb10846374c1ba93371e3e14f48058c4508960c6c0e992b90fe221a43c88c2303464c0428f8edf0d7602b48e18e9d238e138c1164bb19ba64cdc29e8bb11d2b1e4468f4dd3a66e0dd43c88dd2976310c495c87f126521f94429873d176232c41da87b48a7b4cdc1ba81091fa2374c73c8d1f1d2a3c7c35d852d26ca32c4a7886cb0a7a490a9b2c0af2601311699b8c449fb73f6c1a492109fb73f6c6c45337a016106ca6c4f33a66e3cca336c6710cda0df278fcf1f1b1134de0d381a31a6d4c469888236a6b312ac27b53418a764a7299bc6730d8d4cc61bb907f05254cbe33b86c6a6571ccc3bb53278eda501a980c0e70a3e3dd495c41c98392071401652d5855e01dc18952b988623bb2787c76b1e1d49ee1988d4e855f0abc18c51dba88a035c00d82bd2bae0abe189869b055d402e805901aa39f004408040a5814a54aa805c3cb20153f860718fe085ab17e421182d4a3771fcc8b1c59103e13c8646e8423041e17e4a78889b091a3c84630513da0fe46ec1bb500b9fa2402a857c4472acd41fe1bb867b06f5402e8058d88a0fb01e40ea5077856a3b726d8c0e51b613c2e2f486b90ee136c66d88f0a9e670de433b8f32a0eb18249984a2d945a0fc4ad3506d808e064a834c5b50ae9418621b80e92b61417e21b95b0a0b710fc9964ff98a5a04ba462c51f11893b7636c8edc860b10d49948821047a0c142fd8ff8a01704241ba8343013538f68058e3ca0af10d421b8d3c8fd7082c3f542d18fd2206c16841d9840e16740ec50518c324d423eec5130fb941362a0868b8c0e1a2a3eec0e9025507ce3ee81f2a08b179c82250498bce102c822c16b043940fe034806d062540e632186490dc540d600c802b032540c6058821aa05b10641dc43759fa20dd481384411b111cee20c93408e4f151c39d872706a5409e8018daaa0471ccc0d390ae9e7310c479c8eeca0373f446c44f398fea1f3479c43759fa20dd46c44f3981ce3ce21bac3cb0fbe3f446c483cb06e9405612380712659404e2108189019e089a2e2c5c5048d3ffe03581ce86eb3f447ff83748ea3011404943758842117c6c4436f88420dbc16e83750ea11d162fb87449fff3ffc7e883cb1b11403e0349434a0171e0c71f4fff9ffe10842315007906e1f8a15cd48d0571400e3c18dac9fff04241a34ffb869e1d0c1d24ff98da21dfa7fac06b03a93fc618c83130d363fb603682ae9e53112c7944fe98e86440a7f2c19d05f53f860ce824a9fbb068c1c6418d8bee06327c3c60d27ad0a9e1a78f87109e1dac1534fdb97be0ed46be4fd986a20de27eac61901c2440c123932d0da21cbc0ce80e3266d36c636b8db0854f0d3c42784430eda0a9a793cf270fd13ca637086df1e513f4e36887a29fa31e446d54fcb81ce19826d2cda51abd3efe28f812a9f470fcc1784f9fa6523bb27cdc42d1dd93e5e1428f2c9f2716f4ac54f8f8bb24cf27c5c76d057610127c3c421051a1ca41bc4f0b8c1a3c2a7c1c1bb239d08be06a822e9eff1cbc8814f7d889a038ca6a4f75a6b21fd27b8c1b72ae53db628c85009b4b339c72c8da49ed310d411e4f6781ce3cfa7b1c21306a24d0a79ac0fb1e690b560c482d49cb3039421a8e589ec3206c3f44f55a65a02847834f5180ee4f027a7c61926653d260bd818900593d1e30593d69e8b1fa40588f269dbf17a435f8ede9e874ca493a4f3b8c6a528a77fd1030e863bfa79cc51f02592f2661f81ab17913cd607c802c9d13091c9a981d49a27305474481a51a250d4e1a9871e9e670de41bd80530525379e35d8de69e5f0d4c39393649e5b0d440164f2b81ce339a794c42126864d741a986529dbb49d421a8db099b30c8c15a84170bd21afc0598cd9103a214476e4f2790da3b72117c5f9045d3c8e3f2873c9e4305ec0164f1f865a353a78ec3151e3a0c62789d3191e2608b278ec073055d3c4e02680da9e1f0d4c2024f0b81ca08f20b9c00d02e53c1e123932d00e20402781d32b08b10dbe210836f2a093bfe30c844d2206091c996874100e21f6277dc02303a93bde3c88d889deb1c643294eed81ce182c11e4ee3a20607fc07047818c3211343c0418d831a08ba770c6e10ca5203e2fb880e9dbf02cc76ec51319f1336635f8cd89cb3181c11e4d778da203820b8c7f90c59013e027817091bb108c46e4d2b835633b6303823a8e8b10840c680d5045d1cf62f69582854f194c39e82a707491cf639e87450ca5336605982d29983214440e4c63869e514a630c42326312d162189558963b10d499740b780c202da58ac4152a01233e03388ce891b004c2464b0b887e2352333c5fd2695059e12a81668253199c09449e9882627a2584c2652bb52a0e13995d894b3181caef4033806657f2516c4232ad128ae2089556945304eca77438f82b60e3a50ac1e128ed282620a8846843f106410f49dd80de027a4edc079264d276603593009393105c695498f884a532a46ec5f72a9d) (ReplayFast.packedGroup 6 0x4fbe31a9388a7db0fc41f38378a7d7008c00a80daa7cb130c88c53d182b2064a9e6c5df0bba367a9e3c41b28314f1620c8dd4831b108c0c641678c36059a1a8c54506a14ef67a49318a777014427a41b98a9206e29d4d257090e1e7433c837ca72b177c2ed8ea482cf3ab40b3861b1d5a2b9c1328b0282cf059c1298ae4a71b17e4277435186a253320bfc17f0ad94dce2ef85e118e9355e21a8d5683730d440dc53718f02113424d8246a6db177c2f085db19954d3673d89eb1d5115ae3f28a0881a715ac069856b17820994629456b84e215aa069c25901a54d0633a8486a4cf0fc41f3837ea20b0d441bf5087881610242068c8495072a0c8439119021642da843c111022e421a845c06f00920252796c7ef04752a0e8a191050242422a0cdc61b1506066c586826515e530b6320854c965b30b49f7826b04be2c0a193c32716593516211820f166b4d747968404965b355c59a8d44864f0c9c596447f819611fa59ac323166948462ef85dd0bb63b2a597c61b284e2cbc12c827116412cbe573825f15e52cb65968b2e864f0cb41938d40a2c717f42b84efb80363bea596c32116593cae2fb898e9e3f34aca4589ea9a6f181c0d5823e95a70f9c3be44e3816a1af427148d58882107446a4647867a4e0a183c3c301350b861708fd0858b19cc32386c48573406c1629027083e1104ac8902708820b1420f84650212409c162820f0572107c2208f1f060e34dc1e7831b03a62b4c8b18f2b226d0c1e3b4810324ce0c1ca0194310ef53c7e1e28d369cdb1aec4f44d138cd619cc3b14ad395a6344a3cfc4310f3d34de81382c51793107cacc436f86de1012569cd3717910ae616282b91fa2406a38dc79115a50ae68138109057248421cdc44d1fd20c6c0ea43998d7227a21b7c39b0e350ae6813910301c21a5c2268619058a083c084841f2872535c80a884705c24d341b782b885c3440c20f9439089a18641238399202a535c070820f0ed21c6c20280a505c2089c18d93b2858b0b149b682c51e3e409c220841d08c60f3c73651cf8026473a46dc44111b54cde009801101fd3bd69a88ef50bad48464238346a3b70d6c202471b82b61c6a78fd1db1e3e48441624f1fa04e4cdc8ed910301c218642269015037e1a5c08483491e3e4e24084851f26814db66c4826718e51c6e38d835aa6cb211c1b851db858a476c813933702120dc49a6c84706854cde73682c4a6571c043b792b0a64f10442f3953aa4f7082c1068c5aa01717e40c0900aa4234844133825b18b54846658824f1a3d476e639824f19cd458e5ef825519cd39b65ef826118e508be212822e836310cc0d84e6b9cda39aa6d2c34d1b494186203836ca01703441144fddaaaa1dc27edc69d27ed3b460b6934e8f3f1fcc41d8ed0881f0ad4207879e9fa3107ca714ed1869a0ecc7ee477188261dc26fac3b306d90d860098023032d0b3e40c879f06c20b3a6f3cde71da21af46fa4de78d72379a162c2c520353e6e25781fe9b631bd490b4da5882236c469540fd804a007c07e43758046007408042c5858a551c1ba483987660e321bac83918e636ac2f682c5083a409c1ba8d6f08820c6c2318da5079e1fc47cd8bde9e9f1074aaf48399abe3d3c6be842f06ea35bc6be902718e636ac2f682c5083a110430c8247033a0d34881872f08c60ebc1e7838d17be20e47cdc7e514553d3e7f490269e670ccc22c4ef7882234ac9b88ee08a97152c38f4eed886606c439981a72859206e011801501b1163e195858e836b0cac40d41b18c0a4caa003c1b5000e06c276fc6d50db238fa6d8c16f1dbd1b9631a86e491b7107423248c58e5e221a45cc51f09fd21260738a58908f038418694d6903710d46d847eb8d26194a3dac3e9074d138e99f8f61108d0f8621d874327890dae8b187e6861f0c341a242d188521ed2052c30f01490b161ba8c731b56353c6b785ed0822560c3f2885505a20ebc1628ce706d63c7c6c4842d08b10dae16282d11b56353c6738c730bda560c3f1932925720f146be42c59b563bdc6a7843f05a236ac63985ed078a1fac1f082c529ae038c93d88c4858b0dd46b78d7d069a0ebc63985ed1a9e560c3f180af0eca104410581091b5a10cc1e7884917be05a41b582c522263f448bc43e188ba138c80142d19b5631cc2f68d4f2b061f8c99482d119ce0f847cd8d8887c30b446738dab1a9e026c18f8c730bda560c3f4881b0fc64ca40578eec85a336ac1ba8d6f02120b4478f8d89069248443c383b1076e36b46be8f4f17bd0b466d58c730bda353cac187ed11b61fa440d87e3106e02bc1ba8d6f0822026c18f900b1fb61e0c45c86bb1afa36b41ed83e10ee20b441b28f32a017353c6d58c730bda560c3f188211abe1fac15a809b063e3fa48308dac9ddb22e41ed8eec9fcb10e47764fdb8f063fa46d64fd1809a476a799d10301c21cbc1868fe507193b860b795aa9a5710442f3816f043927ae2188d2a86d7104c1b5873c85a302bc168873c9063015c4f5436b82d21f9c418836a8fd70dd46b78d4f1abe36ac6be8c73069a0ad420b873d085e1d943f54edfa6e20db2736c7831cd93a760b590929d2b1b7c7704e798022064a6e9d3e12661311600d801101b5308e013801901ad14f621c95e286eb0dd480d44e3a9ae112474a846486eb0f2c6d587911ba6308c271900b0892)) (q (ReplayFast.packedGroup 6 0x12404b85d3080202540b08173040a52dc3b683ef0b820ff405584f1026e0c745d8907f02ef1b141774173813e04e4055416180920ff42e7827f02c1019620085d307fa173c13f847300ca1254024908b00de05cc09e8137015605860b0802c82e7019424a804900de025c84584730802174c13f817313ba04e4055802d063a05dca26431d88020fbc14782950cee0bba0b0d45d296e05820b9c31d00ca12540b9804900de025c1fb83fd070e517410293f318b63eba1c3c31d00ca12540b995050d3240448024209a8ce1a320b9d08b0cca10041f790330236541492b8699019a41bc0b9900905de070ca89417382860e1a032c31d0cca082481992572a4618cc032838720d605cc32f856520e118ce332950902350e1e2e985c100ca524c27a41738412199418e90330cfa53f479b80312a0a1a64837896b20d61aa408d827f20f23fbc13e85c908e617043b685d308063f6c83995230a9e495c25a868110620d7416193150aca3dcc83887150e4a22f4460800b0f321f540408172801722f445f87990f7e002c05c4209863a128c1c384730eda174c20185c90b8209fc104867d10625414a9190791fb60d7434c854f0c661bd4841856521021c5439288bd0dd2518c9398f988c673f8c3768ff68413082481d86ed0df240dc7c28ffc870f0c74239876d0ba6100c1f785c907ee17041fe827f0caa195c83c8fdb1fc618cc8209043206e1d7c7c283a5203211847fe838708a635ca319c8312a461cac32c4495863a3c04a8286991e2a199478686f71e12541434c8f15023619f43328f0d08020fbc4b594fd20c60bba18ec4730eda10042e9876b080617241fb85c10ed20ff413f846b092a196c250863320f23f6c32986810d32205402d807900ea01bc2488eef075a0c747738ef91e363c541c5830104fa383c70982a30db61cc4a5f4815892a128413f863320f2127440a8ef90ed61db423986530d323c542e485c10ba6100c7ed8f1b07ee0ff49398eef075a0e2c8318f151df210041fb83151aaa3bf240ac27f0ed61db423986530d0241e420085d307fa173c024908b012e0a4ca2e94b7040a058401680bd015604e4a268feb1f1a3dbc80f856f27c51a36a5b820506f518ce24a84a10cf619dc31a865b08d60fdc1fe931f2942016c03c807b00de3bbc77c8f111e323b9c34382091e2a1aa418086331e361d6c1d18d1e8c6709f438a838b0c66205415144958cca1254786806f2942199424a8f0d00de012404b908b08e61db420085d30ed6100c2e483f70b820ff42e7827f20f23f6c329829320e61a64a2e94b7040a3e441d3816120420e2401680bd2b1e3ef2332c27f0ce21faa24ac49f08d610041fb905d092a1d7c3ad907120e6199438a92731f22017c45d94ad1fde0e2c346820920de22b403a939f1ea6402418a8d5585f235527a9c13b0b3214ea456cf531fde09f420083f70ed241bc18e83010546384c40686db115922ee3ad83f707fa51a41d64495a4e640841fb83fd1f22079c9f98fef07460e1468f90730d1a12546bf8bd51176168c1ae8d7929ea1c8c8384d1f8ed61da468f53f3a95a57d49c350798eda1dac23993f2a0cf167461250118e221bdc80841af80ae10041f781ae8cb3195c32c907912d6419a0d7c1af2c220bbaa84d50520121a6483795151e6e0b94a845515aa0a1a64837900908020fbc05682ef12d6544e37f905caa232a74997c78315411fae3b6876b08e61faa901c1332865410e3b685d3080617242e09043205211cc7ed44958022014c7b9849527c53fce2d195229fc73fac7f1896b1fe53e163b68f8484131db43b48208a0c71db43768f111f0b0b7c9974d1f8d3a16143a74cb1894240a262dcf851fc640647fe94db070a079422883ba81a7034c9018c5b04ae09346584c5b9a3e098c62d5005a00a1be4831550fa08e12748144fbda0123fbc20083f7062a41bc17c900920420fbc1fb845f1f7a114470455098de641aaa82c76d0ed609fc238867d0ca5410632d86592081540616493f0a9df006c25954ed848a055aa71c6292a39538677d8f068333064cad38198a9b3107c11354d582d60dac822507781da41da794c7691e5153361238156a9971134ad354c788821df2a55c613087e091a8ddc1a327ae0ecc8dd534388424d0c7c586e6a94701ac02394aaa937042429b5495806a021aa49c2dd0235523e1c18feca8ef0ae45ca4e7f889a091a73ece7d0e8e1d0c7604e7d9cfa1d0473f5475a70e0e8aa38c33b013550e6a1c809b083a0d0aa32c4632abe11043a7545b827a13ca73cc01d1cf1515e0d591eca8a71e0c6cc54458f1236baa1ac6bd1aa1086e10d943190f218923dbc7b70c4950b639d948b0475509e515948b0cd106de224861929ae091c0db8f34a8431e3458c54198d26515276ec0ed1db9504e21c823ea80b4a7c25092969ff70f047fd50318bd640c2516c3c914591236107848ca78b102c9e24f7184ae501269bc4311a6d2c2e20f943882f305e47b84129807e04a2584c41d1615152e2088b0886b30d642a541a9806a0232031c06303510bce03882f2a81f503c4b182651259503e1298259124d502e1bc951706ed50261f383a6a78b10549e254078b3a4e220dcc01b0022037a0bbc177037150162168668a80701dca204f6981ca3da29fbc01b0022035a9f9c6a10ca519fe394828d0cfd) (q (ReplayFast.packedGroup 6 0x117e20f845e85f327fc0ecc2f903b2113430c802b00423c224e2c6e7135f03dca6b49318bc23bba36dc6db164d24460b5916485f30be4319c78f0c650be62208bc905f20764220831b005600840e889110ed226bc49842c18c92009c2328405067a0b024d7c64900561934013820f083e4e0caa48463067a0f2c16091da925b068c072913685f3186c29d82f8922311043a183c5074e0fa44d742f985f2009c01080ff1222039c28d81d9125a450a488c51b0f2a0be40ec892d00560084474890508820c6c0e88911034a470a4d7c6490c861d0c3d183c5267650541d4492d935e24b413788f2935f097412c88e8935750c469546338f2a2a220ecc78f0c6607642d18744933f10c4348c1ab209918ce3198ad70d2226543c789cf04be2a224cac4412b511a463198ad70d221e3c4ca469184a60be63c789ce83b318cc56b85a30c361924321863b0056008400c864d08e2377434882f908820dc41e795a703321a9c19e872d0ec61b1c3a181d90286516a348c6331bba2b5c28d85a313de18cc2ce85ff0c4a228c45293290fca1a444e28ab7131649d46958a311492531453e879315991a462d189ef0bfe189445287e51146222c99486490c8626ac4f586910dce1e8c4cf46918b4627bc2ff862511464ca444588a50fca26ac4f589af12ce189445287e51146222c2d189f50a8234ac4f083c70d2227060ce8572935f18cc2d1897514c234ac51d94c514ae1e4c53449ab8bfe18cc2d189c112c61504695857322c626ac0ce83cd0d2226bca628795136927be2f085db130d18ce319884f089a186430d853b048e07ec28d8f1113dd213e3ab91028c671e5430d853b176218ca2e5c5cb109d2ec63b98f1504ba094c48283cf17613c5628d8b2788e648d2319c7950c3614ec3b98473136a23cc31983cf164e09a491a4f1188e611c4346d2d70d1a4bba4d7c64308e600844d7838907164e4c9424f0da9d21892784c39b048d07ce822816b03e51d162398471153a1d149144e7f873639fa2b5c56b11493ab61088eac9ddf09947774f018da213fa511c44d0635267e93a8a229263503c4cf937312ce279449889f90862509c4f04efda65227aa77cc16d23753bbe31288790a951fbe3f786249dcf111c1e287430f6a4cea772c435284d3ab63b4905095af192432194d715ae0382714c1910ad91566695956d0ab1384e391918899f3144467c4ddd8c9218ec23a84710bf2032c27b898f0d8d316e20d8c5a82e3182c106854102e23dc268fc41b1a3d06fe22681be9b1317e4ad74691869e111c3484d5588360f24ad3809b07e20cf49984d1f869e0ef41bd4cb1869e0ef421d83a298df2a3c4da82631259316e21f959097930f2c6ee4aa5954a05ac4a44bb191de2f244904b2792c62f244e944ef8c9218ec23a847109de13c417186c6960b111c7fd421b84ca05ac10d4add84d2189256bc0f70dcd2afe490826713312a3e5478941049a25ea547c25704a2249a50bc63b00320bb4a4f829493bb2a44324863b153a1b1435c803b0c3a4cba4d2c0e7228d205e4ca8267151105269b78149102e3b924b5c20f0be6187248dd3210d8d23ee3c8891a91832484547847508ee00bc12d85d70c26274a45fc9d301ca28da45ec0e7137922ee35c86bb142d22b60108019012d0eee1c283ba866b0b1c19a930c912723ec07389a4905b10f49ff4815a522115c90f46638cc654023eaca7108f629da19ac82d06691bae37595308f331db456b878315b91db63c4878f15c51dae9f693b68e8b2afc23d8aae8e63139c17180da8dcb17c4aea46db88e611c4914849d246d1a3625090e28ccb112412346598fce220c2ab465788361192260c4c1245d18ce28e88f28c5b1fb4316461d8ed218449a845d382da05a463745519ad631940b58bd2892b017408b84a3010d0e56a0290c6870f107c407431d84a2098c5db431582a64fd217cc61d0aa10bbe35586e50d8908263c18da680cb01943b48208851f0be414d424b8286422a0ebcd971b1e1afc6a3417383ae05ca104d4531b2d06be449862482e736346c487851b15059e0a18098813f366436b8d58810738a43c18e2680cb020c338941b00ca020c338875720b252e482987751fce027c7c286ef209d027e829840107ee1da418a83952001020e04180652095020e0418065017a548c2d18065010602f4a91859f013d02f66588f04813f027c03280830a7602f20b0cead02ce2c9c57e40bda802411a04fc065010650042e483f71e0a411c2509029023620c492b952302c214c43a2813b067a4cb40698fb68107020c032809f0ce219f4a87904a813f019404f8481209e020c82380490ba6170414982dd09ea495ca87904b29721bc4829409f80ca027c04183f7080201a403683130ed204148238f4d09f6414a041c09f00d201ac0368065017a02640a1808282c306bc08d408387ee100418985c904963d347f38f8920023edc17b8082817b027c03580651f1201b47f380691e9a023c2e483f707fa02f4102901c817b092c1d7838507462ccc0738cda813f01240328097012a02f431d8293052a1ec404b83f7012a11c40b0814326c6027ca5b8205203a40047988fb7160a3daa0b0c3ef07fa543c346875d209502f6024809707de0ff405e8209106102f6024809502c2008c04b83ef07fa09fca5b820502e602f489e828e82e7) (ReplayFast.packedGroup 6 0x6446580cb064225ac2cc81708643273c12b8956858307642cc859f0582194436486270c9218ec23a84710c860c8437246518be2190e3a281718f0e05c2160c0950ca21924321863b08ea1da4308877f0ef20fd477a87570c521b6a0ecc0db012a00ac01082c103b227fc2cc859f14da251454b8a930a8223a44dc81d1085a069434591c90e5e1dd455088f38c221de2474c0db14da02540708a9d0f0e2a82190c4f1019a1b1a160c35b01b6192431d802b0032167c536894502ae098c10895370c2625fc42f8a2f2ad6232c9a88a1301960fdc19082c10d9a1ffc901900c8d8b11cc23886c4917f17042e4862a9177111c3bf48ad8b7a3c1a3b6c43b0ed90ef61de93b69127483c929830122911e6620a90448edb0ef4a8f41d983b21db2326c4390cd1170e0108019012513be220877a88b7099482243a3883e315206dc0db06b727fc0ec879885832a4450986bf1539036e06d85a5115a025431485f10b861704267802b0c9a0e8c1e58761078a0d6c22d82c11211116e23984712a223c4438983948583116c22e833b05810e8e06d85f30be2192431d83a3087e118c20e86cd117613ba1d1c6430c761a9c1d1485f8c5217cc2f888e913050e8e2d28599005600840e8885f01b6026c31485f1012a133c321864d0ec61d3ca32843b07d20e8c9e0833b1211217e06d809b0be6041c31485f10bde0254267863b00321934396875d0836118c1f89331067a242227dc09508e648d48a084fb24751b168238f05093e40a206dc02b004216942cc86c50c4e036c10894ab26a207541f7955e81b71b1431385a5115a166406d8095099e00ac01081d12a221b2442f93511dd225743c1895690bf11cc23883f707de02f43b084628d9311cc7db89f526a11b162d288ad012a133c321863b2a221a9c28b8f1088ef033427840db81b6041e01580190b4a167c0c940db8c9218ec06d891b0d89036e083841f2632505c1078095099e11cc010801908e2009c23b843d2a8e44cc06d86e50ec2217c3139351017a544223bc6c9020e009c0108101115202542678893124228dc45f86d908ed224e0108027020222a436a847711e6224a23bc09508ea11dc7ab86270e0e4572479c0ed01d223ca364c927012a133c5034107883e505c08381410c56183caaf86c8924f025423986d525fd1b2631d882f2ad6192436488bb012a133c321864d0e9e003c50389f90e662792083c41f2a924c6410780210032009c7e893830136041c1fb820326a2189c04b814c91f71d8404d48ef888a091a474c47308e2167c4bf898708f6143496b417195662b44562895d13a62b8c3b28170917b2acc2868aa08fab40d42398983154a45fa277c019004e037c23989f112ce275c05a912a85f323bc13188e883331f5453641779e063dc2086c4bf097a447204ad03905f20254285903912d604340bb85111305043608686e482ef40e404a81770b4a25ac23981990a42167c552903522fd066604a8511152105de04a90390056008451d861102ee11344ba824682ef142c08686e512d616940cc81771305066628586e5033205dc4de41998a161b94126894902ef14840ab410d8c9218ec35b86c50be213bc000861c812b40e40868199012a0be44b588bc812b05dc04a9039003211d42388027147625ac4c580d701be14c4a674199a072113430c802b0042091c4ba82f882ef02540bb410da072043417c41778c9218ec363410d821a05dc4b188fb2072110404a86490c7600ac00c8471004e066436389270be218a406f88bb225a46c4970898b0432260c4c3847b02ad249e32490390c221da4493410d92c623ec04a90391846043417c898b8c9218ec36387690c22262c2f886291176490a4c5c6490c761b1c23a847113890436324863b0d8e308c22087690056006423a8471033207644ff8611131604344e2d35109ee22ec01d410d8c9218ec3638c230042009c2f88629117644b48d880ff0432456c08688ee931700ac01094ab12eb16941cd48bb9176288435e8aae92c740e40ec859f13fd249e32193510dce0fb4aa448fb91f640e204ad039012a23ee4b582f882ef40e432486431389025681c82f9012a40e4324864308e6008423888d50dce112c15b83392a6e05dc31485310c3a0fb402c8001027e04d435b831305d627749358709072905de324863b117a3ee40bb861d0be21b1245ec5a509772a3c637896282ef48543849242829324141308940812b025447790390c92190c373844b08e600ac0108019146227fc30890af063616944ba898b124e07544bf80930102069c8524095a0720be404a84bb0c9218ec36290390c861b9c013801901b205dc47d861d0c52285c18688470292093c13389b4829311c448588bd2285025625d86490c861b9c013801901b205dc47d8021012a052251dc2f9207105de15b86490c76107419b817691d316944744a3183b240e225dc6490c861b9c81c84bb149223ee47d89048977192432186e7207228c413489ff0be218741f68a3b097528c632486430dce40e45188a49883a28ee19b9552946300840ec89ff0be21874756936f14621e447b389ce946311cc4da80e71e95242e91593e52485242601080190b4a024c48495110a5a3c42484c9091216148478849f588e63eca05ec0bd2095138e20a84e293df3dd411e49e18d7a2c52416c3371059)))) (q (q (ReplayFast.packedGroup 6 0xd5c4bb879113210d5e1ab8a3d134e41243f1932913323d1c51c4999949a1b243c38a5086af34ac3f1932906ae1c8c54289990d921e2c56f499993963d1c53243578c7a193c2a7872d003e00a44cc81cf22e626740d1835713612676529879114c92666364898b927225b65428783151524e64b68a00926b24d44a98923127a1c8c1ab878712721b244ac496f82d605b44b748fd8c9600943138b2291eb23f40b69097010223d247ec8fd12de02041308e9c930f425c8d2849f233d25fe106860b12fd23ae4c3825104b623aa4c3c977049e24024c1c9771a5629ca4bfc4ad297925ee4bd83b3076224f24bdc935076a28f24bac01700520a1413f837906ee1cac0c9496d8f0e28124b5c967240e0b1c90c4967859a0b2c900496392a629341db8a8490730d3441c4357876236921aac443056e0c641078425080a0d541ab8091017e033c016495d8a2255924abc4d729ad25264a490a723b207b48b54949929242640f3919a929307840ef90d0928b1d942f2884a9283184c329492788921ffa490c6030a32141a48dcf430fc5244622480f704852426224880e920b03b48b048e981e200623eac41f0be650343ea93188e974cb480a84908e931d2c3a4811091833fd400a93548fab52ac39288a8859f0b3c3b84313a69e1f543344091856e0c4c9ad809105d122f630894c690bf184c42c48178c2a1de2407c6130ffe006412345598bce05bc2ac4803834a41323eac8830fe51eee3dd87bd8f061e2c6c547bb9b5e1e446c647978c2204123a2c389070a4a02393c2b912251c96050804d00311b9699686db87ce08b2367d01b0d9b1e543c78d8a8d931d0c3de46c580ba200a354c075273d1a563b4844d26a5197e2a085fd0ae5194e2f885310c5519463008f2d0c49192609a94328c871ab405184b280330064928438780320e1a0dbc019036d18ee00c93bc8c6700647cb462f80322cd230ec0191a89174e00c8f48839300640e445c380323e0a2a8c0191d2913ee00c8f2089af006479a44b180323ca2153c019054d124600c880e86a7006436741cb8032072a17ec01927150bce00c82f282430064a0e41118032194a016c0190059022634380610cba00d408894d1024202241d994f30359048632e947882231a1c32e862e8017495c25884d109b2171c25a811b0586548c4188567001622041a893b100b601b40378069241a48d488b917f238209148a0827d0072054c04e811101721eec031879705ee0bf476e899c8017495c26884d700163fcc09080192a46159492b84af0962134426c85c70b9a20c433e827f101649cc1a983510ca64ec42488075048a051c5418ae9166e2c6c59e81a52386427c25191c4824348d491c8703246d002e00c95230aca495c25784d109ae13642e684b50a9e046c161883106ba19f413f84fb0eae48d488b9239216a48f491f83530062048432f87150ca61a04347869524764834354827d00161c9227dc01924ae12bc418867d04fe1a4c329872728a912ee0aa81f90b0e41f403c9441088a061c239847587824eda239c56703f2539a238c06f0b46501c31a93f8877f561c27a848886cb159c9da435b80961222190c3210d761ae46df43219cba1af46e2431180da52da17cc1e118062ef40d58c0a85830184a4a4199827a51fa0b8c6d90daa38ea0a4c15926a604c61f39318820f0fe41f5837681ff006406193a481b7036c8de90b103be45ea06dd167212a077485040d98ba6154205ecbb717ae09445ce40958ba645d48c4836522f5024600c8677012100be00a9458803300641ad402b877e5292013c2b702e10086441886a8033169406d80190c6627fa00cc13101b611cc015801908e2008401780270c52189c2e1819926a20ff41f780650b3e544405e875d0ec20de40cb9319012a2afc17c8787102d025609880db004200bc01386290c4e4d441f78019005606642cf84730b8611c4a8880bd0eba0ff4032876106f2065c98c814912f5009e010813101b6009c04a8941120a09544da409581b6008401384bb0be622fc098896b11821e1c1904027804222fc09880db005e025400c80270c2603849a885ef0be217cc42f810701b254440a484750c7500860988021004e0b0436485ef0be218a42f984fb01fe23a43ea850d164d0b060988021004e189c30980ff09f5076615b83390631066604a83110c3905c6224950682630d6c0ec80950b3e05c407081990582041c09885f10c52217c31d86430f0e255c13187448c7718ec2398263129214348d2463b8e8a18ec8c0464392ba05ac5624475954a11cc23a8745246a18ee3c388bc88eb11cc10c850d225104c6160810703b202540b880e10c2654dc10884730d924d441fb87ff1ed6414c0988f310432266436e896c858305c4309821103b2167c01580190be6232c9a883f70ffe04c609a81310d8906660b886130422167c06d86490c7600ac00c847112822a2416085f32ad6232c9a88a11019629c40cc86cd0d7e40da160c59f01b629dc309821108e6041c4bd816b058206642f88f6b26a10b062398471233d05c62cf859901b600ac01081d102e2250453e8a77136a06941608107097624444bd42c181b605c44a0859914fa26d40d2802b004207442cf86490c76006423885f32ad6232c50880cb14e2066436691e50d7e2a220b8c2c10b3e036c25d85f30056) (ReplayFast.packedGroup 6 0x4954092800e80730a6c90e8fc71f925844007803905860b3489094fd09c2050431a9533188a4f2c2b0951d271100e6b08800f016e49348c5803f1f8e3f2444f88010dd20a7c17a89a10d321b9ca2a86370b062662005c29b243a462c7e38fc900ae19f4027829322420b0c01c952324ae158425a8663217e48fc005951d0d524524939810b013a472c01982750171198e102809700de48fa03dc6870d06483c929807b26691396a34920e85ef1c0c923429b816e047e387924c822b51a491f40b786be48fa031d23f00c642fc037914b24a64e9c37c924c80c748fc01a80b72466047c926869324de54648e5914905ee04540319120823f02dc919923f0e0a0a6c37c800f05ea047c92940b780c248fc05b924d09ca4e8c9ea9253112e4522272c035101a4eb4a9886632242231c00740b7a47e02dca8c9148816f48fc349803524de472c05b83e58ec2489a17bc2f7247e1394331800f05360f94926429b80c2128414d86e90f5d0f961f2923e89cb0bdc0308fc71f92200440386e928be4e8c14f86c524a61a0424f924713365154a8e94e309ca14ca031c04305ee4c3404e8063100109e62a082788f5f00d432e87af1002021c19893f093431bb492945bb8bd212b42dd499d80224e7a4cdc0a309aa49da36dc245048616f436d49998916529c26e84d10ab6175a4c8c5d72a3a189c2d3497b83da2f4a4bbc01500220752342c0490d090c7620e9548817b02f44bb8c4b063a33724bbc24d04ae31a213fc27f05011a5630c869492eb0194705496f864a41da496c601125925b61319048877b10ec1de46438c1a504a26dc4db0c8525ae0328fce92d310bc7ea4967a02a3a2231dc4230c752596384932a92b31064770493d8c063db2153c3c1054d10de21b9074925b097458e48e98c324dc21f0c3c507c11dee30a87490ef91a2e220831a8c4351ec47494d68c3f186c36786210c3e176c2ef8da1279a178463a85ab0b5216b44178b41288a22845f0868b19d22374170468b88820c6c6d381a50d1635fc3d186d101ce14149cc82388d17110418d8da7086227ac34587f50e5e1ea43bd86d101ce14120e7c42d1aad03f6480893d144a007c01484471252294c0e780fd125a26c24a9c3b1069a4182184c54d29a50a162ad858084ff18442d2827f15a60a1213fc017005209fc2d2859f0326254a142c975002e00a4142827f0b3e1d7c184437f86fe1d7c1bb49538eb61d4c1be494b8f22280249cc6d9105524d63098246859325ac88e896722220b248894929842224a2499c75b220524a63b4844d26b90466aa681188e8b0e2c3a2927e823324a408c844105021e0c3c78ad892530464220892915bd24be36e80ed1b8d24a6140878913f523d6300825d1ed123961298d2a823304641f784648233239408c84650836107c1b8828111e9046604d8283003e00a4142892907924c8c20d89331416101410889691342073c08c4929943a0a043c78a1891eb00a400b819104fe25944ef892f13f605a447a9179059245d2472c00126ba0dc420d828111ca107c4fd88f591ea09943c7899091eb1e3c4a948e5883e106c00b801f005225944ef8a0101360a041e783c513f6064449789e30f0a05a4502831b03aa27dc0d3916485031694140892e8e8f07ac8484281803e1694140859f002e00a40cb85990e8e0754a55863d0c9e1cb450089f313be27dc4cd816d0e4606948b947478502167c2cc955f083a28044f989df13ee39b44ea435792f62802140c5a50e8e0d5c2cf893d150a28f431e80170052193c3968197050229ca1abc7910e8e025448b88e50b3e0d5a247c6d5230d0d5e3a380290b4a005c0c88a4d12a626440b48095122e2aec247894106ad23962d280170052167c0cb8d89091f2aac52685a512a618f400b848f157605b48be847b15311d1e04a85a50c96005c014864f004a1d1c472820f0be623d412b859f0b32065c2a6931907de1e4448b89cb1b12184ca6948f591ca1d1c04a8901147a2a14ab58a0d0d76167c2cc8a7313d229e2472c7470b4a239447a879112ed23d6131824d136226744b648e5950a098c4c84747812a1694472893d0b4a254c47a89290c221d1a494c5f30b32083c2d280170052193c2cf862b032e153447e892387de4c6247ac5a512a6248c1288929133a1d1e3c38958850305b470941cd848e11240804095812a04240e68611131507362f98599041e169400b80290c9e167c31581971196153498c83ef084a4f2c2eb40958b4a02540e68281133224f2140c26d04c225da0e6c59f0b4a267449a874712de24e40e64095812a1694a1281090052169400b81910c8a18f400f864f0b3e1664396893527120a04049874712de23d48c4872314811d1e3a38a72926b169449a894a812b1694a1286c90b3e18f4327872d0129257e325864512bd02560148017032209fc49789df07a202524cec01f0052184c73f499984ce248a4afc77d13321de2475c10911d626c4133895e930728340848017004a25dc06b88eb015e44724bdc783140924763c1891c92c7039c7df474795761e1c56043ad8e6620e2140c1db149a258c54289cb122e2b24203842d1ee24ca44298f32839b153c0ed8a3d12ee2a144c185e70e461f9c441934f14f20734529897b069a3bda0e6c281050a11140e687470759266622586e686af24d401480170322)) (q (ReplayFast.packedGroup 6 0x25141aa437388de1ccc2bd43578fe61e9c1604355911a0b021a9c76508d611bc23685e9109a219c35c84cc862b251443a42fd88d611bc23685e9109a219cabc42f78c0e0b0444a87f91ee215a4106846b08de0a9c3b283df157a2a1c3348557049a058caa2899285e7552c44c42c188de06942b942ad9456401c41c42a788da11bc425429f80ea234a14dccb30f0632d2024c0ff29ba02aa021c04300910a663098129048d0a4e26f93408293083c0a485d6851f10941164287850e0a3c5d4816f18510a3e0b4816d196d0a1e64b8c0702d6394a00bc0170ef50a0e00b86208503005c392427f802e1d2213ac0171211092e00b880e846b005c1aa4201802e255a0e5c0170e95072600b87d481ff005c07f4019802e00620dbc017070d06b600b81b68333005c3f54187802e18ea0a9c0170ba504a600b81c8824b005c2e1411f802e154208cc01709f5045600b84d68223005c153410d802e124207ec01706a502de00b81ca812b005c17e4089802e0bca042c017022100b600b802c80cf019ca44407b844e08a41f380638b7a091a00bc063002e046446d835680c7252c4f34061884611fa01fc25727ad00a615a905e802f0d5c00b864b0c8a00a419d86e7099e28043c789fa805300a4327803f0c22257c3a0859f0a9a01843b480170c5209fc10788fc80c3184431585f304fd01260869114807f00fc38d8a7e8087242c08684c0807f1e543c78a84804b1d4c1bc4017802e280200fc5810bad005e0308043007e005c141801f004a1e443c7898b0e4e1da414084211252012413f95b50c3a510c07e4049925226c43b480170506007c012844b0c3a4d749b788eb01ce0122030c043007e005c141801f004a0d14030806313161da4225861d0129018e027803e80c3010c1a2803f129618f432586c7141a1aec4c189b1108e262a027c78f0571010e021841b0f1e0a0439340499e7e3d049ae4043807e1e0c3c782b90092118c2208a04807f245c01f804312021e3c489804987960a02021c791122d00fe48b803f0f22240201fc917007e106c2318441123900fe48b82810f1e244a01bc3b92b9e37a2005d5770d3e1de2001c00b249a000c9198037094242fc24e9247247e452c929803f2416092c027403f80c2489c01b80032466002c926849d248e48fc02484a1217e01bc021921d28d2050c90794af23164f9c40086e929f600fa030c00b249a000c9198037094242fc24e9247247e452c929820502ce013e37c921c8087002c08f40398e02003a01bc04f247e000c9198043217e00dc005924d116a517c0308039248d01860309121001649340019233008642fc01b88b326f623dc25a8063243a050429b4063916a517c45886e9247e000c9198043217e00dc005924d0d8a452444b931f24a61a84147920e80c3002c92680032466010c85f803711664dec47b84b5116a517c91f93bf1192491c8a4931f0d42483c030949b010d00e624a9149112e00e2027c0032466002c926865b0d4a48fc024c00b249a1a1c2724043a47e1394024800f00164934021920b09021c3c90e40498086482c005924d0e0a1c0c90e9247049648fa021c00b249a010c45980488087000c9198043001649349bd93ad11ee227c25a82c3009e1b2c007404f80164934001923300864eb444f937b0d7a23da024c0032466196c0d6403583f62302005c00b217e00d49058049247e01bc3499407012d00d63b09227247e000c9198043001642fc0379499296e1d748e5918b24aa07840a985530109002e1f2800b241608d491f400b822a483c0019233006e48fca4c91cb0eba079c1c2884524a9000e001800b296a4932005c00300aa002c01a9587001e1bb492984ed247d00d62b380028017000c2b395232416483c005951724aa013c85f8035247e542c25d880123961ba4a6d404fa41e000c2b395232416018c90e80552b0e003c0058201009e472ca6d880d275a0a1c890813d0131013e02a94a70c7a0554035804f0059002e0059226809f01543ce848d27c1002e0018203000601542b39587001e1e747e38fc905ee002c26884dd02b2264491f400b80aa159c1b2879d03260dcc27084dd0459000e91f800b244e02dc926918b1f8e000c90589752a46483c2b29255142a00fe93991ca8007002c913829b243a02dc926918b007e000c85f804b28ce495402791cb142a078490788450d42523a027d35524de050c34c924700731bdc92940038006002c91380b7249a51a490780390111000e00592270536487405b924d23163f1c3438683247e483c9298975030e4e1ca30830b2416472c2b790bf24ba4f9c02f81df02a60e0c001400b8536487405b924d001601ec91f400b9f8e002c907804f241625d491f404f809e1d7c92a404f8016483c8c5812910021f5c027923f26f252b49c395f92395002e8c5827d0016482c0928199217e018413a801300220144890875f24aa04a440088070dd2517c14f82c111920bd40848101229109d6005920b016e4934092865d231609d492a8f59025109d633c8565294d06668c5803f053648740259467055a08144408097033227b492a91492396016c8908129013a0c52092c00b241600e4027d0bf0096198a01cc0b7249a0a6414d921d00c2128c91f92470072004c0088051224a448402788010dd20a7c17a950d1125013e8c58129050e) (q (ReplayFast.packedGroup 6 0x18f443f855685fb19e432586050d3e00fc1ab86c505fa26042f981c90d4226ec1aa894685fb19e43258605007e0d5c235846f05fa0834363886710d6222c44186e70be6343ca4146e7807e11bc4b089c129551b1e34f846b08da55e217ec64b0c0a1d9c34f82fc8d8b00fc235846d155a264ca0b81c9015a2734263820d0c7a219a33cc64b0c0a1a7c23686c511221ea433c46c586ae17943258605007e11bc2b887330d4b264c43d8a668d3f0d5c34f85e50bce178c01f899315362ab4a0b80cb0a32246234fc50b0b32145c54a86c5153e1a942cc8a950c0a17cc4be85a50d3d1b162cc8517152a142c01f88bd29662a6c39785f30eca25f4105860309ad1a8601f835708d611bca41841f02c64f6435046a58ece18ac30985fb007e0d5c235846f0b4a1a7c32d9483083e058caaf86a18aae21fc445863d0ae2083439989ac8cb72584492820d0cb51a7e3b3803f06ae082c34f84d7066610ec1e2955f0e5e06743da469f8ece11ac237846d0416226426b88830e66155c0b5893a8d0f00fc1ab8925127605bc3b689368d071d9439784d68cc71b4439785c28c77067407182aa807f00fc31d85a5127d18ee01f859914f618ec4bc820b06ae179c0b5846b08de155c43f846d150e1d94301884c8c7b11bc23687670c0a213231dc357007e11ac23786630c7622342b485570bca2a1a31dc599007e29ec31e8a8d0c0a11bc1608573136606740d386130c7518f633183570b3200fc53d846b08de18f44d9947d033a2a1c2f2855710fe222c30185728cc717cc1ab803f02c605b46308a3e8c7b0d5c2cc803f14f60d545434357807e18f42cf83568cb7069419945c388de11b430184ff2b9615c226bc46f0b850d5e2d2894d0b320d5c5618abd0eca196c4c284d704162ad43648a5f034e180c199465b86ae107c2cf8ac30c8b22f4220875b08c5188631385f32906505c1078769099e266c2b1435786ae00fc310435786ae19140e486628c8b192c1ab864508de196c4df896111ba107c45089a92abe24ac4d681a708660eb441f85728cb7169432d46798daa13fa32dc3570cb6198e2cf89848cb7192c1ab865b0872191420f955f0b3e0b0452f87a70e6656ca32dc59f1299193e2f483328c9716643c18aca8c8b1664302860d131207244e143578b4a191410587670b32167c55a894d0c0a0d5c4df94ab033a135c19943578c0a10e41ab84ec8c8b00fc31ec59f14e918ee4778a548c431e0c54345d3887213b6126866889cb1d9c30283328043178c26380210aad04b621781a301ca04b2260c70124710cce23784c0847b535c44b88e8831703c404a8d88807f169401f833309da1e2c0c5823d1302167c272423d8be214c4a59859f047a265a272c4e5154515ee0d589eb0aa33abc2b944ed807e062c4a385310be252cc276433386661e444aa44ed8f16256a199c57b0be60ccc2a883910f2213b22bdc33307ca15460c585310f162ac2199c5f3031611b430886c90c56194c2cf859914ba142c5518aa7034e13241558f7d137508f62728ac2807f169411e890711ce145c3c5891f0d9223fc01f88f10c2611bc236844d14461dfc5df890f0da21cbc30181a709fe572c2bd403f8852241c28b846d04ae18ec305878b007e247c3fa86110aa108f63c5851f0b4a0ccc3108611215e16642e981d3047a096c136892a847b10a4322823d1256270c04083b5034e427ca3f91bc8ba726b412d85d28667147c2d286130c9e18f4199818b0f221b24325463d92b629ac54f95d1088a2b3c301863c8c9f0ccc2d2818b07061e44570864b8c2611ac3b4844d29ae51f40709103202a225c55685f10c5616244b38efb09a228a494b46458ba626da310c62104b627422b2c8650ac918f6237846d0aca218c9be888b0a023f842b9412da62204b2245d455273e18d4008848a8c77158447c462193a2174e216823c84eb109493480bf2632033c13a423d81ce08f22e1c2a72a69160ea3e89671df649da2b2c46b01021292276c955159613244e64409a9ee155a0c5c78b0a221e44570818b081218448578a67085a095c2b244c98c0e0b047578f70881316944aa418b8f2213b42c1846b13262a6c2f985210812170c2f18abd0ba6287c35e84c90f1602b40598ae104522464226818b0505174e30984250ba6072a204c5830f22264c2f984ed0c2612d454d852110e2207c4338621143e1af4204863b0dca038c9be846d0f16140c6bb8ae08c77287c365846b015a4cfc51a9537124e14dca19805125c118862f9842524d202fc98c80cf0496174e226878b15c1170e54d852108d611b426284c70d7a02b49348a1e8b07160c13185c30b06098c23687910ba61444a6b947d01c606744aa81bf0b422b2c1558abc8b07160c2e94609933a12222e9c78b0b3e2b0c2d284e512b5160e28884ed089a160a2e1c5a51255160e308877f0efa1a5c25a932d112e48d429b953702765234909870924711596236860b0ac228d422595b706361b4456584ff273227aa2b0c0ed047915463d48f012b6d13ee2f9842524d20a0498c44ed8f222732272c46b08de137e2f3816b0cb225b226bc5ed0bce2af2260c2a7111a15ca25dc6590f8512562b48556892327440e489968903182423686d511710f9630985f30c5508f6236860b273608f21c3c7a909fd0e1629484c686ab181c106846f08da) (ReplayFast.packedGroup 6 0xbde092947d0c9d00362d1800c835b1e4c4d9400d85ee17f41ef81ad001a23c4a78879304720b84481400d85ee17f41ef81ad0bf200344df900b0f2629d49ba80c1024a51f41b9400d85ee17f41ef81ad0bbe17f42fc846b08de11b4a78900b0f260b440068a3f0af626a2006c5df0bfa15bc235846f05e61c8c311855510fe222c2b9800d20ca415481e84e10c963cf408e8f16801b11ac4559025001a4e1c7ef400d88d600343af875d205e233c80b42d18bbe11ac16882f30e463ea44558fc485a311ac2378a3f2906058c2ab851d0f6d06b62fc89cd157a2464a7893212016293c50f854f14ce196c5438273065a0ec4168864f10a611340d68821106e25a451a465ba016176c2fc846b08de11b42bdd48326ea058c0608557024a147443f948126fa038c280454f8bb611ac237846d037a038c28e850110ea1ea42b488a70aae18940b1827329062a1a1efc2f70a9e2af41ef8918881311bc2bd43df84ba176c10685fd0cb60f7c2048f9f1145196e2ed85fd08de11b442588a50811153e10685fd0bf21d942ef8333035653c43b287930a12107c9ec948314be058c0e5450994ea0bcc51f42f7807e0bda179c76508d611bc23685e50e460bca204c51d0c49072e235846f08da176c204407380e6255401f878f12a101260db84450bee090c99681c50b8e03fc0248534836f03ccae34073839606940db896100e60674a3e8789132d06de03981cb0a9e06940db8795033a26cca3e85091519193e3c9878d15c118f62b289be836f06740d281b689cb04cc99d43dd887e018a0dbc46b099210fc7e8824328fa091c2de948326ea04cc11c826f06e606dc03a856724510dce55e8785158508e648c8785123d072e039854f07ba08e40e584c9094a13943c28abd0d4a23741b98a4e89cb1e3c57044c98f1e27321eec54f00e608e40e5846f0bfa15cc44887a907ba11bc2fe8573112a210426487930f1a2af44e68ae111ba18648579103149e231453344c98bfa26cc54387650bbe1e141998a8d047a3ec21eec27113662a1c3c28a8d1aee1392160c6bf099908ee0c594d68473072c11c879512f108e64b082390476265c30c846f0bfa15cc44a88411fd2531c4c989730e5e1d9426b83dd1072316c4b8423b8f0a264a11cc5df1325072e23785fd0ae622543f087f9041a132412c823b07be0ccc2ec85df1326096411d8435084e08e412c80e7150e520c0b181f1075e117c51a833b123101ce2a7803f131a2ae40398adb0396271c10684c90c0e06941608a81112a1fe431e891504aa039c11c463d883e00fc23f8aa915aa1d9432741cb807e186456a81cb0b4f1e445404535812a4d5a039c6050ece17dc01f8073138e083426481a5058210e41998a81112a4dd43fc866904aa24540658aa90bd22b52039c03f00e62b521b9c60508661ccc0d3837307660d345b54073807e01cc2d344818b8e01220c5c0f3031501ce01f85350bee4dd4a41882f0182245404a807311221ea424040738c0a00fc23785730ae206740d3872f2902298c03983c5075114d601f85f708d611b455485e90cc6245432d85130f0e2a049ba80ad098e219c31e85352055198e2f4803f0c0a3cac50d86bf0b4e17dc235846f08da4dd4a41843f015a02ec266809510ce03cc44589c10485196e01f85f70f0e2a042b394828397107c21f81ca8b4f1e1c540454f8a9e15bc2d3464b80de4fbc9fc45a7807e169a2b2c43f00c6520a284c785150d13b63c289cc89cb535c071846d0bfa1422252cc5b05c112464c9803f0f1e26321aac78f15b50bf607086d122061cbc237846d0c0615c444887a91efa142217bc2b9122900fe01f859905fa0bdc1aa8acf13120d5e45e844109290d5617b82fd0d3e00fc1ab846d06aa265c24885f3282e520c20f80ad02c60084558847f123e039c5a282ab14d606949ec895a804311ac237846d00410d5634f8355007d12563ad913285ef0bdc17e8599159e13941ab85e708d611bc24a84a489cb00fc1ab859902d605bc4a795ad148d129625282f70b3200fc17e8acf099e1b4434f887508da140c30580e329ae270a252c2f70b3200fc17e8acf1596133c368820b0d3e0d5c237846d128a21d427f42f785fa129430382f709ca13b40d2895a89db00fc17e84a505ee181c27281ab14d610ec0ce83570bce082c1e193d907d22b8434183a689cb0d5c2f3820b06661d9457042f78c0e0d5c2f3820b007e153c235846f117a1cbc2b884d7111a1d942b482f712aa155cad6816f149d129617e869f007e129434f803f06ae11b4454863b295512964e88355899e198c45e42fd807e0d5c235846f0ece192c30282fd0416179c31e887f06aa139426b85570aaa0674399816302de1c84a5589ad1a3e26a21aac64b0c0a1d9c1ab82fd0bce082c15387f10c7a1f8c01f8231087213b41aa8157128627ac6958a5b1066290a1aac2fd0872192c302876706ae179c10582a70fe213b431e887f10c6085c34f803f08d611bc25284e509ae155c03f819d03561cbc0b18687079e081a17ec64b0c0a1d9c33c82fd06aa159411885a50cb515964be803f08da258437388a91282224407188ed0f5224f21aac2fd0be219e432586050d3e00fc1ab846b08de0724a41882f02c60d544db88f10d42155c495856511090d5601f82fd0be2520c0b186790c960d5c235846f041a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4df401042398a3600fa115c2fd030506be006803f0bc211bc0d79162844b17fc01f42078d16288c4d941f7a712126c03a82fa83971424996403f807e27f20dec6d9086a56820ddc1290485005e13f8017102e112c45b41ad8182034401641759b12032c2fc900b02ea06ea0c2c6170a8617dc1078245265a1b9405b83f7298100360c2878900190616006803f0f062b52010c6d100410036006803f00e605e40c1878f158e1a2c540418395961a2c54341798f2200fc3ca8ad480e701cc570407b8a92071c0bd947280e700fc1aa402188da146c27f400d892201cc006807b02f200840c1832d037a1e4c5378527030a08344d9878504722a3439780e10da2170a0c2c5fd0eca0a9c26b88a50e5e189412e8238830700840bc803f0b4d00860108179037a00fc235846d29b202b40c1891515520e1401f88a1157211ac237886b110615543908723145a292a0c1c02129b222840bc81bd0eca060c0fb81bd0eca061428e85fd08de11b40d68207137506b6a4185bd08da159421f863b265906162fe94d9015a1d94235846f08da149c263886710d6222c42688830cbe08342aa819d0e421c8c2b28a2d1351060e2fe80ad08d611bc236890d1546149c2638867111621342b9820d033a18f2010c179037a1d94235846f08da058c0c0818503060a0c11581ad015a089416685fd00422a8c29384c710ce213410689bf094a0dca010c2cd0bfa107c22781bd0eca11ac2378557039621fc1ec83e311160b448b1865f08d606f4237855711121eb431193d90042297452283892b550b3601f8ab91552144c01042838306061401f82cd15021e1c56d82fd138e08343038282859b06140c18163037a17f41d882f308d611bc2ab887f1116458c39782398f261e144d99103151906b60c1818502c605e43b2803f045606b45548aa30bfa072c3c2820d15620b844dd422b807e24540fbc995047106b601f82b926ea16f40de876508de11b42fe8527035a07dc103c20d04ba3c320fbc4ed074506b621f81f9048d05e601f846b08de24645568ad50a4e17f42ee817902c6061455e8557004221fc2b480ad0166222c4528a1f0ae61894212819d04e609741168a8707ba27320bcc03f15aa17742fe852708d611b40bc94d9150e09cc31288a510d2131c0598a1f084a089a0bcc03f15aa17742fe852708d611bc23680ad098e219c434888b114a15cc312819d04e609745438565139901ee0068073007e01ec450938f0456570c1f483e7018602ec0bc81ad037a2ab42ee8ad4837b00fc2ef85e9155106b6056803f08d611bc23681ad15aa2aa44e38a1b0eca083430386bf109a219c26641ad815a11bc23685fd035a083450187650f2621344338332835b0d4c4e6417982f21424092824280f701cc0068207007e01ec2ec85a90b5e484499e828315a901ee01f846b08de01ec0b1818102ea06b44e68ad5157a14240de855729ae299c43f8ae111161ccc8b141ad80f605d40c0816308d611bc23682cd0aae21fc4428889111621b43d681f7015a03240d689bb0582268a0d6c0c9017602b401f8509024a52041a98333035a2aa20fbc18302ea06040b1803f07be271c52581bd05ee1c8c53181f712a62c2c54043df82ea060432f819d05ee1e4c3c289b3074726544e842f78a121b6a166c03f157226fc28494d706e501ee01f807b15722af44df82cd29b20bce3c98a74859b030c05d82cd06a501ee01f807b15aa2aa44e382f3018602ec0d682cd15010bce01f846b08de56741138a4b084a1c8c50d855527fa27220d6c03f08d611b405680c3017603240928a1b12221afc51984cd1982570203dc2f3035a27345568a8700f6030c05d82f680f711b4114822700f616f41f3819d265a038c28782aa835b17f423783532b3a0e8c4468573033a01ec0d643a388d611bc2b485550e461e4c51f4353818602ec0d6812528fa1e143c98a8c85e711ac237846d290653642de80ad018602ec06482cd139a268c4dd86bf099a219c44591630f0a1cbca6389d0859b04942b2420780e60034235846f041a181c1798353059a0f7c556848129b202b41038573111a21a444e4207a9b206740d58a6707460f0c09e82068903058c0e58767132a2b821efc00d00e60bcc55e42cd801a01cc1a9848105e6181c106846b059a287c21280c9044e2af454381630302097c1ef81ca8903176c2ee8aa2859b01cc006835305e6181c16688a3155a2a1c12f850f0c490b361a982f30c0e0834237846d109a12042358a8704be3eb4792952f1f424d041668fc0890311ac0618a8704be0f7e2448fac86a70bcc01f8ad485e7181c106803f08d611bc236876505e64cf40c1959d0f62176405680c3109a219c6aa83330f26286c1608aa8866711ac2368a0f058229ba179c7650c0e0834235846f08da0a0c90883b1109a0ccc20f887f03560f7c2ab82f302c6291411380ad06a50f7e20f93d914bd0a0e01f8ab905e6292a006c073007e17e400687a5105e032c99e822d1b12402c1f483e702ea06ec14189c715aa180c55c8a4b041a0bca141c3df035a0a0a0ddc22d07ce142412186e503761204092450981e614220dec1bd036e1426078802c8507273454382830c9d0f7e2fe81630ade11ac10683b1157a2a1c0e5825f1f5a3ed42048473040651d453343b1841a1e4c284400d801a01ca196c7931205) (ReplayFast.packedGroup 6 0x14c0904369895a03b41b441218f2a0482029c0530a771e542b040538c361e5428e853b00a6288cae2854e8ac31e243c78eb08a9f040c2a745559cea39cc23d8e708a9f450c07380e919ed152621093488a8f177c2f08cb28a8717842ed8cac8a7b48a4296d237094242d20b2c16516262be40b48b628a4f548cac382f08a2717fc4ae44ef884a4c62276c6af09af029c25944cd83fe1dfa263c6c30d82021225bc4f1096e13d2236c6350e5902ae2df80aa85c3151c38f428f817e11b2139c26f04ba03e63c78bca80a703e4029868b0921014e02980f904ba06fe345819b8f121e3c69f41218f1e2dea07cc0530b3a2cba029c2110c2e57440cd84252642048422482b7265a091c07c80b7019e404c113828f00a617041788405297647fa090c19b084a06fc21f827308c6048417084918f121e3c5cc4273837e10fc42d819b084a09bc231812105c209ae3c4878f1891048630b843f048e071c80a8211202604847aa937529b21704a4e41bf8b3a06fc13582710f1a288c580426b8f12288c5be41bf8b3a09cc13787891446309a0cdc491033606fc135827304d21e2465a426b8922066c0df826b28422c32135c491033606fc135878916f9124642d868b0922131c13284c98f122c02263c78916311246134826f0f122ed2240c01d0022065a097c1ed025d11be07389ee88db033c016446b8e72047a169c0b30d7a0b4a227c6d9288d102638c815d0a990f76a25917a87631b644ae429d81ce0a721d1c41d0ba9002e0058da686e718e49c243538bca17a4764400b86a61694005436d8bd21ae4095c52902550d56a4595ce86a7013c59e43058d721aec6f2429d8cc21f3c4b1400b8016369a13ac7c90f960c143f283d70771002e3c8800a847317cc13a400d801a1e820fbc00d0f3504b6006873480172f7411c800b1b0d04068c781d080170b441a981f700162cf4080812d0f0636a2096c61127a6133c08f88bd215e33942cf83810ee62cf4130812d299239f475c860b08620f62096cb3d04c204b41d88ded1b92182c1ee412d967a02043ab826108321f7c19b86c3075e1d544b2809903e642ac0d18e84820317c4130861311520db407195470c56142c2f687830cc237ca005c35303ee0b4459e82610202002c081810502e20d54073812d078a453c14e87f10fca1cec0f081ed2276423c0179354853b14f493a8e3a825b074c89d81a30f063a32005cb3d04c204042f88611099e22f485783810d2e07fcaad948d0d621abc005821f0fc61fa499487cd08de0dca005c103215e2cf405680af015613dc672800b1b6e37240968dda801742bc2208769083a0bc400580991062015c03e829d0c5d0dce67e8d2906560e8a080c5f1167a22a4a558c5b06da01c42cf8101020a05c40ca8013230e024c143808121790d4e1b98b3d03ee09842f682d1089e0d4c698846b0c2222f4857872f1d0210c40d1851f01ce0ab4330840886a70d4c59e444f85a22cf445494ab18b6167caa3844f016202bc6f24373967a07dc13082d108da120423580b106aa1e0c1b944819b3618448578b3d04c240b405887e30fd24ca43e6846f19fa0cac240446f8c1611ba240c7dd19f911be7b493d71c1d11b659e81f705a2184c21f88a92956316c2cf844f016211ac85794e0889f0654130844f0d96037488e910902d20c82227c41d2abe25dca11844e88d71e0c767444f832a036488440438086242a204cde502f2396a1f1c16902d6397a1efc5e50e461dc20fbc2d1167a1e0c6688611117a42bc3978ca303ee330c2f88cb901020db462c825507be323c3058f3907c60cc4640436d8c2242bc45e84cf115252ac0388efb296628a43ad809a83ef18448578ca3099e1b441b68c5904aa182c07381f725710db662d859f1932332420983b302da0d34391836d26d23c2a1f1d0af02f2328c0c18c9887bf42bc651812d19710f7621881a307b305aca1643b18e7a02bc19887e90f9a0e8e0408ff8870b4c6c10f435384c217b481680b10d723c9a11cc3531b0e0b44a0b80ad0472107c59e8385087a0e8c232831f2abe09543c193011d190e8e11c8354870b08e459e835504aa040c082817113490dce76785291c763b3c19585e90d7204aa1aac7831a7504b61958255010214b4096412b81ca04ac3e487cb265221a4aa88f6886a70b441a986130892091c42f81c90be61e0c1f28eab0ed20e6c29b814902aa13549a3435385a2072430987831d561134a3e94d70d9240543ec43338bda28aa196c3b71ad90bf6217883885e71e3c3ca8ea885a30a9c15c8b3c859b1e3c69c42a78f1e369a14cc4412b210a0e3c4878f1db509fe0d1865084735514a0b85f3041e1da430884cf117a52cc4cd862129d6175a115c76d28060ef2112c5f3281a4c6402680a1888a0a6405087fe840f182c36c80ed24ea07de9cc895c83071e7c9eb4179866e01ce1e593c6807f047c07040218d3a07da006c03f001a1e24039400d801a00fc0108253099200fc006802104d6094c1038623220603840bc86d10e5e170c56541798f1e00fa010c03f0f1201cc0bc80210d160c6c1038427089608e42b08a26804300fc3c78179030605e401f878f004106be19d8370804300fc28d822b044a003401f85e1035e189439788a3004213ba115c22b044a003401f85e114f626cc11c84090c4a295445187a30043)) (q (ReplayFast.packedGroup 6 0x2f843c88c1d0bd21ae436486c515e619a45e08583174e3d14816466995e614a43648c110cd256e436884ad2572182c0738b528d8b1e443648c1d0bd21d943628bc1089a288c2c1953718422e9c5fb87ff0b3e082c0718c1f095a180c13cc27907611b163c88c1d0cd208343648c110bd21d94ae28c21095a182c4f587f1109615042cf8c1e8d0706ac8e3458381c2288c2f985828cd3081c5fb46638e8223ca323c61d184e1e44624461d8f06172e3c58c248b07186422687690b0515d63ca86828ad7331435d8c7c8a1f00dc287454b87660daa292c5fd0505143e3c78d9e86d70dac51544478ed2113430c878d28fa4054a6b8efb12ee187405280e0880f069c0d28d1087b751f40db94d7038a03fc334850887ab1d0c3c08b050d360d3c10884470ed24d0a1dcc51b0ca10e3601b863c825304a43f140378f2a00da168c3b7080e1162141c51b126108d63c78cb2806f00dc366412f8fc6222c333412991164d2a01bc129006e12942ea4037825200dc132826f0f121e3c38f8b1729ae3fa44d78b09071900de094843f0bba0da411a91030e5e14943c7828305a217f431288a3114a222c3f288691fd20ee401b8b17194a321405981a70d7a1f2201bc5dd0bfa189445387cd114a1f94451883714121c945a78dcb0cae00dc81880b1034e0c7c1e983d5025d0ee67f485dd135e316ca6b8725071b038c3318c9085a3002c6f88ccf135e138c71c42838f1e1494881872f0bba186c58482d10bfa189445188a5114e20dc44587e510d21f347f48b411afe069c2ba8c750b6a0ee481880b109960f4c1ea8709025f04bc1c6423582520da414185fd0a1e1e243c7871f1262316c7374129825217542ee8369046a0b340c285fd034a0964292878f0c4a1944451843126fa39ec3d186d1095a13fa11ac23504b20b4a11ac23505a71e3c67442358bba0da430085250f1e0a9c0d286250ca2228c45283db07a610d42189329103208d443d8dcb1c220b4c0b08b70846b1104323823510922dc211ac4410c8e29640718769046a21245ac4161883e5522094c5d50bba0da40b08129059a17f40c2854b0a4a1e3c3128cb30ad637522a5c3690baa058409482cd0ed2177430081a50a4a1e3c3288cb3086a10c44988e1d1cf6393c2e590ae859b1e3c75441618f1e1e82094c16106d20b342fe85dd02521ba43c786c482530b3428781a50bfa11042ee86250ca222941e9843508621f943c78129077228243928b4f1b720cec32b4129994a1e8c368812882c3186c2a588d502c1152e1b482cd0bfa17747a782990e4e1ba43c78d0b0a963172393c5fd0bba069428786510c4a10d4218878f194a1c9c0bc8e10859b11043a582cd0f1e333c4f08df0859b0b34005874b0bba0cf47a786570eda522c3bd476d8c024f5c3b6477b8f1e1dea1b5c16906d51ed620d955e8a6b11043a1955f078a1ed2094c5fd0bba12b4287862511464df427f410d834e06946864095834e1ccc9a54049836e0124078810d0a6a02541f480c301fe04a4ab946c58d8a33d23e4d06909951ede3918ed08f5f05ac73147a184ca096462e479f8fee238c0d8478d884a03243c642fd834e0bf23cdc78f1ba91e4e0d381a5163d0f8e1f18c9902da33223c6d47d29ae25dc0448226820f0b5c083477b999e28ac733445f887e03244c7833d29b216f422f90152766091a3b6c78f1d151d2e132825918b11d2607b92d512211d16345863d8f1218f239eca2302e50da61b495c50ba91bb630d87890dd91ce623d957e8e6b058cac6472d8f12335237cc2590df11c9e45188a526521f949eb8a2b1c8d1c965158a091b89198e6528c850a4a10bc2ff84ad0db2198a390c325056a10d425686d92b2d1c6e38d871f8f1e335238dc78518e91c661298bb28e0b2e6c5e58bbd2b2a2f1a37cc6011df11bde3c4878f1c811bb60278df88c7b1e3c76943698c7a0da2374c50f2861153e28e854e8dcf1db40ca46e5883a0cf499d46db8282490a363c3a707d2118a362ca0918b91a9635284b28d831a6c7a846b38d721af45f846b18d721af467a46a58d661012325c6d51a01153e12e854e85a70cc416945bb8eca16ea2b2c72f0e8910ce385856488231094325412188220482014c32500510eb621983ac8d43014c005429988360a621d6c1a7075903660ed80d88d3f178456e469d849a3b9233cc24d284d16de28785151d1d0da628d879506d202ac2db8e1717ee33dc2ee86790e9a3824218827e86d31e541b446158bfe18921b4c53b0b6e02ac30a8741030a0da434146878f1e3872341c78f1d3d19e63c48e1e8bef05ac72545b78b6e097c13885f70c2f1e445e545f78b6e09c43c68793144631222dbc0ab285609640c2c78f1a4102de2fb8617030a030c37240ab944614ea03dc61700f602ac06180bb0a1202dc12242f78eca1c8c1d9834d02da16da055c61700f619a417b80b70a1202aa334c4230312089a331c2b5064a20aa32dc6b91bf102ae99683f301561b92236c46d0ec518ee20e863b05d108d619b882d054a08d210dc5e10435193e2de946c8c9750a4147405380a618f634585d48c770fcc23246238c362e0a310c0e9086d17563c794448b87079c84945af8c6a53922d4c6390b4f1904353457ba85e159498186f92611159637987052609158610988088a9f18043f788f482430d340b48df480a7) (ReplayFast.packedGroup 6 0x3769cc8d36816703b41d840b181ba2f7c059812b016103f63c18afe8163166405840e981d2039c5dd40b18b3e02c461a8783016230cc61a8af7186e22f41ab8bab049e2f1414c8c09032a1c8c0b786c5108e551c04d86cb17d21d5435d91b88163167c07e82750f06316c0e4800b0c0a1d9c57f8c3b176630342a0820b016218b4993427581fa09d413cc7830a1909d607e8783083e557c0058aff1796305c36a80e71b8d03f607e81c918b609e42f486b904ea2c0461e8bb50e0a303a13ac613087e4054a5581c9117a0e6c40d86c52a8e211c3658275224e1d5c387912e84f3072462d81950c2610fc80a94ab11522bfc61d8c491766303429485e3099e42bc1cd80b102de3bec40d932722161fa4514886d11b609e207ec00b08560c5427d850d0c2222f485793d30532150435c838101fa1c845cd8ba50dc2083430380e70b7610c43fc823e81fb065457d81650d6603f48b747218bc6093c5de870581621c8c3b887ab264d1b865cd81ab17491ace0ca8afb15de05948b787230ce645ca215d41706ae1c9c0568b01189230f429487650bd21ae4215450d95fe2f2c1278bb289f72f1c57c824f17590ca65748b9d049e2eda18acb01176a093c5e6412b97be166409542f9846647d2095c12b0f062f8213cc6b319f104ae059812b11aa2f8a095c0b317be037409581c90c2622a4a5580f118b62f6c2cf819527ba1b2c39290af12ee037c5ce86b3065244aa095c0b317be03740958c3717d222f41ab82990d9630d42cf955b175630240ca86bb186605bc8d4412b97c6055c26788bd06ae0a6436586d10b3e556c0ca812b041a0be43b285e904f2142c35983150652143427d842b17d9143661c8cf9287a143227dc5e90eca5654605842b8a8225fa194c21923510c565d78bad0c0614342a084ad062909e6308859f06ae09e217ccbb317e230ec60685110d66550a13cc8bd053242bc1c087530eb6065429086b3259a47d498591b106ce0be211cc7a70af104ae3828bb8816702cc60e8791186902ce5ef80dd01660ca409582390c8e2bcc29494d728fa288c27d859f00162e9c6128c1f041617ac05887650d7215042568603297908e60958bdf01ba02cc1948239184e1e0c6124239aad62e9c2f5820b2a6e2fdca6b8a2301c6167c6108c25183e180c256876504f104ae06e8bdf016604ac19486e108561e2c11c442b8652535ca3e84fb0f2210aa370c2f50c8e1b16309947d089a1b2451194e0825702cc5ef80dd0652191c5ef953704221da4a6b947d089a1b2451180f301c2440c1cd873f02b64d0c095879117fd04ae881872f28fa0674a6b80e30d8a1b84443883d0f221ea40958c408dc31e4460646c58f22305a11cc72104723002341c6032b7d10ae5d9826715fd0ca6194842b0d06309c3c1878c8d070ca41cb85cb8be61b82215c3290f221e32194c3290856307435c85e90eca14445e0860b095a167c60f820d02ae166423d946b184110ae3c88329984a55ac5e58251176502ce5ef80dd0b960ca421587590c8e2f945798331183a02cc35c86cb29ae51f403886c517ee211c89393eb07350ca65ef85cb2a6e0374215877b183a2f945fb83290d061e0c6134683aa6e2fdc15a94d7089a038c25685110db22efc3a187411822308421786828ef72f7c2e580dd0eb31e44215c42b184a2bfc1338bb30eb2160e36485828e432c041338bb4885730d4612953717e22ffc197842b056a1c843acc78b18911c86a9b8bff1446535c62080e30c0612b428889388dc314dca5945cb8b961b843c88c1c8dc32f7c2e587590e422fdc5e086b30d96191cadc85990d921b846108c1103a65154a2b47598f22172a390c61d0bd21acc3c88be5184e105c390877b174d1c863ac8bc08b9730d406e8bdf0b961c8461286cb18922ffc3598611089611543be875b10164b1a390c72118691e366128bcb04b62bfa390c78d0f3e1c843c58be486530ca41928be48f3f1e2c5e0478d8f1a2fcc3b68bcc8f1b30945f88bcb04a22ecc3acc5f32966142c3ac450d8c0612b428684fe8ef702d499f881d10a233e2390c60d0a221c823b6c5110eb3182c390474b982e1ccc620472783920d5c5e6472597e631246078bb52b2a30f238fd3ab17a91ba63cf89ea8ab31c8c2ac42bd87d60af4789432b8656515236dc42318c205ec07f822c8d8b2f9466c8af28d07180c4154669923634aa322c5eb0d7a19a22c7c58f0dfa36c22c7d21b0e1e492a233d52f05e10cae354832a870b2e9c60f816f18090cae34c9469062d04ae30183b081bb2f7c5ed846702561b2c5f086b90f060cac06e841f03920d5c5e685992abe310c0e986831831037606e911d04eb09d405980b1173d0cae195838517e630042718325176a30c490c94170a421b6a1c2c35717a22f3c2718b9c865710f419d809b24321c3c9248759177e4dfa13acae5016a2baa095cbdb17c217a42c786b90f0609d4a0b81c906ae02b4aa3812b179909d613a95470c8a2f346008b01176a22a419585290162038c1c24645883a191213ac6b90bd2551c13a812b160202c45da427588822ba4362827517391b165d0902d0d921a2c3f18bf51dfa2fea095cc0116020cac095458f97c223542c78783186d163e46a8b09063a2f843c18c01040e2f3213ac0e5065602c413a858e8cd3282405a87e910da33e2233c64708ce))) (q (q (ReplayFast.packedGroup 6 0x5fe1aa8e58822b10a468a40f78cb637aa013c6cd004e0d74aa383c8804f009c1ae83c901ee0b4c08a853b11ba57143c78427023f1e5416686f71d49045607b842306ba564c1e440f7804e0d741e4811502fe109c29d95c50f2a1e3c11a8dd50a8e0b3428d844b1e5e18040d286f71d4a1894328872b114a10c43f28e7b01ee0f043a187a302c61d8c336811e82ff106cac9411584fe0a640cd4111a07e025a039cccf13d63292029d3170dc500fe2fc848d030d009e039835d07921214013844902f214ec3b48f6304220adc2108f0f007e04440298115031e080208ac44904220adc2108f0f02f214ec3b4861901c212c48818f630d860a343ab854d0cfe13ac178407386ba0f24039850f08922f2421340fb8cc21a7a039c35d079201cc42385d480e701cc2fa872b06ba0f24224861b0cae14ec1e380e11e5e047c0c7848329ae04542a2817e80e70d741e480fb00e626bc29d40fb890a0d741e4831901f60464366835d07920c64224841b0796118418680e10bfe086a242cc5b07190c6618c835d079211245e4421b8e36177c248826b0dda02bc28e821a871b143c2134319a9ae14ea0c7c5f5090a063c9c0856d12ee171201fc729007d0afe3ae837c84df07842e1421d857e0c6207bc4150bc20872048c78f18e9009e07b844904220ce415b8421004e0334787809080f31f1c151402180f20082069c0ab079209bc14c80d304d509c60a9822684df109c069c0d304b209bc3b8829904ca1e1462f426f81a60a641c68259105e09ba069c27104b2186c59780d3006e346a1e4c72d04d60a641e447458c7218d43a740e981d22bb2396c3c90836557c05583c90cce06fc14c850f03361cb4417871b034a10d42f083b88e5b0a642b781d30336124407281a5020a040c36c913a879306fc33380ab084e09fc21a879504fe06941e4854707710f2613f88dd079118f63c78ea4884f1e54a1543c9a72a0ee213fc795030906fe13f81bf0f1e1e2414c8eda86d320bc00541bf837e12d421341bf84fe06fc1b483c904a6569c22084c98c7a53c438d43c986d206fc13f866709921e24ad384410792026c19e878f12de37e2264c74500a61804a78868b09223da437687f10fca573c38d4369837e09fc1b482590d1609aa1b4c27f037e0da426445df8f1e1e2476c43698cce0da4417868b0c0249d499486231146145431285df0bc21cb23c6c96f1909132613f84c90ccd1e06191944689931a2c3c0825904ba13223c0c68b00a612444b786ec837f09fc05581be84d32ca41348c5c84df1e3c13747719796099462e426f979609bc594414b82962c3c0a7427f81561e54166827f084f16741b4427f8f1e1e5429d874d0636061473d84270b2e4e543b88cb320ce094c28d827e8ee314ec3ca831b0b2e4e543c784270e9a39ec0c287710a3609fc833477180c21dc23bec25304691dc659794f116591c9e06682ec8d6706ac328452b8a561892333c6b30ccd1bde0d285db04b2180428d86251146222c32f46b38d660a6437b46b38f2a1a1a069c06101a5199e3c78e048cc321e4ae7444f864a113a289c6672b96144a055c0ab0c671e3c6b8445b8f1e3032223c79503171e3c727417d8f121e3c73740498092062c0be82431fea051a094c5e104d204a21edc78f19350f568079480804300849e48780815702ac22394cb0d9904a629786608157111c3ca86b301561084a3e94d701e2113430c90150422288c1ea89770c663e2c77140ab853250ac14c8619089a1da430d80ab07b6143c16681290bea0f1c07091031f36259a094c235278a186c1e38f7f025102ae14c80aa825317f411a878f1cf63a940d3812908b51ace77f844798b614ea1edc3db088d18563c88b668b7716ec43989208b77147430a4367982a311c3998c3e852f46541b1836724c20a5c95b44f99a264daa0bbc42d02ed0f1e7f48172814b08443b4844d01c2440ca6b80a528f90b3e1a6842f081e13e211fc43516fd07fe6d590031ade1c9c11f836f0d9e0cf419d80e10ef61acc88181ff095e13d42ec94d701c620bc18f87711b56353c07086d118e6082c7f482cf085e35f211fc6cf06761c9c417833d063e08fc7358edf24f631cc71e8dab20ae17b43c18df71a7a03b4167423f8d9e0cec19e831f0b76370c7018d09086a03b430583c70d1620a473287f702de08fc722819d0a6916ee6d5831f0d9e0cf4393882f0ee231cc2f6927b06761b646738d4f0b7610d4167477ba91a18d49b542cf8d760ad4a2382cf10451dc6367833b1abd0b3e209876511a20b3a1e3c0ed089d0e9e1e383a707d211fa0bbc25702ed02de0c580b68e4f1c9c813475987d2530a3aad0d5244607a48ce47278eaa1c9c1b786b30d9e0cf46f386cb1a9e3674288912d016a2c2c639475592661c9a1b7c13b29ad0296052836e8ea704dca6b47278d9e0cf419d8d4f1b3a339c3b68d5e8e4b004c00887fc8e43004ca9f47058c6a5152370c15528211b1604a888f03611ace09994d68cf310c433c4467a682119a316c63511b23c7204ac605012916ee0768d5e8b7316e40f781e5215916e686b81e323b913ee20a95a4837711140dd442ba41252e49024073867601ca1d8c5ab0ae50c5628b850684eb16e427f416f81da1b6469b9377288d04ae25687670bd6082c0b785410d06212c3f1887f10ea4c9c28284bf0aad) (ReplayFast.packedGroup 6 0x199c0bf892d099103e614c80d38c66013e02785d48157119c3114073a7ee1d42027c6cd00e63fa4252802b0c3602ac07d86a101f2013c2978be101a631d207dc07301563fa4252868b0056186c00585fd01f214bc02780fb01a6013c2528c7481f714bc5d980fb17e103e6015878f162e2bfc08f8b70815701cc01583cf26ca50e2039c12f00e6265413980ab0d1600ac005812f0c36013c674852f1afe06ac218861f0ca102ae43d8073825e00ac30d8073009e09a2039c07300561074aa983370d4202ac7a78259055902ae039861b025e02ac0278c74815700ac350812f0c36013c674852f0bc204a42d18da080e704bc345802b0c36002c0b9817d030a013c0558bb300e63172055c61b009e14bc07c80d301562fc20c2c441078a1e8c3a194912abe0c2c992417d8056186c0b9868b001604bc297804f02fa31d407c80d317fe05fc5f8417d825e186c027852f02e600ac345800b079a034c207417380561a2c00585fd025e186c297804f030a062c29785a326da05cc0be8ca4830b14bc2fe85a3030a062e62e80fb19e906169b687a30da205cc07385bb197905ce2978129015637ba097c78f00562d02094c5fd28622392069c5fd126102ae073812881235154aad864108d900ae2ea80910d1600ac15340918056186c0b982f32b8a02440df844681231e5430d802b05e61cf413f81730e9a0c6404884270df2165c31e40918122186c0b9802b05e65714343831b07ce1cf413f85a30c7a11fc11a825f0cd1024601582f30b3a0e32015c02b0ba900de21e833b2a92026c1f583c50e9100ae04880ab089600ac19d86570c6500ae3ca8091006e034c2d18795012200dc01580d3846a109c0c5826506a900ae01b8091015626bc3ca85430f1e17f42b7827f0316097c28d862511464ca49a68743005606740c24091806e02ac04880d3025e1e3c4d7833b06ba15bc0e081af078a1e8c3a186e51dce13e40ce802f28960d743c785e10bfa2f84498836b0e0e1c4c14b41af815626bc01b809101a61e3c0e085fd01f206bc2f08431078506be1418c1681f303e408f8d1482fb10c4359412f81a602442fe8283084d034e05581af0f1e1e5405589af012217842fe827f04a6146c2d189ab1d49024601b809080e706942b78ca500e610c43f987a7076232f2055c12f0156034c0be8037025e1c6c055852504d504be09780ab006e3fa4227866701a60f6c22d83070bc209d40d284350771113e09786cd01563fa401b8f4f0bfa0f343c781c10506103e07c8bf112de2ffa1e6cfe91e9e1e3c0e08c910f1a31720c7c431031d047e132811e878706ac1dc412f825e02ac0698632860f1e3c685427584ca120a097c0ab006e04bc13a82ad855a1e3c70842ad8f1e32445ff81c1023d096612c878f18ea2f8408fc5e1023d09d609780ab006e09d212cc78f182e329412c8d1484eb1e3c63a85e117c21a7467441c189621c643b8412f8d9a11043b480ab006e15bc584861922060384a3e8ee30e5e06743578967025e1e3c6b0412f8f1e35fc3c785d9085e070463a812f055a30ec5f885f509c630d20e0cc7504ca2f82055c5d50d9a02ac18393d907d20f0c22081c081571b3422095a70f1e00dc1b8833d04ea199c0558d0b19363714129896e84eb1b343c7803704ea0f346488e1119fe094c78f85a31c690f361b8833d0f1e00dc1e68d5112de33a21e6c78f18ea094c67442758d9a0dc419e831f0f1e00dc07085a30da2146c6b08c751aa235fc6d0820b04e90e9e1f49408825f04bc69540b381664e6411f4303895a0aaa13ac34d0a820ad421785fd074e197c8b1838b0606208c414840f10de09d21d3c88d1122103c3d4827486331e5429542358f2a08d212fc25f0ef909662f0869c84870e1411c85f684774e7c9ee8075048508e60b4816d195905be11c8876823f069c2a540dd8a821562064c075028900de30d80c9006e20bc0b9842701ba08ec13f81a504b21e540c240dd819200dc41784270c3605cc28780d30ade037413f878f023d0376a3e8fe91b1225dca1b403781921e3c01b8319186900de01b8be0819317543ca80c908fe0f9c417817504fe4c84287879b0f1e387421a80ed064a113c0b788291cf61fdc3a1823f033a0e9a064c995019223743d883cd27521e5436585750c3618f43cd85b72af61af423d853325c103262d187950aea062c31e851304fe08342a085dd0a1e17f42568515131e032421285bd044e42bc0b185351c3a39ec07680dd016514d63b2872329f1144ea3e910301c2535c0ce872f0da2038c289452b8f1e39ea28ac78f1c3a1db46ea43b18bfa14541d8865089ff16f41164185830a146c3c785fd0ade14ac2d685ab0ae6224444a87a90ff213fc7e9934c8a5717f432886250862228c73d937d11161e8c2b986d10a3b16d427f450f82c21b3227dc4ad0d06219c39c404988fe0f9c6c480cb009112c612c87708907034c24182531745121625989668907034c0558bbc82ff094c0bf44678bb614aa230d53308cd0c563018314879316942c1403f91ba00fa1e3c5e50f6d0d560ed802681a70d7406941bf86ba06fa01bc4b5006d0c660ed850e85ef104c17b42d382723fc2134c26904ba094c58b41c18e861e8c29a83a503824cd2166c6bb1da5086e36c864a840355047b084fa837b0c940de418f864a05ba0c3cf8f26d9)) (q (ReplayFast.packedGroup 6 0x32444a08b091c5e36e428884ad082a02d435e952882b705bc0ad95370b3e38dc3c58e1882df167ca3e819d29ae038c2cc815b2a6e38cc30181c91c56144425691030a021cbc0b741b1836202c20adc15b051e06dc2cc95370f1638ea147c1b702b61694a9b947d033a288c5fd86c90252383c64783b50816098ca6a41c98a624ce20dbc15b0f161e440db95371c8106de6bb815b28fa0674a6b80e3037654dc0db41bb84b2572c18a41b78f22389a0b9c9410161056ea9b861302b61114ae882470ffe386c0ce80e30d92387c08286d5052e385c2988e1524e60ab20adc5a52a6e2fdc704817328fa387c36a86c502b506c62f88531072105cea9b8d8b02e654dc4a08e172206144425694d701c654dc0ce85890556386a0adc5991c35054eada8611089a160c80a803e825325042c1411f82a6047c6268427025211340ad83af08c6106c63b86c918f20ecc0d8415b884e056c0d8c5a5173d056e2138129190a047c6268a230532167c3648c8118ee31fc63c84130e460d341e3816d2b0904a60948c7a823f047c5cf85a5084d047e08f8153990e1e0c642411f825231ec3458c8102a6047c5834153884e18440948c7b0ca6167c14c8c7d190a31fc1cc8c7682531e44642411f884e18448578c790c0e09549eb87f30f4e06aca63872f2696167c63f40f7853207fa069c5a50161022e31a808a819f1aec35c8db2817f036c05f8747213d02fe0f6916722c9014e9cb8052816f03dc35e82cc81131ac467986bb1a6501ee7748f5d1de2077c7bc406387660d343918fdc803300640e4806300f607fc7e84063819e07241c684a5023d009e8ca921903d2432200cc43f0392006407d8089036e018c05f8efb1e0e186405b84e3076211dc013812909f502de0db80890032002c0e480b7019e13e427887330dba06c436288df096220ec46e82fd092102de00c80fb011202fc77d81b7087e07247838619016d02fe05f80cf839203e205fc43f2902038ca3e8063036e022400c800b0392107c27c846d09e20d5415a87332ac210da031c089003203ec21f841f00c625dc06784ff048d018e21f841f08c6006407d9321016206dc044843f083e018c05f83d502a502fe20f843f0112018c05f801901f64c8405881b70392034c1408071290614741c6828f0822176427c84f102b612c421782b305ee0f2c24840d3883e10fc044806301a60b647e840d3883e10fc0448019036e416c2e494d7075e002c07d9321016207241078405069603e428980d31dda13e20dbcfd1083e10fc23180890032002c07d81c9075e03e442383b109f20d5436a86c51dda12c41a688dd0921018e11680630b7a40520c0c5b92449054e0e4853928fa041428980f9099214449228125a1e6078c8fb40c38eaa030c85d81eb2135030e0f681ef230902261e28b0a8033107c00c81bb011208b42de905b02764cea00cc01902a6520200cc0190176030c22f882f039204940a9905b29ae16f4a41815503ea41f40c081411fa106060a6833b020a144c28786cb25fd054e00c81331fa1006621f841f044e08b42de905b048e03c400c818112ed022621f81c9083e06dc0dd8227045a16f4999905b048e03c40448153008e07fc0a741bb883e030c05d84e50375018e113822d2766018a28ec109017e10fc456948282b710fc20f820f0a3a416c123815b003210142e094828a3b10fc20f85bd0b921584a414433886615ec37f8711261d146e06684f32a461c9a28ac08f27810f66383924e8293184c2f983e50292266c9a343678c0e06941ec4027804e0d9a289c0271dbd07fe01381fe8163009c058450f804e379a27dc02717dd13e60138b6e89e3009c5ab44e3804e2ff2264c027171912c60138b9284ef009c13b4491804e2d92241c027187d11de0138c4688db009c5a6446b804e2f7a233c0271add116e0138d5e889f009c6734447804e35f2213c0271905103e0138cd287b7009c65d43cf804e36b21e6c02718e50f0e0138b3e8773009c6ca43b1804e2bf21c6c02717290dae0138ec286ab009c5cb4337804e37da191c0271d650c6e0138b848633009c712430b8f063292183c0270162098c12685111a350c0e5958c5f04ce348a179cd8b04ae098c62e42b98bce3f2a156c51725e50a9e301877711be23843d387a90a3a15c2059c60b01650a5e28883028507525c278427f8a2e1a3213ac66b218509cea9b8ee284d71e0c69042698f063aa2132c40b0abe25b212ec25d04bf112c5df425d88d656e212cc6030a8215ca129c5f318c108d60138daa83831e4475a41bf8f223b520d7c51702ad066e6ff8dfb1bfa082c2f584fa832f1e2c62f418b80ea4f220c3c5f108ed0616270953282ff1e2c7374091a8aa1a4c048417d8d761ae46f1412986460ad4310411f804e047a07dc0fb0f2204a20b9c7831c3d04be35d86b91b9d04a62d280270572009c07d8b79132a047e3c18b9681f7169407d41158f162e6207dc02728ed03e601382b881a7009c0828539172e50ec71f40b7804e0ae45cb4049816e0122055c16d02d23332027c159032d00ae2168114804f1b3406980f9004e316c0cd402781a602ac07c802b0922097401385a3030e013c0bc854f0ccd02ae01580d301f2124412e80270dda03ec2d185df0c0210f4ad4871b0f661f9445280aa81f700ac06980f909220974013804f037e) (q (ReplayFast.packedGroup 6 0x3a3a0b9c1250a6201041b7876906723ceca5881432972042418a956b019a050409d805d028e05ca079c0f302e735641038cde828f12842968ef1268a1a64a7186af01090176a5c90b92236451402e81470a590176a5c90b900ba0b0c07984c324920b7c35a842a828f4d1489292730b2a39e41c641258082184419c8109248a050c0a0813b0a620dbc85e911f228e0494250924b0eae1de2092c05d058603cc261924f05be051a079ce2101da3492020c057019a0ce408280f30b8e183c3098187032e010431392448083015c07985c7030e0a2c092817306720414066860f0c26065c85e82c30082482416f83d88083127c020428b819a03cc307861300ae171c0c38197024a0ce4082828b248a12f425f924f05c6447a145c62701e5065eab58315067a0a0c120819685070d2c1418c56830f14c40c34197867a55ac19c828b032e098c19e826b84d6348a0cbc1970517095c1268caf1916069443e4197832e314a141c2631a350906183851118ae095c655417381e604943078339020a0334a26923b0c1e51340a18339020a0b5c979849d02e60a2c964412581e6184c19c810500ae55ac18a833d017a48c2079c12501e60ce40828057019a090486e81e323ce49cc96d4241824a0ce4082805725b61664a26412581e60ce408280cd024a050c120828305ae127414592d110864b22145c1eb03ca0a2ca5191b7108646aa145d1fd108647ba141d2cf03d607948d994a323ed09060928143067204141208599289a4bca120c12501e60ce408280cd05ae12740b98843289a01bca548587236e07748fe41738ec24bea092c0f306720414092817305ae127424f876121f505ce06685b905ae127c93990e8824b03cc19c810500ae0334ab5831502e6049416b85b905061d5ca4c824121ae07ac84e875d0b3e16640aa8193032a39e40ea828b0ed509060f792c8824b0ce4066810501e60904092927325e509060798339020a015cab58315067a04ec12082a905af06dc0ab42a98ec20a0e93982008483091405e41739fae05cc10093b900ee1d842dc417382e60aa4092813b29d905ce2dc9571073a05cc87981ef259d05ce09d859281e70ce408280f324e648ea0a3c6b5241103ce02b8339020a48c406682c3239205cc91280f3028e04eca2841738212079c85e8143027a04dc922911f228e00f425f809d01721efc42e93bf2496210c91d4147867204148e4805724620334ab5831501e6050c85e876106ce492c250859f0b3206541e094c881e70ce408292450ec21c3492540578b3e03cc02b813d00960acc244405781e6015c19c859f05fa1224a99872481e7189c298925702820ce419e859f0526121c1ea8f3b0efe1eea02bc3150c26015c0a0813b0a621ffc122824924ae0fcc1ea844508c24ebc2ca897680af25042cf8487067a015c36487ba80af19d402b8613062a03cc06283d5048e16644bb40f38b3e250424440f18ace1b8202bc6130422019416e82d705b619f402b8831084e051c07880f30a1218bc1208351294d033618a80b10a6217c40668283062a05cc2064427826e2204122440d881a0c540588531019a0ce4208c59f27f61c94a53440d862a02c429885f1019a1b0c15d84f487ab0f9c7d143b1805e51721ccd1c7073242ea03dc9db00f50e660ef9184871b47140ef918286cf47240ef9186839f0d9c1c68c6919ba36146c381cf1b150e361da838c86cf319c6bc8d7f1af6336c0e7c1cf06cd0e361c6840b0f2233a40bb8da6871b31c463a838d18950d2e12b834a871b10340bb4355880e068c698434b849a32aa190c78b0f2234fa18ac5a505ed0bf629880cd1282051c39082b285ef0cf436742d98daa1b6470f42cd8a12514215dc5bf292d0ace2f886531f26171cac442ad82d20934a1642a78c220fcc15b82bb099a2efa14bd4552ab61a64479428fab6a0184058416f853207fc0b742598e660a9a100d0e925f6128496d41b7877208042f881b7047714c4a594201877200841008e8f0772008410081b728fa0674a6b80e30b3e288c74882971d2508061dc81b728fa0674a6b80e30b3e288c4a087911d763afc14b8eb4836f06dc3c581bbab7606de1dc80212b79066e2cf819482b71b24618412b8f22365a052d0fb03d246da010c599115203cca5595370256133c46a8ee312821dec31b859f090e169462d80a51fd2008400c80b1032a25dc04b815b02df24cc04d415b80320dbc22e80c301b20c844c38d911a8e31ac6c795951b2d04aea9b81051152038ca55819d003210fc067823b18b6167c4a08b0902b6066c36b816f025606dc6ec81bb1bc506de01488250f061e9c12c8eca82df047c01488250f061e9c12c8cca82571b5c30286cb01c605bc97f86b9064204ac6f7416f8d7a05ba0cdc6cb016e1b6497f416f864a02d495a81332261056e0ad878319a23b3c7348ed72b2a37ca0adced5199e3b346f882011ccd033e2cf815b00321694a9b816f12822c2405880cf033632347158db50bda106428884ad016a132c43887ed044205a462d8dfe833705bc3c1815b161225040b780192a6e066c62d81b7051e288c6478db72b2a3802147cc931b76565470341b79c62288c716419b82de54dc4a0815b1612033c2d280b113d21d9400c8c5b191237f4288819a82df056c00c85a52a6e38d45ff8c910bce05aca9b815b0032) (ReplayFast.packedGroup 6 0x55c6cc8d7506d21ccc0019321282e139ca6f80d5013e10f424a40d582ae1ba49278cf10d7634b2030c12b00c2060c74840618256039468c957d0106035429885f929660e446cc84391d26055c74b8d8902c60184724872302c1060e095859f2af90586095957d0b3e16947488c1b0bca0c4a072c12b01aa042418440d5825656f4095957d0c220bfc3bf812b2afa3a5c17f861101f6306c0418bbf01aa055ca66932102a616246e68e4900161aec4f4958081ab04ac17f957d177e3a5c308876916e603ec60d8083041e035468c932107ca054ca6b947d1b9a3924187858906621aec90c800b09ce134c4f493470ac63a4206ac12b05fe55f45df872f01aa05840728dcc82c304acabe8b730c1603ec60d83312b8a1b240058d750862060c98088031c9202b40c68e9081cb4c8404140d582562dcc073860b05fe55f45df86970da218443b480fb1836020c2fc820f1c2a10d411b87f5104e1ea43c08dcd084a035411780e50a161414a4682a7095613dc17881fd2a45039630887691f3612da041c08306460c6c095957d0032341c0ab80e5040e0c62072c12b02c255f2041c2650256172cade85f301ca0f9c98c940d07e609942e58019087a055c041809b057a080c0eb82eb2a420bbe3848701242d0af617787610b1d080e90c870f0ec24922072c2650b9617cc107833d083e0064aa29417226611940ab82030106551c78982bd0d96075c7e1949d0b3e0d82041c31f015a055c04180e51d6e3b1c5c4836d1a5d03960ab955d0f062e1c6968eb50c1a039429489ee867b04ac13285cb2b79099613281b702ae55ac0958d990f063a5c6968ddf083e55244b78e2684cb06dc0ab956b0be604ac3b483570c2234647478dcd0d7a25bc3658e152b72097c36f87410e8616947498265016204348e3433993d635d219bc59f1d750c6e07c831a846f039421a8e59046e002c0d1874d1ae9056e0ad91f8850f058caa2828683773b140ab8613066e30c476081bb1d3200642cf8c5b060e3b1c75e8e5704c20f1c5c488890ca62c243f68eb72a8237820ddc15704da06ec5c443378b4a3b12184c1b716e5006ea2a86410c7e006a137d109210a078c883401ba73e006c00e830884cb074c77d84490909036e06d80bf03ca09ba120c19503a60eac1328240862b06940d18d7a84cb099418a81e103ba487a18ad1a5062a469a132c26523d10c7668e824d195d0c5624e919e860f32f418e83db060e2ea419b8c9708260c5465c86c90b3e35d465b8287069a0ecc1e387232b090cde18e8791053232a218ac315063b1e0c65f43158f221a2c65443078b4a0f6a17ec25704c62c0a10ec4b30d5e087217bc5950911085e10b82870e763952138c1b7063500fe2bd84330e1a1c1c95640238046108c01f93eb04e10b86a9b803685bf49843b7926285bb51f403894d685b702a420242d783b6085c0b483dc85a70cec1b8811085170a2c0f181df22fd0a2e8e081e922d1066e37e91fc822310f419d846507d6026c0cb819b02220a2c298875b0b3e22f43168486859f167c244428b887a0cec23283eb0136065c3ad859f117a053c028862d294d0446025811084cb47ac24e91de83370cec21e846507d60c740cb819b0be214c4329864f2966022c0298f1c83370c7421e833b0d9602c404d819b08ca0fac32b93832a6e065c2cc87610b3e0cac120826505a60a2a154c355080e3a02145c6cb01b205cc8d091b1093a46d2132c3950e1e090e38492f88483074c1438157299245920cdc43d0676195c9c1819a84731af42b542018df61c4c383870d243648643e09216839f078c84d41c1849a19120cbc3c528e1061e170835903a105ce0b994351b3d05ce35d86b91a91045608480fa817302e43c8811482df2ddc1318b12828f090c11c8c94824b4a4c90a81eb232503ce38086f52201033604380b904c61e4458b40b996f61e0c5be408784da098414d40638e1e46da02ec26304c9015e0b68062806f1b3c11a8057010e05bc00c80370f060174207408782de1e0c584833680bb1e0c1e78c5b03fe026c1d7820b0eca51f402e9103033a1cbc22d82cf088d017614c846680af1ed41e281ff013501061b1897a800b0bdc002956b062a0cf402b80bd0081015e36c80ce8083167c19e87bb000a1b44066956b06720cf418f86111176198c0e74017802e1b6462782571915005e12682630db233da002c33d2ad6001416b8041002e0ce479d94b900ae0c5402e8599268a09fc3a980bc80bb55ac18a833d06de02f200bc0050082184402b80cd2ad60c5419e80170cc60384329824105ae0a5c100814325e5005e0438040800b0104002801700ba492c043c75711e5017628583391e7652e499c90c30e0e4922021cf3b2971005e0028017093a0cf401e4017800a015c9188057067a005c01ec12b1b01005e25190b3229648a2002c0410c22015c19c80051f5648c49158f3b028604ec298836f297244fc079853d268a15f431495dd002d001602b812500ba0ce479d800529724902002c005094242dc8a59234800b0ce479d82c30212051c88c803d008623dc42e88610f7e1ee405c8005013a450c09b8087216d010e25a90c30085051e1618109027a0b7409990b7011a31b48a1405d86720494a588f3b00821da4066956b062a0cf40848143028204ec298836f297201740a381730382))))) (q (q (q (ReplayFast.packedGroup 6 0xd5436c8313041a14c40e485a5020a074c8fb8259034e2f32106c31319d2335c67082b5095a1e0c1068ceb06ae312a1aac18f004233920c7c34701da03dc0028355031e0d442cf8d4a86ab0d1c00280f71b4e35343c1876d1b5207246cd43518c1615040d585511a6d06f61898d4301da06f4414886f05010d1e1a3833b1ac10d3ea2a8094868f0a1c19d83471ab90d2e2d280f6868f03dc2d280f706760d1c05881c90f0630021a3c02101ee0cec1a3834b069e072436483570b3e38ac7068c8d1bfe33ec2f48678869f03dc19d87830b3e38da1a5c33b000a35047368d52868f0cec14c87831ac50d061a0878b04d10d0676d87911d550a962cf9586841b1afc2f482a519820832080c02f27ee040208dc11b299e18c441a433d8102427a19cc6530d950a9620a95a2847f106420b811e82330f0c08c859f16ed083605a86bf099504666c583c30c262c843078b3d0b4a2bcc0d285410bf615cc44a87f9047e2d443088b7d0ba62c3432187a711be22342b48439041a25141e384ad09fa2d745ba87770d8a04643978b69054a110c23a43378f222e3a014c4a700510cce254802886471284014431b88fa00a218cc52300510c4e28b8028861f127c014430d893a00a2184c4a30051027e1a7809e804700740114307800a146a17fc12107090bf63b480b885e3050439841fd850e0a5a094c5a5025101263d2804883f3076c0fe40f183f203c216bc58d08110b2e33793fa8043008401b40cf819e00da15ec3b7076a359215bc71f17ad0ab62f99347008e232a153c61516b90a1e2cc80f68503141c2d9850284ff0d04002834684e3167c07b4127824e456408990ee824f049c8464265963209445be42378b3e18a43139526846b0adc20e843d080908c616c826d037508be35285d6845700642cc887b03a5087e3c18b8e832300bc0c8421796861ccc599419182aa074c43d822b0321080e36a8da28103020401441ffa82e02c410181ff0196006436a82170f062f2c2cc80e71b8e002a10bc203282e02c406580fc840f1464014420386ae2f8a0ffc35703fe21ec60c41ff90f61e0c60b41fd841e08440ebd42505fa2c841268b0c83771b5436c8b5a814f136c25980a7028906de1b390bc836b491437e9214812f005400e8096817f02fc0144171843606940b8419b8a4200a20c6c18d0e1e1c34949418da5961c4c94a4183a436432c0f4919682f302ac64e41618ec20584387819a82c3475437a91d282b70e5401441478cea4fea07bc6cf046a03e41e18037028e03dc22080f907864e0c22783cd06e2195c0ad860b08d6119c0ab844682b7065c3d183e10d823b9a0abc43102ad03de0a380f901ee0f0a0abc1a30559051e1e78783046904aeacf92488243076c0a3410782d205ac6e040e5a65a091c4b380d70502248a06bcefb12ee035a06ac2c7059649b205fd2c316924aea04fc3c12815025613f8028810703e41e1406188f600a201ec5790b6215da014c03d00c20c1c04f802902ae020c0148157036e02540148157001610fc30990152956027c03083070416316c2cf8287017e02c46178c29180e17c42f685410c0614d43c184ab03761a541cd40bf8052055c2cf8c5b012a002c030830704c22e045c38b5f0e460f1c44487ad024235d43648783037502562cc802902ae027c0308307010747e4130827080530ee40418029013e01841838c5b0129020e04180290772027c0308307012b02542cf8216812b0ee404a802900c20c1c1998d2b066d025604f8bd88107020c14c8d988107020c05f83b90836027c088955f0b3202545fc8d75125e035204ac0830f6a35d47c387f30f4e039409580d5012a364205fc0e5010605843c1808301ca0f2c1dc8061060e00a40b0821f015a1cec0b1841b013e082c05f80b1186230a457a815b0be2184445e84410d164f4c39f87b31aea195c0058be7020e27ac3038541098e152429387f126b2251205fc08301ca0f2c1dc8061060e00a40b0873b02c6027c3e18ebd117a1b2434583812992026405f416180520ee404f8061060e30bc5c38ebb208a0f4c0b08ec7117a1cbc401868b1d7d05860148061060e027c617904507ae1e646ef8179036a389a072c59f0771020e01483b9013e01841838bc31a5a1f0c0eb402980521f8c99483b9013e020c6038c5b178603940b0868b0d920ce40054161813e316c0c18bc2810700a46b483b90fc64ca4041816118b6337a041c12b1b2500a63f19329077204ac014808302c2002c16992751c4505864f5864d0319020e11883b9013e30ac07289eb1aea1b240b04029877204ac04f8061060e00a46158c2f0b3e03746144029877204ac1ae809f00c20c1c0fe94ab005236647f48d7512ee24cc1d982d680530ee42cf812b01060184183816906ba027c0ca88a901c61f8c41b8821075a35d4a48955f083a07fc3c18ddf0052389a0ffc3b911520c3424741fd87721f9c4418d2d025634a41e381d78b3e349a0c6cd750d9236620c1c0e502c32f0c6188fe515e904ae2cc83b881cb0ee404f82d324ea2fe204fc5a5013d03563c18ebe813f0c6c1b5837103fe1e0c14c8ec4810706dc0054061813e0184041882f0635027e030801902ae020c20f835710f64c8444d8d750b320da46cc873300061d142cf94a7013e0aec9c6808b06e61d3a04fc06106ae21ec04185990032) (ReplayFast.packedGroup 6 0x9e630e803484ef1e2c01a41498a6236240658148801308cc00487fb04ed06460c892f484cf0c3419190f484bb4c0c18790f8847b0c3419190f0847343b419192de844f0b6c2eb4191a5ba0c3c8754137847a038414386c9109e04da0a1ce7924f904f602082e104fd04de79d8977032104ce1f280f6816b010400280f70d9604cc0e78137027a050ca2893470506089c131824d19de02d488681dd221d089e07b945100820bcc3c88c5303360be48ad4133800a03dc12c825704c60224a28893502660f9c113811f8472047a12cc041000a04be0978d8a839f0e640e781e903ba42aa0e7c1cf22dd06060c090b682d3332c0b482419cc205ac64d4107820e047a0e4cce3049a095c656418baa660d6c0a740fd9962126c1de40e9a46a48dc1869228815f4fa43b1403d88d600f4a558241015e03f40748bf081fb02c402085310392194c04d82d30f2e4f0c18992ab0e1e1d8498240af88d6090405880af008214c40e4865305a61e5c9e1831325560c945ff40af858611ac01e94ab048207fc07e800b0a3e180c057818b17c502be198851f03fe133c5d9850d17961b44057829c807b096401e848284b300f4058800b03922f8c3c18c4084831e0c01a41bd83a63bec21f80210c263c1a0c5c78304f22ecc5f88bcb066202bc21c846e807b067418993dd007a02c407b818b0a6207245f182d30daa06ae08292f283170c4c07480f701fa07fc01a859f0f0609e45d98c3b17e20ae45e540fd81fa00d201ec0210106180c45480e3007a2f8c36a828110ee1e9c2b985410f06167c61d403d899e22f4368872f0502572c01e41498be25722081c66b012903a6058932101ba2f8c3239547020a040c07482790daa451a06ec773006b2f8c01a80f7005702c4015818b04ba1b0c06e825f0eae07f4aa3820d03790376298859f060d00ae30880b10ca603741ab818b050e002c0d5825f0e5e1b242cf81490056039a0d5c0dd06ae02c430886c9050e167c329800b0292039c12d861681cf30445e08c1f01ce0d4206ec0b10c220374329832881bb062c12f872f0d920a1c06e859f048103762cf828701620964298800b0316097c39786c9053203745db84310356099a06ecba51826305c06e8c0284cf33b482687f115f22fac5d68f23187509060158c2118222f044cf8c1e80571e4460b8bcb005631043488c3a831718440588653050e002c364818b176e06ac5ea418b83fa03a408182870d92074c89c414995e61e4457f403597c6113414380f701c22efc01a818b09360bea01ac44d01ee0a1c05886c90be218643b48267048203dc058894102921b2430c844d050e213c01a426781ee096699c80b0848313444b34035848e00d40b94149829208a601b80828293113430c9015048e535c1438769016217c436494b301c2075493e8efb128224cc514814901362e745eb826715d108360589321072d06f62609236835f32b40308caa832302542cf94a682770adc15e82b71ae60ecc6b340a3814604ea0c0d241064648aa0b9d0b5246e0c8c914413b89aa12ca08dc59501ed031e063925f023605cc92c813b011a0c2492d8471218104ee08d85a524b604ec0b9925909ba13444b58fcd2a3a06043829486830305cc92c813b09ba13848c69123240208a410c83cc82e7046c2ce80c724be0c8c0b990c0827704ec0c090c08277046c063925f0646496c92c813b031f1674304413b8b46046e92d813b0302031c92f90c106120234191925902361384891818f03c648020c7c46b0a62480408e8ae88237031c92f818121820c8c92c80b12626046a0c0c28702e7513492d413ba4e64732063c0c724b5046e0ef918c818f031c4059264818f1a4c3ae80f72932473439793db0b321d849c3856507520b7c6bf40b7a89a1aa40a640438b72060485e81e723910106020818f00420d1c07b833b000a010c0a185310d96022405b81050d92336a05bc021099e1b64880924f01d60f1496981ef01a5010e020802101ee0d1c19d8005057602dc09e81bd0d96022406380430db24c240d7924e81d7345c3c18d14818f03dc05b859f0676008415d813d037a0d6c2d280b10082001404486cb282e16641a38173020a22f43648299027502de07b859f05761664010833b000a02dc36580eb018e06f205bc0f7057616942cc804100420d1c19d8005016e533c04480b1023602549a281738db20834984411b80861d843ab80c30db206442dc924e816f008405b80510e4902de2cf85990912529c0e48635287e19bc36c9455041a4bca020c02101ee0cec00280b70a62072441786530b32169415d81050b3e046c0b981bd027a031c075864f294e19bc10682590081083637d870d0e0e4c3a075c08b01d6561c1a741bd8be214c441a84f50cea1042020d245011a457411991f703a60ec401793e10f6a0f1487991b300824b3a0b9c0f70a62167c19d872102660aca05bc00501ee0d1c0c781bd016e0cec08282410b3e16942cc80210f0635fc43d8173026e0832120c7b50f06372c3b68e8282e702c4365819504820f140e981730732093418542418d9605cc06141bd81ee133c36886c9031e0d1c00281bc82771d6c12040b7800a1b2c1a3833b016e09640828313261204ec48242598db20d1a0c7c0f70b32063a106c6d70d9605cc482418f868e10bc1c1802101ee0cec002831f031e)) (q (ReplayFast.packedGroup 6 0x6fc0d6875701d6408c67541bf8b3e338c07586f50d8a33aa0d6d0a902eb069c075415783ca43420aac59901f104c607c8109010203ec0ff410f84aa086a07ec54109bd034646c803e8197032c5b0833716ea087c14c8b9081972e3c06580b10b4a0f0a065c0cb164a0f0c3c18b910d920a1c5b68b3d0c0e055c588833706ae2dd2065c3c3171e032c5b686c90f062e42065c0d116c2032c05883b3069a0cdc5ba801916220f0c5c7859f050e2e2c00583c7100a2562068c33718b62dd2065c33716ea032c10f8b908197032c1d18b4a81970f0c22680fb1622082c5c784190eca558c5b687ff01c60cdc5ba84cf2b5a1b445b0834d26ca41ec5aa40c180a2053a050c0050135020e9c380fc8093089c1174037809200dc041804981a2012407d80d10bf2028444d940d018206fa050c0d100924c8430983e7202a091c06580a107c9032e06883e728de184c1238155202a0e6c0874049800a14c4065847f009205d46c4814f07ce1234023824a81cb17cc1fb83ef04964c62068c2290792043a02ec05d25e102862f9861301a206b426a80a102aa071c09880e4841308140308b3904da360a102cd8504da2cea0f8c45503de2f5a0dfd31904961134087c0190f75002600480ed8d1e03dc35395030eae034a06ac6c901ed0026004914b027203548ab800522964a8494481fb00d604fca7f92f927aa44ac375926c81ab00248a581fb247201ac09f8139000a1a6c34287d301aa03b4387929881db0014342869b0fa601ac8a5813f02124a84895926d258e114419a82f52639035600282ed255a4b9c897915f01ee49e422b80d505621ffa06ac2c7000a042404d8cef01da0cd2004d14b027e04e4087806d0d36124c91c80050212455c95091ed046603540ed82050a2a3fb496382f50706114400440d5a2564a8434282ed01aa335a087c13f0272001408492f922ae4a8491c912b2512043c8f641af800a053a0c4c6f3253904f609e90f282fb507c9d084f6828302c42988ae6827b06bc9714129a3ea490c0f190f081a723cc12f8f3a816b017438586f125360c3c865405da5b20c3c87340418be6263c020805d1be61e0c6f8405d84120174010814900823b3c69d876d05a638ea02ec0410681015e68e81a31ced01061ab85f3131e001409480411b1634e46f8832f00ae3b3436586bd2432095c06940578be608ea020c5f304760d5c3c88e9b0bd204a402085f3131e0c141ab85a50056104c2cf86c91d46015c73b404186ae01043c88e4c80830d5c2f9898f00821e446e84041851e17cc4c783050d960d5c00280411d3634c41978257243101062f994b326be02ec05688dd06a617cc6308189131e0c143b283570c221da410780050a1619243c88d1d0eda25fc70d853f089608742eb400584e2010409e8d8b01ee02d41438041027a3a8c2f280051ba201740a48e9b00c21afc256819b098a21b446b83df1c9a05f41a0413d856603dc02e813d26be050414380b5008217cca598340827b04f414380b50f22399a09ec27f027a05b41db8257063e10b416888570b2207c40d18287016a03dc3c88e8b0f161b2476d413d850e02d40df405d850e02d409e8ce5056a10b414d827f016a0a1c07b831f0f22017476a429b856a02d41438791199d017602e829b1b4e1b243c38da8856b04f413f80b5050e01041318caf016a0a1c020834101ee02d4002828700823744751827f0f321f8c994813d1a3a1b247a38e7685370ed46bd4263863a095c1318c5883831e443c18d231bae0a6c0e08ea0853b42cc18690b8852f0a7414b830f061a434a14ed2bd21a20c8c9654297a19a0c2495f4281861e48b212cd1f3061e478a11fd1fb03c649220d7c30f25e505fe2f986da82ef5154081c635133a529a05ac0b500821eea042c4f3106a022c1b984af28aa040c04241218ec20afa05ac0f70c22194c090817d0ade04f413f81db01ee1b240e982710502069402080050d9605dc12c91c7049a02d40d7879d23c905de00281210d9605f42b7813d04fe076c07b86c903a609c414081a5063e095c0bb91c682fb03dc2f9935f028252ca0bbcf710fe21f94843811f02ee25b41da817d1d0d048618f827f050203dc002804102fe1e442cf80411ace03dc0908005063e010413f828102fe361413f80f713d2052412c4121863e03dc002804104fe0a040bf823f04e20a74634804104fe04840d2860701ee0934a16873b087210c43f3829711060f1c75386c91ce90a7612b8f7102ee1fc41db87e518ca1f0c6b5429784fe010400280f7192a36f4728824d082a1b241388e431c964f5ca45904482ff362c2348177076a0edc72386c902fd0a0602082811b161e2c07b856f04fe076c09e80051a7e1844364865303a6345414b80890d96069c8f64281853a1e4409e828105690a7614e813d008203dc1598c530be64d7c0a094b304d50ace3c8813d19d10a7614e827f04c6001402093c5063e0acc21483b508b221543f282b6856704f415980f6856f09fc09e896d056b09c467142b38f2234543c586c91a7d0a7609e804104d6010409e856f04fe076c07b86c904e2074c0868ce302d60a7409e8ce301ee1844020800519de362c35d86530d96346c3ce806123c90a7607b8611008204f40028cef1b161aec19c916e850309fc09e8041000a33bc6828e6d1b1509fe07b85a50082) (q (ReplayFast.packedGroup 6 0x1c3c8a640638e1e021a010c001000a037c0448371021e0014365841d08ca10eca5d85af057a523409a822d01be17442e780b3027e00ac143823728aa018c010817281bf043c09f834b0ec200aca5d80c584e20a1c2e885cf046e160406d4089821e000409a94bb0112091413885808113022410f810f0b5e1adc000853f016604fc056850b050e51540b980c5035a00ac179828304c61e4425687650bd2180c4bf94bd0416314a062c10f0b5e5154a5d82e505ce1adc29f854d02b2057c062837f0589031609f80b302e602b4882834b043e043c285802b05e6072414182630f221d942f289e912fe3412044c10f0d95005e015810f03920a0c00b8140800300140c180010d6e00140c1800107da083c1fa8211021e119406f80c5023e022409782510e123e9206fc271031200140c183ed07fe0854107810f01be0bac109802d0696064c0b082950ec20fb41fd960e831300140c183ed07fe0854107810f01be0bac109802d080602cc338828d0cf60624947834b02c3060c002813f005605847ad4189835a38a2059c10f000a53f4a99925700a2231c31b817b014606c42ad80b30307175c012c3ef004902ce10783ed07fe02cc14841618e1e1c0401340b385d606e2010c10f000a0af4010823b03fe524410d824d0daa02ca031c0050136076c0c18189031a025c7ff816103ba1d84031418d8e1e1d840524189821e0014384858f2c52493a0b0c00502c1060e0ed81832436465c04b81dd1ffe4752088ccc90e663282059cc5f194e331c0d181db0166324c0888cb50f22335209ec1c905060bcc03086b925b104de0d381a318b104960308d10808f076c002831327ba011c0e980d5019f4a7438486fd0e1e4bc497987c125dd011e9ee831305c2033c36c81ab000a4f740ed827104d6062c1708143062604dc499827301c2213c023818d024a1aac07481eb0e1246c203dc07b016102d605a813d00ba02d40c441cb83d64262023c9d903ea011c0e2c445038a072a14fd0a721460c348544267a1fa099c86f42658422087412380750d52112439b951c829b0014a24829f0299096e0448257025d075e0eb8396849f1ef4132830304b6093c65a426584ca2caa167c4511b0a01846c1414180c24b6a07bc14101ed034e06980f6826f04dc07b4041808203da166d35f01ed021604280f6854b0a9407b41bd837a03da115c22b01ed0ab615680f6846f08dc07b42c9906a03da163d4cf01ed0b0e17b80f6857f0b3c07b4111822203da15ec2d301ed07f60fe80f685770b3407b42b9857603da15bc93501ed054e0a980f684a7094c07b427384e603da12fc25f01ed0ad61ab80f6856752cc07b42b191e603da14dcbbf01ed0a3eadc80f684ff22f407b424b849603da135c94101ed092649380f68477551407b422fa95603da116c8a901ed08a6af680f6844f503407b42258ffe03da10fd56b01ed0876a2880f6842f4d1c07b4201849203da0ffc4cf01ed070630780f68363189c07b41ad8b4203da0bfc59b01ed05ee2f780f68293184407b41438c2603da087c53101ed03ee31580f681bb18a407b40bb8be603da053c5f101ed021e8638323252d014e35680a68057037407b8005016214c401580bb010e03dc2cc832b06264bbc387929c805703dc01580bb016214c4002805324361bec90a40538e2603dc01580b1017614c400281b4805703dc05880fb05c214c407b868f016217c42cf802b00a61b8c9cb94850d5e4eea07dc0bb01ba021a072c6d5006902ee07b80b1128202ec01e80bd01ee052405840bb836203da029c0f70be21a3c029408781ee4f0c08280b10a620014100924480ef01dc04390f7061a43fa043c323061e4c1a03bd2e921c20c249724065821e06ea012c0f700ca10042e483f7004a021c2d2859f032a01dc04c8005027e04e423282e90ffe194c36580b101760b240838f5e81771da405881c105e501de07b8087004a16942cf81950b3202ec03b803d0102036477540778ed201da05dc0f7010e00942d2859f032a16641fb876901ca0bf400581652abe118c01e8eeb0eb6085c05d40e587ee1da400284650f7502ee00181e903c63ddc0a18f9c810f0fdcac887690f7501de3238769010e0204779402581ee0fdc05d95b501f6564407b95b50b824c640bd8599035a08b402687690682039409880052ad611fc0bf81a50d9600947c087091f29009607b859900ca0fdc1fe8077115e074c0128474835b03dc2e483f7044a091c80a81d481cb1da417e81310102095407293551de503ee07b876903fe191a05dc0f70b3e02ea072c1a504aa3dea05dc0f70b824c6405d80fb090216649cf80f70b8208b42e483f72632013405d80fb286e091c24094af06c2002c07281ff2abe118c232876105e200643c991eb0e023e52072c7690c8e3c143b481ac817703dc2e0822d263201341fb8769000a11fc05d938301ca166409885a50b3e0d040588481286e06949cf8f88809f175c2b1804e838f22fc07b415582aa02e20dfd57501ed06b604080b882af09b4086415584aa04c6190826a8197081c0cd80ca822b1a64064d39d000a01bc064406b80d60512084c005016d03e6a4280c1800a012c06040198262042407c811503fe0554005801904aa069404c822b213d03ae0ab90b6803303e408a815503fe042400583570262006404c887b0456) (ReplayFast.packedGroup 6 0x517c01d8009260605dc354856722be46d408b8032818b0d7c05ac00725ce02a614394188113001c05492e72832526404440a989160b0c008939d0c6a046c243409da0d640dc3378198811305fc04480b0800f001c046d0db00bf0a1c05a40078612001c02f808d091600ec00481770ace46c40ef927323e9023602f83090076161c04680090251023698981ce801b0274006405f861200ec0548009016602d42b7811b0b0a161ca91800f23ea02340d4946900be1974945838b00ce203440893ad289e0a24afb81b306ba46c40a88364816b09c40bb40b382fe06b40818228815302c40d6818e801303740d884d10012060c2be80a3a73e515400e8c2c800f48bc051927323ca51a44059287001e1bd41c5806725d6204444b9345289e45442b78233000d028e9398088811f4b6497c832321cd02268f2922f03c6436a03cc1e5077653ea036d1a7061a467a01cd2fd007201b497b830d25bd01b603692fd03b6059c38792a4807301b402592fd007201e4ac3800f0e064bda043c00528fd01e60018567235e01b40ee888123e100e603692fd038600e2036d2fd00f201b411c4079a1da0c2497b406d84e20a4c01c406380020262026c3f507da118c0fc40478002001414380b704e2011c02680c101f20a941779238808f00040028287016e011c05382b30626033a023c34b00560a1c0008047000a02dc189804f0dfa1c3c38492ef069600ac000876100c607948fa827523ed018e96781232599013e0008005253901361438001000a02dc189800101d2001407681b48043000446c8005004219bc05a4021800a23640104049800a0342013cbaf026e328a006c00d033e068403c400d84fa00340fb88130f8a0a8c0d180ee8043013402c8020801305ec0d8855b03050006138800901da000200bc0df26cd0006000810f2c520022000c0050002005c95080170002001437792a2802f1c2437e8005021e005c243800925d6493c3b0809b059e4b4a000c009000200144219519028900260028009004e0124027804d809a01649564049804e00241218048809b016437e930e80930024002929e804f002408780050b5e0124013929e8093043c2d78027002e012400486fd25f500260878017090e001400486b70b5e021c024c10f2185002600280490e02002402780628093001402c800500431c3c37a92b4802f000408780050c6a012446c8017009a01640108089010e0164036930e811319dc31d86ca810f1c3c37a92b505264a6c19190cb092e4a8a03ec09720d901b631a86550dfa4acc95686890eea19dc33980c7256209ec38a86d3025a15bca2a929e80b31bbc3848701255d013600288fb004301243dd40178c6e18e4000810f000a01640d8804d07de0fb41f380490c6e18e4000810f06960a1c3a28021002e085c166823706c212ca010c6370c7200040878005048e07142c08020802f001402482870e8a524402680dd07da0f9c00b406b832a036a026c1b101ba18dc31c8001021e00140268059891200540358020809b0004002804d00b201f431b8639021e089c2328017044a091c26b80538b02060a00bc6390eae021c1a5802b0c6e043c00b813909ae060c3ad80c4802f012446c810f000a00ac2c78017027a0764365404d810e01f43ab804911b200040878005002212241138465009a022409c808f00da0c5c02940898002043c0088489009a012446c8005028a05cc07a834b002d021e31a802680fb18dc31a810f07ea0fdc03e955b273a53bc2c5407d8002089c3ab804911b2043c002834b050e1d6c01587450136110c222839f00f9012602480d3000205243bf83e710161d5c14780e103fe043c113834b07021d6c015807d80a60d6c3ce80da80a7001400b858e809303740028f3b00a603d408780d3003a112c0a487690c7200040a2903f07f20fac1ff804900d715fc2a640538002001402c8f3b08960b843b486370c72043c06980d50eb60d2c1c08053027201ac25980a9055d01ae31c87690002001402c80d30eb63cec170834b0702014c14380dd0292175c04b854c80a70d2c01582870002043c002814501b613b411b404f80020452026c011003a001415d850900d5009e00080c8804306c406e8013002212cc02c8182800306c406e8001014618fc010828728a9008600080a30c7e18dc002813f01661a9c0ad8709000a04fc087800100a654b405186370c7e1a9c05992ff0dfa021c9564001850e0084000802704e216a42c04027869604fc0109419000217442e78135005609c43b0875d01b6031402681590326013c111871d01fe0de4935807c804300042e885cf016604fc01081732a3a047a010c287069600ac00080b3027e04d4097808902ba009c010814105c2535c08280050e12021c37792ae8283043c12d821f05061ae41794027826a043c002809b057a08b40de839303a24e0c232841d037100860108001011205741a5802b026a0504112844504e225dc01380370325009e09a94d705c2041409f8005004e115c16c870f01490506044834b03a603543dd4089825e0d2c0158021000217442e780b3027e04d4002821d0282073c026855d02b2013c9c8854d2a9a037c04481308283001409f80b30e12431c04381e323a504be000811fa8aa4e7c320801d04e2153206fc2b104be52c2044c0890466018c8f54089a2aa)))) (q (q (ReplayFast.packedGroup 6 0x529cac386390182549427540c1814e230c12583e727da089c0ca404b8062050c025809d84e20274938404b8286111401d8246809300c4002827104d6062a018c271006202ec159804f290a529cac380490095028601a873315e1012e01880bb0566017c00c82870696012c00580b90066031c09882552381013e0288055042d012e143834b005e0302018c34b003202840eb805f04e2548c14380d100a2012c02a802f00ba029c07d933715060464027803122fd013e1a5804f04ed03461a580190142075c143800b00be09c424480a7056603048e080c784f2069409840c184e2521401d40a1800a09c40c580a705660304ac380b301f2034204dc20f042200040eb8fb28107010c138952306961f441f683fb06ee083c00c813b1eca018e06c8278808703543dd8019850e09c404d81770106028405580630086006406940838152026a00cc09b014202ac031822f00860d2c143803d04e2002c04187930032081c4a48e7901e24f240ff4083850e026c13880830121026e05080ab00c608bc021834b050e00f4138809b012a1d5c13f800b018e0404078887b0dcd04068f490a5061e477a063c0bf018e45a40f690a4818f079c063409b814202ac031822f00860d2c143803d04e2548c0808757296a048413f823b1292002c04d916901e210ec363410184e2548c05080ab00c6010c1a58287007a013c02a9517294e1d8c080887b056a1d12080c1952822106c7ec40e1852e034c1d48077062a0e2466d40c783c2425a055c34b0131026e103816480c70d2c031809b010b001404c406b96762d043918b3080c70d2c1158043050e09c415c809b00d600140ca805d014e03ec0a181d32abe10740808085018e13d2021c34b050e00f413880010136010c115806300d60654089841d06860384423810301fe1e0c05587af02f1040e9399199020645fa070c28700860d2c0e9802f02260fb41f383e9045609c4035819500c603740d8803d01c20e943ab82d70306036408784d1057d0386089841d008601ac143834b000208ac138819500c649cc01e80e10eba356c00381072332425c04081ef16762d047098b30820f03fc35d810681c3010c143834b045609c4035819500c649cc01e80e10221044e02182870696118caaf843f03a504460b9810f03d607a48674073800214da035c2870696316c3da81d280870d2c143803d04e2010c000843d2266118c04c841b00d5010e000853701ba0d2c143803d04e2044402182b5053207fc39f9599032a523479d8f9b083a036c9fd807309ed010e143822f00020d2c021803c822308bc000834b050e00f413f80438132041402181710376019419e410f81b649cc8cc8173020707bc84b40ff84820d740b6816881ef020485a40f5a15a07a48b840f1834a05d2027c04f0089038601781d3074222ac3b1409fa19e4b0c18492c4809f013c0ef81ed23ad013e02290cf03c2429201dc2870075011607091a68077013c01d83c5017a1eea01dc0451102013c138809f069600cc189803a80bb02c4065803b80760172063c2a509d2031a04fd52301e211cc211809e81e7175c077c2a105ae1d8a070d0970612469205ec0d5009d01b60888ccc809f0a1c03682b9009d01b60228271014e12241a58976809f013c0228271069625dc1df404f808a09c40289533294e18e42c081c7050e01b42758143009d01b6108804f8696074a010c8c70041011606f80e104e207eca5180ef0162011401b9273009e01b407481eb018602f41e580d8817b00dc0fd8271017a0f0414387da817b115c17f404583f61264070804504e20ec42c380f3012e126402280e9055a02f2079c013000a0af40a540ef83f612640228013012e038400280ef1ffe03cc0cb814a81e707ec07794a324e603846c480bd01d103be13580e080db01b48d240e1a79e037e939809481a70a7c12c832306124782067c18106120a02064c1f91f4d031e01780c5828603ea061c0c32585023e0008005011e4a72027c005009e4a5c186929e81874aec18692c4816b0dec1be842125d902ce00080c1294d027605380fa811f4a5c18790c6811b000400287010e124a9a03ac0050e264ab2033c001000a4aa4387930280bb43440e590b6807700ec8cd81ef230100ee0f481ed244100c60908164800f001c018803b00ce017201dc031000e439c978830925f100c60038001006201d40478537007648e400084e106960a1c01e803522561e2c08e8af2801f009406e81b1262601542b384e109a226640c18639001e05640bf854c807748e406e81b10076076c0f491a92626159c27084d1001e060a03ac34b000e48e4018807501130a1c019407583de1d849634067a96a0a1c1a58761018600ce01e82788063001c873401781ba06c42448487002618e431b82850966060a007c05502b2232c9e840098b020b5c00b40078152001c004800f21f203cc1439344801f49cc191924920d603740d88001001e044c08e915f225e01d4132941e801f0c8c11f906b01ba06c4000847904ca14dc1a580f7025601d40be40098152001c11e825c800f0224003809d011a02d40629469251a00ec0599273101647ec007838b00ce203440893ad289e00242b781c10afa046cafb84eb2a4646d48979279290e00c432a863505124e741ae84808013202c0079469251a49cc8fd80671026) (ReplayFast.packedGroup 6 0xaac6564043805e2334127403f80520d2c14380190eae506407682b103621994021803f04f1010e03f91c0807f1d5c07682b1005200640008154802b0a1c0148025000200641a582710b9a17442c0854d046e005401f401f850e009c0149419004a000400c834b04e2135400f80418362029c04d8182803f17442c0854d046e00743a8801e805300a43ab875d00320a1c1a59419008200d43b9804700862bcc10392f525ee1dd497987c1184a1dbc9784043869609dc020c027014e0a1c020834b008603140e9405d890252ba020c04100af0d2c02f404180260a1c0149419017e04040f381e5216900a60098029012a49cc0698057050e004c0148095270e034c1a58035052e0064aad807707520e24015cc110f0e1d2a014c287289a00a401d808280530104037806900260d2c0148035033a0064074821d00561e2c5798bc1040e08cc8a94041869600a4020802b0ea10106013801305720b22014c013050e513406181e501d1009e0098287069602c40138073008200a406e805d289a015e14b81e703ca0a740754029804e0a1ca2680290362000403e80730082009c1a580b100320a1c138801b019201340f38ef08053009c143955b00ae01f40398287004e4e1c1a580b1002609c401480e10422050c00d407f818e0d0203ec025038d01ce939802680bb0a1c01388d328920d2c13880bb01ba39e40a6805c80830a1c0209419004d015e05480268083009c1a580b100260a1c138802901a600040d880dd004a010400d404b846e05649c880ae808301347bc4029804e0a1ca264027869601cc0258013004e040404291d10e2647a2013c08d0eae01cc025834b0162004c00c828704e2015c01480410126025c0058263000a023c03f809d0752009c03e840b013e02b40f08453232102b694181f307163a1204ec013050e002c047834b04e21a14188812107c60cb48cc408f817e114c047409784e206940d38ce301fa317462880d50f0e317a049c041005202343ab804b069602c40098271015a024c631819480830a1c0208047001501061a580b104e206940d3804101260494671409380260d2c058807300ae024c05f81e708a6023c06590e2812702341a5802900ae1d74025801904e2026404b8005056e41b41f880b502762052020c34b0162069402b804b0082050c4774041869602c414382710126338a014c05700e60d2c058828704e204cc02081a519c600a4049c061012500a60468073026609c41a580b1050e01040d28ce30eae012c0098029055234cc2f2809c8053004c1438041015a058c0998271034a338c2a086a30bc6155c4428865005201fc0cd8332815b4aec0f0919e813f4b040f091a2813b150435183a9074e02742ab888510ca00a418881be805302fc0f38028813b058c0df4057811a1d5c3ae86a300e6012c1a580b100320a1c1388057026601040d2810d19c6346c69083a70a8201842f1809d110a0f1c2ab87351a090276432886d013a2c8418c80810665027610f822719de02b425682c0808301040054057811a01cc025834b0162004c00c828704e2015c05e809d013e3a6c7518061033648aa04fc34b002602c40258073011a015c05e801904e2027a05ec75d002600641a5827102c6078417f80bf016a0fc415b409f8162069c0a1809d11de155473a8e731cf6327c2a085e3097502760a181e5048a02fc8cc8069296d015e039834b0162004c00c827100ae06940868ce318a6346c06a854102d6082c2f580611a46155c3b386051a4221fc444809d083221343f681e5044212e495e4057869602c400c828700ae03541348eaa811b01cc009808d01d102760d28ce318a6346c2a085e50f86018432c4093855234cc06a87871a69023600980730186012c1a580b103ca020e18991e880eb07848e0404b80e6012a033c02501ba06c4143827101de060a025c34b0096017e02380988097012c00996290129012e00980950eba064405f8019000e1dbc025834b01620064143827100ba032c02f80d50172020485b84551b15017e4bb81d302664f82025c08f08a6362a024d1eb061247a2018c0310e1a1c1c03a4031811a019a009c08300320a1c1a582710062003c009801700960124165801e809702c41ad80da809300c401280dd0362020c143827109a2175c02480150a9a4e4438b8762809300c401280830362037426885d704e20d2c1438013002e003c00c8001294e18e42a6803f803a024c00fc0db04f1005e01280dd036200bca5384890c72134400f40138062009406e81b101060a1c1388013088a091c01f801709a203ca01fc02501ba06c413892710cde13442eb85a70b01004e01881b100020a1c1a582710026027ca424013869600c400081b10106003c1388185042e0a4c02f952300320a1c01f8049002600444bb81cc809300c406e8287069609c4a5388ab09121d8c26887450d2a51f416e839a807f4cb410e820104920fc41ea89771ba60c9c19f813b252100c60188143013a00fc05e947c807f0d2c14380310096050c024803f013f25dc12282470892473a01fc27106960a1c04180310182012c0a1809d0092071c02f95230032529c455958709120df406888d9013e405442c83d5068a00fa04fc0930276027a068c0a70c72050c26c84eb12ce16042a6844906ea0912060c143038e548c02a95170f3a)) (q (ReplayFast.packedGroup 6 0x40018761012a015402282712a461d7c3ad8287069600bc00a800f07960f1413f80f107c5003e007807f24ce0a6a00ac0492149004e006800100061d84138814701d1003e07f879105fd003600680030ec20d2c0188098801b000400680030ec20254138800f2a6606bc0659234801f000400182b9001a001c3b0809504e2029c27a82b300a2529c46c86ef2475003600080030ec20a1c138944d02ee0ae40c082c70212032a004c34b01110006143834b0066000c3b0834b001249cc1388287289a4e7c00894550c6a529c00a800f01ba06c4012800103fa0994006807e801f47148df8323213d00361a5800924e60a1c9a282710006513400a939f0022007406e81b1004a003c0518013030613544658e79036e515431a94a70d02016c0fe86a9270e0f2c06c8203226a09bc8bb909322ca45f418d83010216003200ac009050e4e7c138834b0022007406e81b1004a000ca26800f0146004c0c184d5119639e400a80070002002c9a281fd24e60994020803d078a03c437780f4802709c40048287273e0044a2a8635294e0d2c001944d00021d841078012802b09c41a5828703620374012800900065134007939f0022515431a94a7003a028c000876109ce134c4658183002739e400f803e801f4e7c008801b042a083c109807b1cf200b2004c0010696026400982870696003c0048033002e0054001893304e2061410b8001019900560018287069609c41e28015045d005e1388293030a0d2c001876100020a1c0058007042e007c00b81d7007a0f2c1e2875b04fe0064aa3810500ca1c04052401981e2041c380916c80130004009800f003e03740d880030ebe1d6c3b08287069609c4011823b09de085c0df803307d200dc00c802f2796060c2c08187188a139c004834900b2001a011c287069600cc00780130002000c3af876104e2008c1028027234e425c191919e804f07a4875855321b1008e001875b0ec200e40008013001e007c012875f050e0d2c13883cb078a09fc0118019851600640ee9096804700040e9822d00e207541c78375046a035c01181e9010201ac8d64023a1d6425c86c90890aa60864036401f80060a1c1a58211041e075c01e83c503a63ba2007c0130002000c143834b04e200cc007820f03f20f2c0ca400f80061d841a5800f0046007c00c402380060a1c1a5827100460f0445793b3006e39e2011c195090200dca20401f86960a1c0018761001e00cc000800b002609c40f181a521ca436400f83c501aa0f040ca80370261007e001834b0002004c13880230796082400f80cd1266075a011c001050e000c00581a5033a0d2c13883d1032a08bc671801f00c20aa200fc025050e4c84380800709a60dcc11b4019a3d6429419191de8027000400187610696004c0558173001f1f44007401380061d84009808724261c3c91b401380260a1c1a590b5051600ca009c00100061d84143834b04e202ac0b98015078a004a00ac0dd036225dc0e994a70912084431c84d100a5004e000827100061d840558173030a085c1a583c100c645fa001c34b002600a40008015003e000c04c8172800700a40138287003e008c00c8001001600940d880a7069609c49c3944d24e609949cf955b1cf20ea400180db014200d43c580e6807f3eec7d583231f6651347784023802a00a4013820f004651bc01f84d500cd008e0138029041e007c00a800100260a1c1a58271004613541138423012201740b9403f803e0064143834b04e2094c048921f22fe01d413c4023805206c401380a703060054012828704e2012a00fc019050e00a4000800b004e00940d8834b04e2010400f803f009a008c12a826d00864c8402393df1a4233bc35d813101aa04348f684e709a60dcc11b8216808f010c0148001007e013400a8027014e0a1c1a5827100ce13544668037005d010e01f802304da09840148001009a007c368801500320a1c00581b10a160d2c13881d7195a4f7c3018541008d008e0148001007e013400f86d1002a0064143800b0362142c1a5827100862ddc30185410046075c9ef8047833a019c2b984ab070e2242011c029000209c41a582870032009c020803f0016010c5bb80a72642362c05c8b4701aa1aec5b489e9034e0a9c01182d502a6232c0e984e723d9010e01f8257004e00a4000804d003e09c41a582870032010400a81b108aa1e449628701258e134c03393df165100fe1a5801904f1007e138834b050e00640138029008200540008013003e00fc014800104e20d2c1438019004e010402680150dde1bd496292f903ca134c03391ea807f0d2c072401f807e007a020c02503620004053927304ca4e7ca2a81d7003a0044320820f1196153426a8182807f4bec19192da803f007c04c90e8803f4e1ca26927328aa431486b90ad0d02115403c401580320a1c014800106961d5ca0c80ed0562005402b803f003e43a41a58019005200043ab80ed0562005401f801f050e50640f892c8807f03b41439419247600a43ab8057002a03b41588287283200041a580e501ee06ea00fc23101c900562d4875701da0ac4143802928320064000834b002a026413c80f70171005601f819d0052009c1a5828700321d5ca0c80ed003e005402084ab05620004005850b014e09c4021824901c600dc13c8047055605ba023c26104da) (q (ReplayFast.packedGroup 4 0x1602b800f00020024001875f0ec20a1c13880a701f60acc0a18013000a0044ac3800702ee002c006801503c60694875876f040e2ca2008c01100aa4e7c00bc04503ba0052002c005029e02cc05b8020801f0d2c02f800100061d841438095003202dc00080030ec2025400482b9050e0d2c007803d0162029c163945501f6050c106808a801f000c3b0875f0002003c133801701a60a1c138801b07960f14117800b034a069c6718d150e46340a00dc0030ec2000400b80d3050e02549c3801d00364e7a00ec0090002000c49981330199006600180010ec2025400b80d3003200141439387000607f49cf86a9043a006c1e280f10015006e00480030eb60a1c1a582710016075c00d83c10eb212040df401b82ae1e4a00cc0030ec2000400b8287012a4e1c3ad807705720d2c0588035058e0b24354934505c6001401e800b0e660cfc9b0802a801f000c3b08001012a0a1c9a282870002000c3b0809500120d2c00b80d303c61aa401a803d001e049c579878715fd005e00080030ec2037a007c00106120c8c37a92e2801b0004001875f21c64bd4040876f1681002600080030ec20a1c138800d0012003cac3944d0302033c14e40138002000c3b0803a801f0a1c4ce4009801a002400080030ec209c400980952b0e13a402780fb0286) (ReplayFast.packedGroup 0 0x1a58089001e002400080030ec20a1c1388057000a18243ce8013002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34128 : (runProg 6 (evenMask 217) (s34128,get4 s34128 0) p34128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h35 h39 h56 h64 h80 h84 h100 h103 h108 h120 h124 h126
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34128 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R Z6460 u35 35),(R u1 Z3 1)⟩,⟨(R u108 Z606 108),(R (R (R Z4306 u20 20) u84 84) u126 126),(R Z7399 u80 80),(R u108 Z606 108)⟩,⟨(R u93 Z1497 93),Z4978,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z5515,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z159,Z3708,Z6692,Z159⟩,⟨(R u113 (R u65 Z872 65) 113),Z4535,Z7576,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,Z5096,Z1736,Z1736⟩,⟨Z2575,Z5674,Z2575,Z2575⟩⟩,⟨⟨(R Z349 u103 103),Z4006,Z6874,(R Z349 u103 103)⟩,⟨Z1167,Z4750,(R Z7789 u35 35),Z1167⟩,⟨(R u39 (R Z1999 u35 35) 39),Z5234,(R u39 (R Z1999 u35 35) 39),(R u39 (R Z1999 u35 35) 39)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z5992,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z496,Z4155,(R Z7194 u80 80),Z496⟩,⟨Z1359,(R Z4861 u100 100),Z1359,Z1359⟩,⟨(R u108 Z2219 108),(R (R (R Z5363 u20 20) u84 84) u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3263,Z6248,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3536,Z6512,(R u65 Z27 65)⟩,⟨Z696,(R Z4364 u126 126),(R Z7436 u80 80),Z696⟩,⟨(R u93 Z1531 93),Z5006,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u64 Z2451 64),(R Z5542 u100 100),(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,Z6768,(R u65 Z221 65)⟩,⟨(R Z960 u20 20),(R Z4588 u100 100),(R Z7655 u35 35),(R Z960 u20 20)⟩,⟨Z1834,Z5131,Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z5724,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,Z4048,(R Z6944 u80 80),Z366⟩,⟨Z1203,Z4773,Z1203,Z1203⟩,⟨(R u56 Z2042 56),(R Z5266 u126 126),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2946,Z6038,Z2946,Z2946⟩⟩,⟨⟨Z515,Z4194,Z7252,Z515⟩,⟨Z1406,Z4907,Z1406,Z1406⟩,⟨(R u108 Z2281 108),(R (R (R Z5401 u20 20) u84 84) u126 126),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3325,(R Z6295 u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,Z6560,(R u1 Z44 1)⟩,⟨Z767,(R Z4430 u100 100),(R Z7462 u80 80),Z767⟩,⟨(R u93 Z1583 93),(R Z5045 u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),(R Z5586 u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z282,Z3849,Z6794,Z282⟩,⟨Z1091,Z4670,Z7695,Z1091⟩,⟨Z1940,Z5158,Z1940,Z1940⟩,⟨Z2770,(R Z5778 u100 100),Z2770,Z2770⟩⟩,⟨⟨Z395,Z4080,(R (R Z7073 u35 35) u80 80),Z395⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R (R Z4797 u20 20) u84 84) u126 126),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u45 Z2084 45),(R (R Z5313 u20 20) u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3031 124),(R Z6112 u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z546,Z4228,(R (R Z7298 u35 35) u80 80),Z546⟩,⟨(R u124 Z1443 124),Z4926,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2316 109),Z5436,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3376,(R Z6331 u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,Z6614,(R u1 Z91 1)⟩,⟨Z788,Z4488,Z7507,Z788⟩,⟨(R Z1654 u128 128),(R (R Z5073 u20 20) u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2528 49),(R Z5636 u126 126),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z299,Z3884,Z6846,Z299⟩,⟨Z1135,(R Z4731 u126 126),Z7743,Z1135⟩,⟨Z1963,(R (R Z5199 u20 20) u84 84),Z1963,Z1963⟩,⟨Z2831,Z5935,Z2831,Z2831⟩⟩,⟨⟨Z455,Z4123,Z7163,Z455⟩,⟨Z1316,Z4829,Z1316,Z1316⟩,⟨(R u108 Z2173 108),(R (R (R Z5338 u20 20) u84 84) u126 126),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6178,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z568,(R (R Z4264 u20 20) u84 84),Z7354,Z568⟩,⟨(R u29 Z1477 29),(R (R (R Z4950 u20 20) u84 84) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),(R Z5472 u100 100),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3439,Z6410,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,Z6472,(R u1 Z12 1)⟩,⟨Z618,Z4314,(R Z7407 u80 80),Z618⟩,⟨(R u29 Z1502 29),Z4982,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5521,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3715,(R Z6722 u35 35),(R Z165 u20 20)⟩,⟨(R Z907 u20 20),(R Z4548 u126 126),(R Z7600 u35 35),(R Z907 u20 20)⟩,⟨(R Z1760 u100 100),Z5102,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2586 49),Z5693,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z353,(R Z4012 u100 100),(R Z6902 u80 80),Z353⟩,⟨Z1180,Z4755,Z7808,Z1180⟩,⟨(R u39 (R Z2003 u35 35) 39),Z5242,(R u39 (R Z2003 u35 35) 39),(R u39 (R Z2003 u35 35) 39)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6000,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z502,Z4167,(R Z7199 u80 80),Z502⟩,⟨Z1370,(R Z4867 u100 100),Z1370,Z1370⟩,⟨(R u108 Z2225 108),(R (R Z5368 u20 20) u84 84),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z6260 u35 35),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3542,(R Z6536 u35 35),(R u65 Z31 65)⟩,⟨(R Z719 u80 80),(R Z4381 u100 100),(R (R Z7444 u35 35) u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5014 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2472 108),(R Z5550 u100 100),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,Z6773,(R u65 Z239 65)⟩,⟨(R Z983 u84 84),Z4603,Z7662,(R Z983 u84 84)⟩,⟨(R Z1844 u44 44),(R Z5138 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2682 49),(R Z5741 u126 126),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z372,Z4054,(R Z7001 u35 35),Z372⟩,⟨(R u56 Z1210 56),(R Z4782 u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2046 56),(R Z5271 u100 100),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z2987 124),Z6050,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z524,Z4203,(R Z7260 u35 35),Z524⟩,⟨Z1410,(R Z4911 u100 100),Z1410,Z1410⟩,⟨(R u45 Z2297 45),(R (R Z5407 u20 20) u84 84),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3335,(R Z6309 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R Z6578 u35 35),(R u65 Z64 65)⟩,⟨(R Z774 u80 80),Z4448,(R Z7474 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),(R Z5056 u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),(R Z5598 u100 100),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z287,Z3857,Z6824,Z287⟩,⟨Z1108,(R Z4686 u126 126),(R Z7701 u35 35),Z1108⟩,⟨Z1947,Z5172,Z1947,Z1947⟩,⟨(R Z2783 u120 120),Z5796,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z402,Z4088,(R Z7080 u80 80),Z402⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z4803 u100 100),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u109 Z2122 109),(R (R Z5318 u20 20) u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3037,Z6130,Z3037,Z3037⟩⟩,⟨⟨Z555,Z4236,(R Z7303 u80 80),Z555⟩,⟨Z1451,Z4932,Z1451,Z1451⟩,⟨(R u109 Z2320 109),Z5448,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3392,(R Z6344 u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,Z6654,(R u65 Z115 65)⟩,⟨Z792,(R Z4508 u126 126),Z7523,Z792⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5077 u20 20) u84 84),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2532 49),Z5642,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3976,(R Z6852 u35 35),(R u39 Z310 39)⟩,⟨Z1142,(R (R Z4735 u20 20) u84 84),Z7757,Z1142⟩,⟨Z1967,(R (R (R Z5206 u20 20) u84 84) u126 126),Z1967,Z1967⟩,⟨(R (R Z2837 u103 103) u120 120),Z5962,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z471,Z4130,(R Z7179 u35 35),Z471⟩,⟨Z1327,Z4838,Z1327,Z1327⟩,⟨Z2180,(R (R (R Z5342 u20 20) u84 84) u100 100),Z2180,Z2180⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6198 u35 35),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z576,(R (R Z4272 u20 20) u84 84),(R Z7362 u35 35),Z576⟩,⟨(R u93 Z1485 93),Z4957,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),(R Z5479 u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3455,Z6418,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,Z6480,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4328,(R Z7423 u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),Z4991,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2411 109),(R Z5530 u126 126),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z178,Z3721,Z6748,Z178⟩,⟨(R Z931 u84 84),(R Z4556 u100 100),(R Z7634 u35 35),(R Z931 u84 84)⟩,⟨Z1811,(R Z5113 u126 126),Z1811,Z1811⟩,⟨(R u113 Z2603 113),(R Z5710 u100 100),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z357,Z4028,(R Z6932 u80 80),Z357⟩,⟨Z1193,Z4759,Z7835,Z1193⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5249,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u56 Z2859 56),Z6012,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z506,(R Z4182 u126 126),Z7228,Z506⟩,⟨Z1390,Z4875,Z1390,Z1390⟩,⟨Z2235,(R (R (R Z5375 u20 20) u84 84) u100 100),Z2235,Z2235⟩,⟨(R u64 (R u56 Z3279 56) 64),Z6272,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,Z6546,(R u1 Z36 1)⟩,⟨Z724,Z4400,(R Z7449 u80 80),Z724⟩,⟨(R u29 Z1565 29),(R Z5020 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),Z5558,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z262,Z3793,(R Z6782 u80 80),Z262⟩,⟨Z988,Z4619,Z7675,Z988⟩,⟨(R u109 Z1906 109),Z5143,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),(R Z5752 u126 126),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z380,(R (R Z4060 u20 20) u84 84),Z7027,Z380⟩,⟨(R u56 Z1217 56),(R (R Z4786 u20 20) u84 84),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2071,Z5279,Z2071,Z2071⟩,⟨Z3011,(R Z6068 u35 35),Z3011,Z3011⟩⟩,⟨⟨Z535,Z4210,Z7267,Z535⟩,⟨Z1414,Z4916,Z1414,Z1414⟩,⟨(R u45 Z2302 45),(R Z5421 u100 100),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,(R (R Z6313 u35 35) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R Z6586 u35 35),(R u65 Z68 65)⟩,⟨Z780,Z4466,(R Z7481 u80 80),Z780⟩,⟨Z1623,Z5061,Z1623,Z1623⟩,⟨(R u113 Z2520 113),Z5607,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z291,Z3874,Z6831,Z291⟩,⟨Z1118,Z4692,Z7719,Z1118⟩,⟨Z1951,Z5182,Z1951,Z1951⟩,⟨Z2787,(R Z5809 u126 126),Z2787,Z2787⟩⟩,⟨⟨Z406,Z4103,Z7132,Z406⟩,⟨(R u93 Z1286 93),Z4815,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2145,(R (R (R Z5325 u20 20) u84 84) u126 126),Z2145,Z2145⟩,⟨(R u124 Z3080 124),Z6146,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z560,Z4251,(R Z7334 u35 35),Z560⟩,⟨(R Z1460 u84 84),(R (R Z4938 u20 20) u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2324 109),Z5458,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,Z6362,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3679,Z6664,(R u65 Z125 65)⟩,⟨Z796,Z4520,Z7541,Z796⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5082 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),(R Z5653 u100 100),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z328,Z3983,Z6858,Z328⟩,⟨Z1146,Z4739,(R Z7771 u35 35),Z1146⟩,⟨Z1972,(R Z5212 u100 100),Z1972,Z1972⟩,⟨(R u56 Z2843 56),(R Z5970 u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z480,Z4139,Z7184,Z480⟩,⟨Z1336,(R Z4847 u126 126),Z1336,Z1336⟩,⟨(R (R Z2210 u35 35) u44 44),(R (R (R Z5350 u20 20) u84 84) u126 126),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3183,Z6210,Z3183,Z3183⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4280 u20 20) u84 84),(R Z7368 u35 35),(R Z588 u44 44)⟩,⟨(R u93 Z1489 93),(R Z4964 u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R Z5497 u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3462,Z6430,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,Z6496,(R u65 Z23 65)⟩,⟨Z682,Z4350,(R Z7429 u80 80),Z682⟩,⟨(R u29 Z1510 29),Z5001,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2424 109),Z5535,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3735,Z6756,(R (R Z192 u84 84) u100 100)⟩,⟨Z936,(R (R Z4582 u100 100) u126 126),Z7647,Z936⟩,⟨(R Z1815 u100 100),Z5121,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2613 113),(R Z5716 u100 100),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z361,(R Z4043 u126 126),(R Z6938 u80 80),Z361⟩,⟨Z1198,Z4767,Z1198,Z1198⟩,⟨(R u39 Z2037 39),(R Z5258 u100 100),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2933 113),Z6020,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z510,Z4188,(R Z7239 u35 35),Z510⟩,⟨Z1396,(R Z4903 u126 126),Z1396,Z1396⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R (R Z5381 u20 20) u84 84) u100 100),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3318,Z6280,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,Z6554,(R u1 Z40 1)⟩,⟨Z746,Z4422,(R (R Z7456 u35 35) u80 80),Z746⟩,⟨(R u29 Z1569 29),Z5036,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),(R Z5575 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z270,Z3823,(R Z6787 u80 80),Z270⟩,⟨(R u93 Z1076 93),Z4655,Z7680,(R u93 Z1076 93)⟩,⟨Z1928,(R Z5151 u100 100),Z1928,Z1928⟩,⟨(R u56 Z2748 56),(R Z5768 u100 100),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z386,Z4074,(R Z7059 u35 35),Z386⟩,⟨Z1230,(R (R Z4790 u20 20) u84 84),Z1230,Z1230⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5301 u126 126),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z3026 124),Z6082,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z542,(R Z4216 u100 100),Z7284,Z542⟩,⟨(R (R Z1437 u20 20) u60 60),Z4922,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2309 45),(R Z5429 u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3359,(R Z6318 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3620,(R Z6596 u35 35),Z87⟩,⟨Z784,(R Z4474 u100 100),Z7502,Z784⟩,⟨Z1627,Z5067,Z1627,Z1627⟩,⟨(R u49 Z2524 49),Z5618,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z295,Z3878,(R Z6839 u35 35),Z295⟩,⟨Z1124,Z4706,(R Z7736 u35 35),Z1124⟩,⟨Z1957,(R (R Z5194 u20 20) u84 84),Z1957,Z1957⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z5852 u126 126),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4118,Z7146,(R u65 Z441 65)⟩,⟨(R u93 Z1299 93),(R Z4824 u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2159 u44 44),(R (R (R Z5330 u20 20) u84 84) u100 100),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3087 124),Z6156,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z564,(R (R Z4257 u20 20) u84 84),Z7345,Z564⟩,⟨(R u29 Z1471 29),(R (R (R Z4942 u20 20) u84 84) u100 100),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2329,(R Z5464 u100 100),Z2329,Z2329⟩,⟨Z3427,Z6382,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,Z6680,(R u65 Z129 65)⟩,⟨Z803,Z4530,Z7552,Z803⟩,⟨Z1712,Z5090,Z1712,Z1712⟩,⟨(R u113 Z2556 113),Z5658,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z340,Z3995,Z6869,Z340⟩,⟨Z1155,Z4744,(R Z7782 u35 35),Z1155⟩,⟨Z1976,(R Z5225 u100 100),Z1976,Z1976⟩,⟨(R u56 Z2847 56),Z5980,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z489,Z4147,(R Z7190 u80 80),Z489⟩,⟨Z1355,Z4854,Z1355,Z1355⟩,⟨(R (R Z2214 u35 35) u44 44),(R (R Z5356 u20 20) u84 84),(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨(R Z3258 u128 128),(R Z6234 u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4292 u20 20) u84 84),Z7375,(R u108 Z595 108)⟩,⟨(R u93 Z1493 93),(R Z4969 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),(R Z5508 u126 126),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3467,Z6450,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z6462,(R u1 Z5 1)⟩,⟨(R u108 Z607 108),(R (R (R Z4307 u20 20) u84 84) u126 126),(R Z7403 u80 80),(R u108 Z607 108)⟩,⟨(R u93 Z1498 93),Z4979,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5516,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3710,Z6696,(R Z162 u20 20)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4536,Z7578,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,Z5097,Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R Z5678 u126 126),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4007,Z6876,(R Z350 u103 103)⟩,⟨Z1170,Z4751,Z7803,Z1170⟩,⟨(R u39 (R Z2000 u35 35) 39),Z5235,(R u39 (R Z2000 u35 35) 39),(R u39 (R Z2000 u35 35) 39)⟩,⟨(R u56 Z2852 56),(R Z5994 u35 35),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z497,Z4156,(R Z7196 u80 80),Z497⟩,⟨Z1360,(R Z4862 u100 100),Z1360,Z1360⟩,⟨(R u108 Z2220 108),(R (R Z5364 u20 20) u84 84),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6254,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3538,Z6514,(R u65 Z28 65)⟩,⟨Z714,Z4376,(R Z7439 u80 80),Z714⟩,⟨(R u93 Z1532 93),Z5007,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u64 Z2455 64),(R Z5545 u100 100),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,Z6769,(R u65 Z227 65)⟩,⟨Z962,Z4595,(R Z7656 u35 35),Z962⟩,⟨Z1837,Z5132,Z1837,Z1837⟩,⟨Z2628,Z5732,Z2628,Z2628⟩⟩,⟨⟨Z367,Z4050,Z6947,Z367⟩,⟨Z1204,(R Z4774 u100 100),Z1204,Z1204⟩,⟨Z2043,Z5267,Z2043,Z2043⟩,⟨Z2965,(R Z6042 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z518,Z4195,Z7255,Z518⟩,⟨Z1407,Z4908,Z1407,Z1407⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z5402 u20 20) u84 84),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3326,(R Z6298 u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3581,Z6564,(R u1 Z45 1)⟩,⟨(R Z771 u80 80),(R Z4431 u100 100),(R Z7463 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1590 93),Z5046,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),Z5587,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z284,Z3852,Z6798,Z284⟩,⟨Z1095,Z4671,(R Z7697 u35 35),Z1095⟩,⟨Z1943,Z5159,Z1943,Z1943⟩,⟨Z2779,(R (R Z5781 u100 100) u126 126),Z2779,Z2779⟩⟩,⟨⟨Z398,(R Z4083 u100 100),(R Z7074 u80 80),Z398⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z4798 u20 20) u84 84),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u109 Z2110 109),(R (R Z5315 u20 20) u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3032 124),Z6114,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z548,Z4231,(R Z7299 u80 80),Z548⟩,⟨Z1445,(R Z4927 u100 100),Z1445,Z1445⟩,⟨(R u109 Z2317 109),Z5438,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3382,(R Z6332 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3652,Z6616,(R u1 Z99 1)⟩,⟨Z789,Z4495,Z7509,Z789⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5074 u20 20) u84 84),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2529 49),Z5637,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3885,(R Z6848 u35 35),Z300⟩,⟨Z1137,(R Z4732 u126 126),Z7744,Z1137⟩,⟨Z1964,(R (R Z5201 u20 20) u84 84),Z1964,Z1964⟩,⟨(R (R Z2834 u103 103) u120 120),Z5954,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z459,Z4124,Z7165,Z459⟩,⟨Z1321,Z4831,Z1321,Z1321⟩,⟨(R u108 Z2175 108),(R (R Z5339 u20 20) u84 84),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6186,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z570,(R (R Z4266 u20 20) u84 84),Z7356,Z570⟩,⟨(R u29 Z1478 29),(R (R Z4951 u20 20) u84 84),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2334 45),Z5474,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3451,Z6412,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3498,Z6474,(R u1 Z14 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4322,(R Z7409 u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),Z4985,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z5522 u100 100),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3716,(R Z6733 u80 80),(R Z166 u20 20)⟩,⟨Z926,Z4550,Z7607,Z926⟩,⟨(R Z1761 u100 100),Z5104,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2588 49),(R Z5696 u126 126),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z354,Z4016,Z6909,Z354⟩,⟨Z1181,Z4756,Z7809,Z1181⟩,⟨Z2030,(R Z5245 u126 126),Z2030,Z2030⟩,⟨(R u56 Z2856 56),Z6006,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z503,Z4168,(R Z7200 u80 80),Z503⟩,⟨Z1380,Z4869,Z1380,Z1380⟩,⟨Z2229,(R (R (R Z5371 u20 20) u84 84) u126 126),Z2229,Z2229⟩,⟨(R u64 (R u56 Z3273 56) 64),Z6262,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,Z6537,(R u65 Z32 65)⟩,⟨(R Z720 u80 80),(R Z4382 u100 100),(R Z7445 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5015 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z5552,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z244,Z3765,Z6774,Z244⟩,⟨(R Z984 u84 84),(R Z4614 u126 126),Z7663,(R Z984 u84 84)⟩,⟨Z1871,Z5139,Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z5742,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z377,Z4055,(R Z7004 u35 35),Z377⟩,⟨(R u56 Z1211 56),Z4783,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2048,(R Z5272 u100 100),Z2048,Z2048⟩,⟨(R u124 Z2988 124),Z6054,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z531,Z4204,(R Z7261 u35 35),Z531⟩,⟨Z1411,Z4912,Z1411,Z1411⟩,⟨(R u45 Z2298 45),(R (R (R Z5410 u20 20) u84 84) u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3337,(R Z6310 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R Z6580 u35 35),(R u65 Z65 65)⟩,⟨Z776,Z4451,(R Z7475 u80 80),Z776⟩,⟨(R u93 Z1594 93),(R (R Z5057 u20 20) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),Z5601,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z288,Z3861,Z6825,Z288⟩,⟨Z1111,(R Z4687 u126 126),Z7706,Z1111⟩,⟨Z1948,(R Z5176 u126 126),Z1948,Z1948⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z5800 u126 126),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z403 u80 80),Z4094,Z7087,(R Z403 u80 80)⟩,⟨Z1254,Z4804,Z1254,Z1254⟩,⟨(R u109 Z2128 109),(R (R Z5320 u20 20) u84 84),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3042,(R Z6134 u35 35),Z3042,Z3042⟩⟩,⟨⟨Z556,(R Z4246 u126 126),(R Z7305 u80 80),Z556⟩,⟨(R u124 Z1452 124),(R Z4935 u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2321 109),(R Z5452 u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3393,Z6350,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3674,Z6656,(R u65 Z116 65)⟩,⟨Z793,Z4511,(R Z7531 u35 35),Z793⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5078 u20 20) u84 84) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),(R Z5645 u126 126),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z314,Z3978,(R Z6853 u35 35),Z314⟩,⟨Z1143,Z4736,Z7759,Z1143⟩,⟨Z1968,(R (R Z5207 u20 20) u84 84),Z1968,Z1968⟩,⟨(R (R Z2838 u103 103) u120 120),Z5964,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z472,Z4134,Z7180,Z472⟩,⟨Z1328,(R Z4839 u100 100),Z1328,Z1328⟩,⟨Z2182,(R (R Z5345 u20 20) u84 84),Z2182,Z2182⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6200 u35 35),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z577,(R (R (R Z4274 u20 20) u84 84) u100 100),(R Z7364 u35 35),Z577⟩,⟨(R u93 Z1486 93),Z4959,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),Z5480,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3456,Z6420,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z6482,(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4332 u100 100),(R (R Z7425 u35 35) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),Z4995,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),Z5531,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z189 u100 100),Z3722,(R Z6749 u80 80),(R Z189 u100 100)⟩,⟨(R Z932 u84 84),(R Z4564 u100 100),Z7635,(R Z932 u84 84)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5114,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2604 113),(R Z5711 u100 100),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z358,Z4030,(R Z6934 u80 80),Z358⟩,⟨Z1195,Z4761,Z7844,Z1195⟩,⟨(R u39 Z2034 39),Z5253,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6014,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z507,(R Z4183 u126 126),Z7230,Z507⟩,⟨Z1392,Z4884,Z1392,Z1392⟩,⟨Z2241,(R (R (R Z5376 u20 20) u84 84) u100 100),Z2241,Z2241⟩,⟨(R u64 Z3280 64),Z6274,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,Z6548,(R u1 Z37 1)⟩,⟨Z729,Z4403,(R Z7451 u80 80),Z729⟩,⟨(R u29 Z1566 29),Z5022,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),Z5566,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z263,Z3794,(R Z6783 u80 80),Z263⟩,⟨Z1042,Z4620,Z7676,Z1042⟩,⟨(R Z1920 u103 103),(R Z5146 u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2726 113),(R Z5756 u100 100),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z382,Z4062,Z7029,Z382⟩,⟨(R u56 Z1221 56),(R (R Z4787 u20 20) u84 84),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z5283 u126 126),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨Z3018,Z6070,Z3018,Z3018⟩⟩,⟨⟨Z536,Z4211,Z7268,Z536⟩,⟨Z1416,(R Z4919 u126 126),Z1416,Z1416⟩,⟨(R u45 Z2303 45),Z5422,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3353,(R (R Z6314 u35 35) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R Z6588 u35 35),(R u65 Z69 65)⟩,⟨Z781,Z4470,(R Z7484 u80 80),Z781⟩,⟨(R u64 Z1624 64),Z5062,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2521 113),(R Z5610 u100 100),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z292,Z3875,Z6833,Z292⟩,⟨Z1119,(R Z4702 u126 126),Z7723,Z1119⟩,⟨Z1953,Z5186,Z1953,Z1953⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z5816 u126 126),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4114 u126 126),(R Z7137 u35 35),(R u1 Z408 1)⟩,⟨(R u93 Z1287 93),(R Z4816 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,(R (R Z5327 u20 20) u84 84),Z2156,Z2156⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6148,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z561,Z4252,Z7337,Z561⟩,⟨(R u29 Z1468 29),(R (R Z4939 u20 20) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z5459,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3418,(R Z6366 u35 35),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,Z6668,(R u65 Z126 65)⟩,⟨Z797,Z4526,Z7542,Z797⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5083 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),Z5654,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z331,Z3984,Z6859,Z331⟩,⟨Z1147,Z4740,(R Z7772 u35 35),Z1147⟩,⟨Z1973,Z5213,Z1973,Z1973⟩,⟨(R u56 Z2844 56),(R Z5972 u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z483,Z4143,Z7185,Z483⟩,⟨Z1345,(R Z4849 u100 100),Z1345,Z1345⟩,⟨(R (R Z2211 u35 35) u44 44),(R (R Z5352 u20 20) u84 84),(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,⟨Z3211,Z6212,Z3211,Z3211⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4286 u20 20) u84 84),Z7371,(R Z591 u44 44)⟩,⟨(R u93 Z1490 93),Z4965,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),Z5498,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3463,Z6432,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R Z6498 u35 35),(R u65 Z24 65)⟩,⟨Z693,Z4351,(R Z7430 u80 80),Z693⟩,⟨(R u93 Z1527 93),(R Z5002 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,Z5536,Z2435,Z2435⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3737,Z6759,(R (R Z193 u84 84) u100 100)⟩,⟨Z954,(R (R Z4583 u100 100) u126 126),Z7648,Z954⟩,⟨(R Z1817 u103 103),(R Z5125 u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),Z5719,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z362,(R Z4044 u126 126),(R Z6940 u80 80),Z362⟩,⟨Z1199,(R (R Z4768 u20 20) u84 84),Z1199,Z1199⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5259,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2934 113),Z6024,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z511,(R (R Z4190 u20 20) u84 84),Z7240,Z511⟩,⟨Z1402,Z4904,Z1402,Z1402⟩,⟨(R u108 Z2275 108),(R (R Z5384 u20 20) u84 84),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3319,Z6286,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,Z6556,(R u1 Z41 1)⟩,⟨Z747,Z4424,(R (R Z7457 u35 35) u80 80),Z747⟩,⟨(R u93 Z1580 93),(R Z5040 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),Z5576,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z275,Z3830,(R Z6788 u80 80),Z275⟩,⟨(R u93 Z1077 93),(R Z4666 u126 126),(R Z7688 u35 35),(R u93 Z1077 93)⟩,⟨Z1935,(R Z5152 u100 100),Z1935,Z1935⟩,⟨(R u56 Z2749 56),(R (R Z5772 u100 100) u126 126),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z389,Z4075,Z7064,Z389⟩,⟨Z1235,(R (R Z4792 u20 20) u84 84),Z1235,Z1235⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z5302,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u124 Z3028 124),Z6086,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z543,Z4219,Z7285,Z543⟩,⟨(R (R Z1438 u20 20) u60 60),Z4923,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2312 45),Z5430,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3372,(R Z6326 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z6606,Z88⟩,⟨Z785,(R Z4475 u100 100),(R Z7503 u35 35),Z785⟩,⟨Z1637,Z5068,Z1637,Z1637⟩,⟨(R u49 Z2525 49),Z5619,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z296,Z3879,Z6843,Z296⟩,⟨Z1132,Z4707,(R Z7737 u35 35),Z1132⟩,⟨Z1960,(R (R Z5196 u20 20) u84 84),Z1960,Z1960⟩,⟨(R u39 Z2801 39),(R Z5862 u126 126),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z446 65),Z4119,Z7147,(R u65 Z446 65)⟩,⟨Z1304,Z4825,Z1304,Z1304⟩,⟨(R u108 Z2164 108),(R (R Z5331 u20 20) u84 84),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6170,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z565,(R (R Z4258 u20 20) u84 84),Z7348,Z565⟩,⟨(R u29 Z1474 29),(R (R Z4943 u20 20) u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),(R Z5467 u100 100),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3430,Z6386,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,Z6681,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4531,Z7553,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,Z5091,Z1723,Z1723⟩,⟨(R u113 Z2557 113),(R Z5661 u126 126),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z343,Z3996,Z6870,Z343⟩,⟨Z1158,Z4745,(R Z7783 u35 35),Z1158⟩,⟨(R u39 Z1987 39),Z5228,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z5982,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z491,Z4148,(R Z7191 u80 80),Z491⟩,⟨Z1356,(R Z4857 u126 126),Z1356,Z1356⟩,⟨(R Z2215 u35 35),(R (R Z5357 u20 20) u84 84),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R Z3259 u128 128),(R Z6236 u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4294 u20 20) u84 84),Z7383,(R u108 Z600 108)⟩,⟨(R u93 Z1494 93),Z4973,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,(R Z5511 u100 100),Z2382,Z2382⟩,⟨Z3469,Z6454,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z6464,(R u1 Z8 1)⟩,⟨(R u108 Z611 108),(R (R Z4310 u20 20) u84 84),(R Z7405 u80 80),(R u108 Z611 108)⟩,⟨(R u93 Z1499 93),Z4980,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),(R Z5519 u126 126),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z163,Z3712,Z6714,Z163⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4546 u126 126),(R Z7579 u35 35),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,(R Z5100 u126 126),Z1756,Z1756⟩,⟨(R u49 Z2577 49),Z5687,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4008,(R Z6886 u80 80),(R Z351 u103 103)⟩,⟨Z1172,(R (R Z4752 u20 20) u84 84),Z7804,Z1172⟩,⟨(R u39 Z2001 39),Z5236,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 Z2853 56),(R Z5996 u35 35),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z498,Z4163,(R Z7197 u80 80),Z498⟩,⟨Z1368,(R Z4863 u100 100),Z1368,Z1368⟩,⟨(R u108 Z2223 108),(R (R Z5366 u20 20) u84 84),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u64 Z3267 64),Z6256,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3539,(R Z6533 u35 35),(R u65 Z29 65)⟩,⟨Z715,Z4378,(R Z7440 u80 80),Z715⟩,⟨(R u93 Z1534 93),(R Z5010 u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2457 u44 44),(R Z5546 u100 100),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R Z6770 u35 35),(R u65 Z232 65)⟩,⟨Z979,Z4596,(R Z7658 u35 35),Z979⟩,⟨(R (R Z1840 u35 35) u44 44),(R Z5136 u126 126),(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z5736 u126 126),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z370,Z4051,Z6951,Z370⟩,⟨(R u56 Z1205 56),Z4775,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2044 56),(R Z5268 u100 100),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2970 u60 60),(R Z6043 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z519,Z4200,(R Z7257 u35 35),Z519⟩,⟨Z1408,Z4909,Z1408,Z1408⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z5403 u20 20) u84 84),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3328,(R Z6302 u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3582,(R Z6570 u35 35),(R u65 Z62 65)⟩,⟨(R Z772 u80 80),Z4435,(R Z7464 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5049 u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),Z5593,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z285,Z3854,Z6814,Z285⟩,⟨Z1096,Z4672,(R Z7699 u35 35),Z1096⟩,⟨Z1945,(R Z5163 u126 126),Z1945,Z1945⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z5782 u100 100),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4084 u100 100),(R Z7076 u80 80),(R Z400 u80 80)⟩,⟨(R Z1251 u120 120),Z4800,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2116 109),(R (R Z5316 u20 20) u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3034 124),Z6118,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z550,Z4232,(R Z7301 u80 80),Z550⟩,⟨(R u124 Z1446 124),Z4928,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2318 109),(R Z5441 u126 126),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3384,(R Z6337 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3656,Z6617,(R u1 Z100 1)⟩,⟨Z790,(R Z4506 u126 126),Z7510,Z790⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5075 u20 20) u84 84),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2530 49),Z5638,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z308,Z3974,(R Z6850 u35 35),Z308⟩,⟨Z1140,Z4733,Z7746,Z1140⟩,⟨Z1965,(R (R Z5202 u20 20) u84 84),Z1965,Z1965⟩,⟨(R Z2835 u120 120),Z5958,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z465,(R (R Z4126 u20 20) u84 84),(R Z7173 u80 80),Z465⟩,⟨Z1322,Z4833,Z1322,Z1322⟩,⟨(R u108 Z2176 108),(R (R Z5340 u20 20) u84 84),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6190,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z571,(R (R Z4268 u20 20) u84 84),Z7357,Z571⟩,⟨(R u29 Z1483 29),Z4955,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),Z5475,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3452,(R Z6414 u35 35),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,Z6476,(R u1 Z16 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4326,(R (R Z7414 u35 35) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1504 29),(R Z4989 u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2398 45),Z5525,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3718,Z6742,(R Z167 u20 20)⟩,⟨Z927,Z4551,Z7618,Z927⟩,⟨(R Z1762 u100 100),Z5108,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2590 49),Z5697,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z355,Z4023,Z6912,Z355⟩,⟨Z1184,Z4757,Z7810,Z1184⟩,⟨(R u39 Z2031 39),Z5247,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6008,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z504,Z4171,Z7203,Z504⟩,⟨Z1383,Z4871,Z1383,Z1383⟩,⟨Z2231,(R (R Z5372 u20 20) u84 84),Z2231,Z2231⟩,⟨(R u64 Z3274 64),Z6264,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,Z6538,(R u65 Z34 65)⟩,⟨(R Z721 u80 80),(R Z4383 u100 100),(R Z7447 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5016 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),Z5553,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3767,Z6775,Z247⟩,⟨(R Z985 u84 84),(R Z4615 u126 126),Z7673,(R Z985 u84 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5141,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2713 113),(R Z5745 u126 126),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z378,Z4056,Z7011,Z378⟩,⟨Z1215,(R (R Z4784 u20 20) u84 84),Z1215,Z1215⟩,⟨(R u56 Z2049 56),(R (R Z5275 u100 100) u126 126),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z2997 u126 126),Z6062,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z533,Z4207,(R Z7262 u35 35),Z533⟩,⟨Z1412,Z4914,Z1412,Z1412⟩,⟨(R u45 Z2299 45),(R (R Z5411 u20 20) u84 84),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,(R Z6311 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,(R Z6582 u35 35),(R u65 Z66 65)⟩,⟨Z778,(R Z4462 u126 126),(R Z7477 u80 80),Z778⟩,⟨(R u93 Z1595 93),Z5058,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2518 113),Z5602,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z3866,Z6829,Z289⟩,⟨Z1114,(R Z4688 u126 126),Z7707,Z1114⟩,⟨Z1949,Z5177,Z1949,Z1949⟩,⟨(R Z2785 u126 126),(R Z5805 u126 126),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z404 u80 80),Z4095,(R Z7109 u35 35),(R Z404 u80 80)⟩,⟨(R u29 Z1255 29),Z4808,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,(R (R Z5321 u20 20) u84 84),Z2133,Z2133⟩,⟨Z3044,(R Z6136 u35 35),Z3044,Z3044⟩⟩,⟨⟨Z557,(R Z4247 u126 126),Z7308,Z557⟩,⟨(R u124 Z1455 124),Z4936,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2322 109),(R Z5454 u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3395,Z6354,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,Z6658,(R u65 Z117 65)⟩,⟨Z794,(R Z4516 u100 100),(R Z7534 u35 35),Z794⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5079 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),Z5646,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3979,(R Z6854 u35 35),(R u39 Z320 39)⟩,⟨Z1144,Z4737,Z7761,Z1144⟩,⟨Z1969,Z5208,Z1969,Z1969⟩,⟨(R u56 Z2841 56),Z5966,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z475,Z4136,Z7182,Z475⟩,⟨Z1330,Z4840,Z1330,Z1330⟩,⟨Z2187,(R (R Z5346 u20 20) u84 84),Z2187,Z2187⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6202,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z579,(R (R (R Z4275 u20 20) u84 84) u100 100),(R Z7365 u35 35),Z579⟩,⟨(R u93 Z1487 93),Z4960,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),Z5488,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3458,Z6426,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,Z6486,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4334,(R Z7426 u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),Z4997,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),(R Z5532 u100 100),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3724,Z6753,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z933 u84 84),(R Z4567 u100 100),Z7637,(R Z933 u84 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5116,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2605 113),(R Z5712 u100 100),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z359,Z4031,(R Z6936 u80 80),Z359⟩,⟨Z1196,Z4763,Z7846,Z1196⟩,⟨(R u39 Z2035 39),(R Z5256 u126 126),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u49 Z2895 49),Z6016,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z508,(R Z4184 u126 126),Z7233,Z508⟩,⟨Z1393,(R Z4896 u126 126),Z1393,Z1393⟩,⟨(R u108 Z2269 108),(R (R (R Z5377 u20 20) u84 84) u100 100),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z6276,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,Z6550,(R u1 Z38 1)⟩,⟨Z732,(R Z4415 u126 126),(R (R Z7453 u35 35) u80 80),Z732⟩,⟨(R u29 Z1567 29),(R Z5027 u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),(R Z5570 u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z267,Z3799,(R (R Z6784 u35 35) u80 80),Z267⟩,⟨(R u29 Z1044 29),Z4651,Z7678,(R u29 Z1044 29)⟩,⟨Z1924,Z5147,Z1924,Z1924⟩,⟨Z2731,(R (R Z5759 u100 100) u126 126),Z2731,Z2731⟩⟩,⟨⟨Z383,Z4070,(R Z7038 u80 80),Z383⟩,⟨(R Z1222 u20 20),(R (R Z4788 u20 20) u84 84),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R (R Z2078 u100 100) u103 103),Z5284,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R Z3020 u60 60),Z6078,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z537,Z4212,Z7278,Z537⟩,⟨Z1419,Z4920,Z1419,Z1419⟩,⟨(R u45 Z2306 45),Z5424,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3355,(R (R Z6315 u35 35) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R Z6589 u35 35),(R u65 Z70 65)⟩,⟨Z782,Z4471,(R Z7486 u80 80),Z782⟩,⟨(R u64 Z1625 64),(R Z5063 u100 100),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2522,(R (R Z5615 u100 100) u126 126),Z2522,Z2522⟩⟩,⟨⟨Z293,Z3876,Z6834,Z293⟩,⟨Z1121,(R Z4703 u126 126),Z7725,Z1121⟩,⟨Z1954,(R Z5192 u126 126),Z1954,Z1954⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z5841 u126 126),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4115 u126 126),(R Z7139 u35 35),(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),Z4817,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2157 u44 44),(R (R Z5328 u20 20) u84 84),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3082 124),Z6150,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z562,(R (R Z4254 u20 20) u84 84),Z7339,Z562⟩,⟨(R u29 Z1469 29),(R (R Z4940 u20 20) u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),(R Z5462 u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3420,(R Z6368 u35 35),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,Z6674,(R u65 Z127 65)⟩,⟨Z799,Z4527,Z7543,Z799⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5086 u20 20) u84 84) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),Z5656,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z332,(R (R Z3986 u20 20) u84 84),Z6860,Z332⟩,⟨Z1148,(R Z4741 u100 100),(R Z7773 u35 35),Z1148⟩,⟨Z1974,(R Z5220 u126 126),Z1974,Z1974⟩,⟨(R u64 (R u56 Z2845 56) 64),Z5974,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z486,Z4144,(R Z7188 u80 80),Z486⟩,⟨Z1347,Z4850,Z1347,Z1347⟩,⟨(R Z2212 u44 44),(R (R (R Z5353 u20 20) u84 84) u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 Z3216 64),Z6214,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z593,(R (R Z4288 u20 20) u84 84),Z7372,Z593⟩,⟨(R u93 Z1491 93),Z4967,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),(R Z5501 u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3464,Z6434,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,(R Z6500 u35 35),(R u65 Z25 65)⟩,⟨Z694,(R Z4362 u126 126),(R Z7432 u80 80),Z694⟩,⟨(R u93 Z1528 93),Z5003,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2444,(R Z5540 u126 126),Z2444,Z2444⟩⟩,⟨⟨(R u1 Z195 1),Z3738,Z6760,(R u1 Z195 1)⟩,⟨(R Z957 u20 20),(R (R Z4584 u100 100) u126 126),(R Z7652 u35 35),(R Z957 u20 20)⟩,⟨Z1830,Z5126,Z1830,Z1830⟩,⟨(R u113 Z2615 113),Z5720,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z364,Z4046,(R Z6941 u80 80),Z364⟩,⟨Z1200,Z4770,Z1200,Z1200⟩,⟨(R u39 Z2039 39),Z5262,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2939 113),Z6030,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z512,(R (R Z4191 u20 20) u84 84),Z7243,Z512⟩,⟨Z1403,(R (R Z4905 u20 20) u84 84),Z1403,Z1403⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z5385 u20 20) u84 84),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3320,Z6288,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3577,Z6557,(R u1 Z42 1)⟩,⟨Z748,Z4426,(R (R Z7458 u35 35) u80 80),Z748⟩,⟨(R u93 Z1581 93),Z5041,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),(R Z5579 u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z276,Z3842,(R Z6789 u80 80),Z276⟩,⟨(R u93 Z1082 93),(R Z4667 u126 126),Z7689,(R u93 Z1082 93)⟩,⟨Z1936,(R (R Z5155 u100 100) u126 126),Z1936,Z1936⟩,⟨(R u56 Z2750 56),(R Z5773 u100 100),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z391,Z4078,(R Z7070 u80 80),Z391⟩,⟨Z1241,(R (R Z4793 u20 20) u84 84),Z1241,Z1241⟩,⟨(R (R Z2082 u100 100) u120 120),Z5306,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u124 Z3029 124),Z6089,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z544,Z4220,(R Z7296 u80 80),Z544⟩,⟨Z1440,Z4924,Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z5432,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3373,(R Z6328 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,Z6608,(R u1 Z89 1)⟩,⟨Z786,Z4479,Z7504,Z786⟩,⟨Z1643,(R Z5071 u126 126),Z1643,Z1643⟩,⟨(R u49 Z2526 49),(R Z5623 u126 126),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z297,Z3881,Z6844,Z297⟩,⟨Z1133,Z4708,(R Z7738 u35 35),Z1133⟩,⟨Z1961,(R (R Z5197 u20 20) u84 84),Z1961,Z1961⟩,⟨(R u39 Z2807 39),(R Z5868 u126 126),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z447 65),Z4120,Z7148,(R u65 Z447 65)⟩,⟨Z1307,Z4827,Z1307,Z1307⟩,⟨(R u108 Z2166 108),(R (R Z5334 u20 20) u84 84),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z6174 u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z566,(R (R Z4260 u20 20) u84 84),Z7349,Z566⟩,⟨(R u29 Z1475 29),(R (R Z4946 u20 20) u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),(R Z5468 u100 100),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3433,Z6402,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,Z3688,Z6682,Z139⟩,⟨(R u49 (R u1 Z846 1) 49),Z4532,Z7559,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1727,Z5093,Z1727,Z1727⟩,⟨(R u113 Z2558 113),(R Z5666 u100 100),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z347,Z3998,Z6871,Z347⟩,⟨Z1160,Z4746,(R Z7785 u35 35),Z1160⟩,⟨(R u39 Z1993 39),Z5229,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z5984,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z492,(R Z4151 u100 100),(R Z7192 u80 80),Z492⟩,⟨Z1357,Z4858,Z1357,Z1357⟩,⟨(R u108 Z2217 108),(R (R Z5358 u20 20) u84 84),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3260 u128 128),Z6242,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4295 u20 20) u84 84),Z7384,(R u108 Z601 108)⟩,⟨(R u93 Z1495 93),Z4974,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z5512,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3471,Z6456,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z6470,(R u1 Z9 1)⟩,⟨(R Z612 u80 80),(R (R Z4312 u20 20) u84 84),(R Z7406 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1501 29),(R Z4981 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z5520,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3713,(R Z6716 u80 80),(R Z164 u20 20)⟩,⟨(R Z906 u20 20),(R Z4547 u126 126),Z7592,(R Z906 u20 20)⟩,⟨(R Z1759 u100 100),Z5101,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2579 49),(R Z5691 u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4011 u100 100),Z6901,(R Z352 u103 103)⟩,⟨Z1177,Z4753,Z7806,Z1177⟩,⟨(R u39 (R Z2002 u35 35) 39),(R Z5237 u100 100),(R u39 (R Z2002 u35 35) 39),(R u39 (R Z2002 u35 35) 39)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z5998,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z500,Z4164,(R Z7198 u80 80),Z500⟩,⟨Z1369,(R (R Z4866 u100 100) u126 126),Z1369,Z1369⟩,⟨(R u108 Z2224 108),(R (R Z5367 u20 20) u84 84),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u64 Z3268 64),(R Z6258 u35 35),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,(R Z6534 u35 35),(R u65 Z30 65)⟩,⟨(R Z718 u80 80),Z4379,(R Z7442 u80 80),(R Z718 u80 80)⟩,⟨Z1553,Z5011,Z1553,Z1553⟩,⟨(R u108 Z2466 108),(R (R Z5549 u100 100) u126 126),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,Z6771,(R u65 Z233 65)⟩,⟨Z980,Z4599,Z7661,Z980⟩,⟨(R (R Z1842 u35 35) u44 44),Z5137,(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z5737,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z371,Z4052,Z6977,Z371⟩,⟨Z1209,Z4779,Z1209,Z1209⟩,⟨Z2045,(R Z5270 u100 100),Z2045,Z2045⟩,⟨(R u124 Z2976 124),Z6046,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z522,Z4202,(R Z7259 u35 35),Z522⟩,⟨Z1409,Z4910,Z1409,Z1409⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R (R Z5406 u20 20) u84 84) u126 126),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3333,(R Z6306 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,(R Z6572 u35 35),(R u65 Z63 65)⟩,⟨(R Z773 u80 80),Z4447,(R Z7466 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1592 93),Z5050,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),(R Z5596 u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z286,Z3855,(R Z6820 u35 35),Z286⟩,⟨Z1107,Z4675,(R Z7700 u35 35),Z1107⟩,⟨Z1946,Z5164,Z1946,Z1946⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z5788 u100 100) u126 126),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z401 u80 80),Z4087,(R Z7078 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1252 u84 84) u120 120),Z4802,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u109 Z2121 109),(R (R (R Z5317 u20 20) u84 84) u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3035 124),Z6122,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z551,Z4235,(R Z7302 u80 80),Z551⟩,⟨(R u124 Z1449 124),Z4930,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2319 109),(R Z5444 u100 100),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3385,(R Z6342 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3671,Z6620,(R u1 Z102 1)⟩,⟨Z791,(R Z4507 u126 126),Z7514,Z791⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5076 u20 20) u84 84),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2531 49),(R Z5641 u126 126),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u39 Z309 39),Z3975,(R Z6851 u35 35),(R u39 Z309 39)⟩,⟨Z1141,Z4734,Z7754,Z1141⟩,⟨Z1966,(R (R Z5203 u20 20) u84 84),Z1966,Z1966⟩,⟨(R (R Z2836 u103 103) u120 120),Z5960,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z469,(R (R Z4128 u20 20) u84 84),Z7177,Z469⟩,⟨Z1323,(R Z4836 u126 126),Z1323,Z1323⟩,⟨(R u108 Z2177 108),(R (R Z5341 u20 20) u84 84),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6194,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z573,(R (R Z4270 u20 20) u84 84),Z7358,Z573⟩,⟨(R u93 Z1484 93),(R Z4956 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),Z5476,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3454,(R Z6416 u35 35),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,Z6478,(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4327,(R Z7421 u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),Z4990,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z5526,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z172,Z3719,Z6744,Z172⟩,⟨(R Z930 u84 84),Z4552,Z7625,(R Z930 u84 84)⟩,⟨Z1763,Z5109,Z1763,Z1763⟩,⟨(R u113 Z2602 113),(R Z5708 u100 100),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z356,Z4027,Z6927,Z356⟩,⟨Z1190,(R Z4758 u100 100),Z7833,Z1190⟩,⟨(R u39 Z2032 39),(R Z5248 u100 100),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6010,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z505,Z4172,Z7207,Z505⟩,⟨Z1389,(R Z4874 u126 126),Z1389,Z1389⟩,⟨Z2232,(R (R (R Z5373 u20 20) u84 84) u100 100),Z2232,Z2232⟩,⟨(R u64 (R u56 Z3278 56) 64),Z6270,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z6545,Z35⟩,⟨Z722,(R Z4384 u100 100),(R Z7448 u80 80),Z722⟩,⟨(R u29 Z1564 29),(R (R Z5019 u100 100) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),(R Z5557 u126 126),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z261,Z3774,Z6777,Z261⟩,⟨(R Z986 u84 84),(R Z4616 u126 126),Z7674,(R Z986 u84 84)⟩,⟨(R u109 Z1905 109),Z5142,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),Z5746,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z379,(R (R Z4058 u20 20) u84 84),Z7022,Z379⟩,⟨(R u56 Z1216 56),(R (R Z4785 u20 20) u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2050 56),(R Z5276 u100 100),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2999,(R Z6066 u35 35),Z2999,Z2999⟩⟩,⟨⟨Z534,Z4208,(R Z7263 u35 35),Z534⟩,⟨Z1413,Z4915,Z1413,Z1413⟩,⟨(R u45 Z2301 45),(R (R (R Z5417 u20 20) u84 84) u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3351,(R Z6312 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,(R Z6584 u35 35),(R u65 Z67 65)⟩,⟨Z779,(R Z4463 u126 126),(R Z7479 u80 80),Z779⟩,⟨Z1606,Z5059,Z1606,Z1606⟩,⟨(R u113 Z2519 113),(R Z5606 u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z290,Z3868,(R Z6830 u35 35),Z290⟩,⟨Z1117,Z4691,Z7708,Z1117⟩,⟨Z1950,(R Z5181 u126 126),Z1950,Z1950⟩,⟨(R (R Z2786 u120 120) u126 126),Z5806,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z405 u80 80),Z4099,Z7124,(R Z405 u80 80)⟩,⟨(R u93 Z1281 93),(R Z4811 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,(R (R Z5322 u20 20) u84 84),Z2136,Z2136⟩,⟨Z3051,Z6138,Z3051,Z3051⟩⟩,⟨⟨Z559,(R Z4248 u126 126),Z7312,Z559⟩,⟨(R u124 Z1458 124),(R (R Z4937 u20 20) u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2323 109),Z5455,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3399,Z6356,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,Z6660,(R u65 Z118 65)⟩,⟨Z795,Z4519,Z7540,Z795⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5081 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),(R Z5652 u126 126),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z321,Z3980,Z6857,Z321⟩,⟨Z1145,Z4738,(R Z7770 u35 35),Z1145⟩,⟨Z1971,Z5211,Z1971,Z1971⟩,⟨(R u64 (R u56 Z2842 56) 64),Z5968,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z478,Z4138,Z7183,Z478⟩,⟨Z1335,Z4844,Z1335,Z1335⟩,⟨Z2189,(R (R Z5347 u20 20) u84 84),Z2189,Z2189⟩,⟨(R u64 Z3169 64),Z6204,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z582,(R (R (R Z4276 u20 20) u84 84) u100 100),(R Z7366 u35 35),Z582⟩,⟨(R u93 Z1488 93),Z4961,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R Z5492 u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,Z6428,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,Z6493,(R u65 Z22 65)⟩,⟨Z671,Z4336,(R Z7428 u80 80),Z671⟩,⟨(R u29 Z1509 29),(R Z5000 u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z5533,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3733,(R Z6755 u35 35),(R (R Z191 u84 84) u100 100)⟩,⟨Z934,(R Z4568 u100 100),(R Z7643 u35 35),Z934⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5117 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z5715 u100 100) u126 126),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z360,(R Z4042 u126 126),(R (R Z6937 u35 35) u80 80),Z360⟩,⟨Z1197,(R Z4766 u126 126),Z1197,Z1197⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5257,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2927 113),Z6017,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z509,Z4187,Z7234,Z509⟩,⟨Z1394,Z4897,Z1394,Z1394⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R (R (R Z5380 u20 20) u84 84) u100 100) u126 126),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3317,Z6278,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,Z6552,(R u1 Z39 1)⟩,⟨Z745,Z4420,(R (R Z7455 u35 35) u80 80),Z745⟩,⟨(R u29 Z1568 29),Z5028,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),Z5571,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z269,Z3800,(R Z6785 u80 80),Z269⟩,⟨(R u93 Z1070 93),Z4652,Z7679,(R u93 Z1070 93)⟩,⟨Z1925,(R Z5150 u100 100),Z1925,Z1925⟩,⟨Z2734,(R Z5760 u100 100),Z2734,Z2734⟩⟩,⟨⟨Z385,Z4071,(R Z7053 u80 80),Z385⟩,⟨Z1229,(R (R (R Z4789 u20 20) u84 84) u100 100),Z1229,Z1229⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z5298,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R Z3023 u60 60),Z6080,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z539,(R Z4215 u100 100),Z7279,Z539⟩,⟨Z1425,(R (R Z4921 u20 20) u84 84),Z1425,Z1425⟩,⟨(R u45 Z2308 45),Z5425,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3357,(R (R Z6316 u35 35) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R Z6590 u35 35),(R u65 Z71 65)⟩,⟨Z783,Z4472,Z7493,Z783⟩,⟨(R u64 Z1626 64),Z5064,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2523 49),(R Z5616 u100 100),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z294,Z3877,Z6835,Z294⟩,⟨Z1122,(R Z4704 u126 126),(R Z7733 u35 35),Z1122⟩,⟨Z1956,(R (R Z5193 u20 20) u84 84),Z1956,Z1956⟩,⟨(R u56 Z2796 56),Z5842,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4116 u126 126),(R Z7140 u35 35),(R u65 Z440 65)⟩,⟨(R u93 Z1293 93),Z4821,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2158 u44 44),(R (R Z5329 u20 20) u84 84),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6154,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z563,(R (R Z4256 u20 20) u84 84),(R Z7344 u35 35),Z563⟩,⟨(R u29 Z1470 29),(R (R Z4941 u20 20) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),Z5463,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3422,Z6378,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,Z6678,(R u65 Z128 65)⟩,⟨Z802,Z4528,Z7544,Z802⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5089,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),Z5657,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z334,Z3994,Z6861,Z334⟩,⟨Z1154,Z4742,(R Z7774 u35 35),Z1154⟩,⟨Z1975,Z5224,Z1975,Z1975⟩,⟨(R u56 Z2846 56),Z5978,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z488,Z4146,(R Z7189 u80 80),Z488⟩,⟨Z1354,Z4852,Z1354,Z1354⟩,⟨(R (R Z2213 u35 35) u44 44),(R (R Z5354 u20 20) u84 84),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3237,Z6228,Z3237,Z3237⟩⟩,⟨⟨Z594,(R (R Z4290 u20 20) u84 84),Z7373,Z594⟩,⟨(R u93 Z1492 93),Z4968,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),Z5502,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3465,Z6436,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,Z6504,(R u65 Z26 65)⟩,⟨Z695,(R Z4363 u126 126),(R (R Z7435 u35 35) u80 80),Z695⟩,⟨(R u93 Z1529 93),Z5005,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u64 Z2449 64),Z5541,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u1 Z206 1),Z3741,(R Z6764 u80 80),(R u1 Z206 1)⟩,⟨(R Z959 u20 20),(R Z4587 u100 100),(R Z7654 u35 35),(R Z959 u20 20)⟩,⟨Z1831,Z5127,Z1831,Z1831⟩,⟨(R u113 Z2616 113),(R Z5723 u126 126),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z365,Z4047,(R Z6942 u80 80),Z365⟩,⟨Z1201,Z4772,Z1201,Z1201⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5263,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z2942,Z6034,Z2942,Z2942⟩⟩,⟨⟨Z513,(R (R Z4192 u20 20) u84 84),(R Z7248 u35 35),Z513⟩,⟨Z1405,Z4906,Z1405,Z1405⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R (R Z5388 u20 20) u84 84) u126 126),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3323,(R Z6294 u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,Z6558,(R u1 Z43 1)⟩,⟨Z750,Z4427,(R (R Z7459 u35 35) u80 80),Z750⟩,⟨(R u93 Z1582 93),Z5042,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),Z5580,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z281,Z3845,(R Z6791 u80 80),Z281⟩,⟨(R u93 Z1083 93),(R Z4668 u126 126),Z7691,(R u93 Z1083 93)⟩,⟨Z1937,(R Z5156 u100 100),Z1937,Z1937⟩,⟨Z2754,(R (R Z5777 u100 100) u126 126),Z2754,Z2754⟩⟩,⟨⟨Z392,Z4079,(R Z7072 u80 80),Z392⟩,⟨(R Z1248 u84 84),(R (R Z4794 u20 20) u84 84),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2083,(R Z5312 u126 126),Z2083,Z2083⟩,⟨(R u124 Z3030 124),(R Z6110 u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z545,Z4227,(R Z7297 u80 80),Z545⟩,⟨Z1442,Z4925,Z1442,Z1442⟩,⟨(R u109 Z2315 109),Z5434,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,(R Z6330 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,Z6610,(R u1 Z90 1)⟩,⟨Z787,Z4487,Z7506,Z787⟩,⟨(R Z1653 u80 80),Z5072,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2527 49),Z5632,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z298,Z3883,Z6845,Z298⟩,⟨Z1134,(R Z4730 u126 126),(R Z7739 u35 35),Z1134⟩,⟨Z1962,(R (R (R Z5198 u20 20) u84 84) u100 100),Z1962,Z1962⟩,⟨Z2828,Z5915,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z452 65),Z4122,Z7158,(R u65 Z452 65)⟩,⟨Z1315,(R Z4828 u100 100),Z1315,Z1315⟩,⟨Z2171,(R (R Z5335 u20 20) u84 84),Z2171,Z2171⟩,⟨(R u124 (R u108 Z3094 108) 124),(R Z6176 u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z567,(R (R Z4262 u20 20) u84 84),(R Z7353 u35 35),Z567⟩,⟨(R u29 Z1476 29),(R (R Z4947 u20 20) u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2332 45),(R (R Z5471 u100 100) u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3434,Z6409,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3707,Z6683,Z141⟩,⟨(R u113 (R u65 Z866 65) 113),Z4534,Z7567,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z5095,Z1735,Z1735⟩,⟨Z2574,(R Z5671 u100 100),Z2574,Z2574⟩⟩,⟨⟨(R Z348 u103 103),Z4003,Z6872,(R Z348 u103 103)⟩,⟨Z1165,(R Z4749 u126 126),(R Z7787 u35 35),Z1165⟩,⟨(R u39 (R Z1998 u35 35) 39),(R Z5233 u126 126),(R u39 (R Z1998 u35 35) 39),(R u39 (R Z1998 u35 35) 39)⟩,⟨(R u56 Z2850 56),Z5990,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z495,(R Z4152 u100 100),(R (R Z7193 u35 35) u80 80),Z495⟩,⟨Z1358,(R Z4859 u100 100),Z1358,Z1358⟩,⟨(R u108 Z2218 108),(R (R (R Z5361 u20 20) u84 84) u126 126),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3261 u128 128),Z6246,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z605,(R (R Z4296 u20 20) u84 84),Z7390,Z605⟩,⟨(R u93 Z1496 93),(R Z4977 u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5514,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3472,(R Z6458 u35 35),Z3472,Z3472⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34128 ok34128)
