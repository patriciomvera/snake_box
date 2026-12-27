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
private def s18182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16845684774) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 9003056033251550101540) (lf 1466419) (lf 1466419)) (lf 1108007568553951430) (lf 3506491)) (node (node (lf 42334217805837) (lf 138004279394392) (lf 42334217805837) (lf 42334217805837)) (lf 106115288703129) (lf 12987084341976450662480) (lf 3441021)) (node (node (lf 47832447049751) (lf 8560172030501967134728) (lf 47832447049751) (lf 47832447049751)) (lf 125908377215173) (lf 13429720636300764741676) (lf 7895990173451506008088)) (node (node (lf 8191210140077751713934) (lf 127554355527716) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 44535388872717) (lf 16443580601) (lf 8265105220901695832128))) (node (node (node (lf 9463472261) (lf 891802896575283236) (lf 9463472261) (lf 9463472261)) (node (lf 134702591025317) (lf 9445777902016500924472) (lf 134702591025317) (lf 134702591025317)) (lf 778333) (lf 3260743)) (node (node (lf 2080497675) (lf 630578720528236552) (lf 2080497675) (lf 2080497675)) (lf 1400987) (lf 7315726437) (lf 98966515908636)) (node (node (lf 7895918115861830975622) (lf 8707908112678497615880) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 126458200129735) (lf 2105583) (lf 94568469331996)) (node (node (lf 126456052433063) (lf 114362363281476) (lf 126456052433063) (lf 126456052433063)) (lf 5436432455) (lf 2105569) (lf 1130517864806744072))) (node (node (node (lf 4764917767) (lf 1130511270958104632) (lf 4764917767) (lf 4764917767)) (node (lf 65424767508503) (lf 8707908146763358076998) (lf 65424767508503) (lf 65424767508503)) (lf 9224371956932425629850) (lf 3375457)) (node (node (lf 29139004497941) (lf 107761266884616) (lf 29139004497941) (lf 29139004497941)) (lf 12685058221) (lf 1892455) (lf 109962706092076)) (node (node (lf 10330573028832560988180) (lf 135249460641806) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 48933703852101) (lf 16577880275) (lf 105563719991326)) (node (node (lf 11611234443) (lf 135253889826896) (lf 11611234443) (lf 11611234443)) (lf 16309199059) (lf 3178765) (lf 1130533258238197772))) (node (node (node (lf 110511187370119) (lf 1130538759554515012) (lf 110511187370119) (lf 110511187370119)) (lf 1515577) (lf 14832738461) (lf 3309933)) (node (node (lf 117110136316053) (lf 6789149491433807593480) (lf 117110136316053) (lf 117110136316053)) (lf 864796144030826654) (lf 16577781927) (lf 109964048269376)) (node (node (lf 1269899) (lf 7305649325995941199894) (lf 1269899) (lf 1269899)) (lf 114912455598217) (lf 1684411689229664310) (lf 116559910174766)) (node (node (lf 61026049777679) (lf 7305658340891777351716) (lf 61026049777679) (lf 61026049777679)) (lf 1098999269653364932) (lf 3490079) (lf 1130511268542185492)))) (node (node (node (node (lf 1204357) (lf 16846028880) (lf 1204357) (lf 1204357)) (node (lf 12148170899) (lf 8707691956389057855526) (lf 12148170899) (lf 12148170899)) (lf 1108007568553853078) (lf 3473729)) (node (node (lf 112710479093899) (lf 1130533264412213352) (lf 112710479093899) (lf 112710479093899)) (lf 864792845495992472) (lf 140752589668572) (lf 3383707)) (node (node (lf 100615985504407) (lf 9445615746041636225032) (lf 100615985504407) (lf 100615985504407)) (lf 1026937276964864197) (lf 15906676941) (lf 7822284261949826400280)) (node (node (lf 125906229502117) (lf 101166210285606) (lf 125906229502117) (lf 125906229502117)) (lf 114912724082885) (lf 140753999134904) (lf 116561923440716))) (node (node (node (lf 10000375941) (lf 1153059504323035172) (lf 10000375941) (lf 10000375941)) (node (lf 134702322458773) (lf 9445624786226239815748) (lf 134702322458773) (lf 134702322458773)) (lf 1810643) (lf 3539277)) (node (node (lf 95667109314694) (lf 8559928836122088685576) (lf 95667109314694) (lf 95667109314694)) (lf 4362575925) (lf 7852630117) (lf 112160655638556)) (node (node (lf 7896026205551422750854) (lf 9445777875628221857800) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 126458200121478) (lf 1941737) (lf 105563585773596)) (node (node (lf 3825524773) (lf 135253084520516) (lf 3825524773) (lf 3825524773)) (lf 7449665551) (lf 3187075) (lf 1130534357481406472))) (node (node (node (lf 11208302727) (lf 1130531062167699512) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123407855638) (lf 1062977062656868440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 794717) (lf 3539297)) (node (node (lf 46732801187861) (lf 129751499767816) (lf 46732801187861) (lf 46732801187861)) (lf 4362592311) (lf 7047274535) (lf 109962840309806)) (node (node (lf 101715094446217) (lf 82473304375316) (lf 101715094446217) (lf 101715094446217)) (lf 48933166948361) (lf 7852433461) (lf 117658348077086)) (node (node (lf 1053937981860438154) (lf 16509747288) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1744981) (lf 3375385) (lf 1130494775464869902))) (node (node (node (lf 109960357789828) (lf 1130531063107223622) (lf 109960357789828) (lf 109960357789828)) (lf 4362543159) (lf 6510338079) (lf 3195253)) (node (node (lf 117110136283269) (lf 747672310840082440) (lf 117110136283269) (lf 117110136283269)) (lf 1441222253865320508) (lf 1621353597059760200) (lf 112163608428616)) (node (node (lf 846763051944411276) (lf 8560036930209727168534) (lf 846763051944411276) (lf 846763051944411276)) (lf 1044945627757707400) (lf 16577781975) (lf 117659824472116)) (node (node (lf 11745452175) (lf 9002758795676143108132) (lf 11745452175) (lf 11745452175)) (lf 9003002017000365523092) (lf 3506477) (lf 1130531059751780372)))) (node (node (node (node (lf 80273610948740) (lf 16846258284) (lf 80273610948740) (lf 80273610948740)) (node (lf 64325255864341) (lf 9445669805729839185958) (lf 64325255864341) (lf 64325255864341)) (lf 53332287348761) (lf 3178821)) (node (node (lf 112711552835717) (lf 1153059508886437992) (lf 112711552835717) (lf 112711552835717)) (lf 1548467) (lf 942187) (lf 98966247473176)) (node (node (lf 118209782161559) (lf 9076689871766028861448) (lf 118209782161559) (lf 118209782161559)) (lf 1026937276964839556) (lf 1957999) (lf 7822320290746845429784)) (node (node (lf 125355869642884) (lf 135251071254566) (lf 125355869642884) (lf 125355869642884)) (lf 130306155323589) (lf 2056435) (lf 1130484879457419272))) (node (node (node (lf 13221666949) (lf 1130517866820010022) (lf 13221666949) (lf 13221666949)) (node (lf 9002839869819446395028) (lf 1153029265337024580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1827027) (lf 3359063)) (node (node (lf 1204243) (lf 7231799291609604079624) (lf 1204243) (lf 1204243)) (lf 4094074925) (lf 15638241477) (lf 98966650126366)) (node (node (lf 48929945346069) (lf 114358605185036) (lf 48929945346069) (lf 48929945346069)) (lf 57729259987013) (lf 2105577) (lf 7896161312436369653788)) (node (node (lf 7046897703) (lf 127556637229126) (lf 7046897703) (lf 7046897703)) (lf 6510223433) (lf 3285391) (lf 1130481581190922252))) (node (node (node (lf 13355835527) (lf 1153059505665212472) (lf 13355835527) (lf 13355835527)) (node (lf 135802102669479) (lf 8781713156148537688168) (lf 135802102669479) (lf 135802102669479)) (lf 761933) (lf 3178857)) (node (node (lf 117108257235091) (lf 6789140484234552836104) (lf 117108257235091) (lf 117108257235091)) (lf 4228309023) (lf 16040927463) (lf 112162266251316)) (node (node (lf 828746454143238280) (lf 135249863294996) (lf 828746454143238280) (lf 828746454143238280)) (lf 57729796874249) (lf 134706483601589) (lf 100067101294636)) (node (node (lf 11068532865973856059404) (lf 140753058660456) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 64327135043605) (lf 3440925) (lf 1130517865209397262))) (node (node (node (lf 1138699) (lf 1153059506604736582) (lf 1138699) (lf 1138699)) (lf 35737953542169) (lf 15101321375) (lf 3252619)) (node (node (lf 7822230218758660702340) (lf 9445480638052814864392) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1613893) (lf 15638241481) (lf 1671244)) (node (node (lf 8117414155484147122316) (lf 1062931982679998486) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 15772262603) (lf 17249001717) (lf 116560447045686)) (node (node (lf 16040452263) (lf 891802892078989348) (lf 16040452263) (lf 16040452263)) (lf 48934106488855) (lf 3277107) (lf 1130504671606538262)))) (node (node (node (node (lf 1409392645) (lf 17180917787) (lf 1409392645) (lf 1409392645)) (node (lf 99517816152213) (lf 8707908129171172032550) (lf 99517816152213) (lf 99517816152213)) (lf 48933972287513) (lf 3293509)) (node (node (lf 918828891447050372) (lf 1130538762373087342) (lf 918828891447050372) (lf 918828891447050372)) (lf 1564843) (lf 1990885) (lf 117657945423896)) (node (node (lf 118208171532423) (lf 1044909887320686600) (lf 118208171532423) (lf 118208171532423)) (lf 127008023060679) (lf 17248936169) (lf 117657945423896)) (node (node (lf 100617059360903) (lf 127555697705016) (lf 100617059360903) (lf 100617059360903)) (lf 8707800064226900869260) (lf 1711438234393477180) (lf 1130494775062216712))) (node (node (node (lf 2617319431) (lf 1130534359494672422) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796967) (lf 9445669823322025230406) (lf 31339772796967) (lf 31339772796967)) (lf 1728715) (lf 3277145)) (node (node (lf 7748434236364146507923) (lf 8707538817509052563464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 499757) (lf 16443547845) (lf 116558836432926)) (node (node (lf 31337759285257) (lf 82472901722126) (lf 31337759285257) (lf 31337759285257)) (lf 44535120453641) (lf 7986913395) (lf 100066161770526)) (node (node (lf 7046733833) (lf 140750776959046) (lf 7046733833) (lf 7046733833)) (lf 15101206729) (lf 3547567) (lf 1130511268005314572))) (node (node (node (lf 1122313) (lf 1130531062973005892) (lf 1122313) (lf 1122313)) (lf 9076653869361651925158) (lf 15101305037) (lf 3309929)) (node (node (lf 86321931657349) (lf 8560027915313891016712) (lf 86321931657349) (lf 86321931657349)) (lf 12953575583) (lf 16577847527) (lf 109963377180726)) (node (node (lf 253979) (lf 108861718052886) (lf 253979) (lf 253979)) (lf 110514274869385) (lf 134705544077493) (lf 98967723868206)) (node (node (lf 11611185293) (lf 135256305746036) (lf 11611185293) (lf 11611185293)) (lf 117112149942421) (lf 3359007) (lf 1130537656418992142))) (node (node (node (lf 13624270987) (lf 1130534362313244752) (lf 13624270987) (lf 13624270987)) (lf 12416639157) (lf 106390194929471084095537232) (lf 3219847)) (node (node (lf 30238650343447) (lf 8707691939896383438856) (lf 30238650343447) (lf 30238650343447)) (lf 11953940565910847266820) (lf 16040943819) (lf 85772107743256)) (node (node (lf 855771350710796430) (lf 101166076067876) (lf 855771350710796430) (lf 855771350710796430)) (lf 1679437) (lf 17249001657) (lf 112163071557696)) (node (node (lf 1433773) (lf 1044925280483475492) (lf 1433773) (lf 1433773)) (lf 103367511432038939215151126) (lf 3424567) (lf 1130537656955863062))))) (node (node (node (node (node (lf 1161938600137375748) (lf 16845832248) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3691421747) (lf 9445777891021384646692) (lf 3691421747) (lf 3691421747)) (lf 999917328870719638) (lf 3350935)) (node (node (lf 9887797112474035109892) (lf 138004682096728) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 12953526453) (lf 12987084341976316444752) (lf 3473789)) (node (node (lf 87421443301523) (lf 8707745983091911983112) (lf 87421443301523) (lf 87421443301523)) (lf 117111478853765) (lf 15906726093) (lf 95667712540696)) (node (node (lf 1351717) (lf 130852890460196) (lf 1351717) (lf 1351717)) (lf 59928820162573) (lf 17248886969) (lf 117660629778496))) (node (node (node (lf 10000343173) (lf 1130512369127571492) (lf 10000343173) (lf 10000343173)) (node (lf 134702591025301) (lf 891820484265033796) (lf 134702591025301) (lf 134702591025301)) (lf 778323) (lf 3293511)) (node (node (lf 3154370575) (lf 8559919828922833928200) (lf 3154370575) (lf 3154370575)) (lf 2056363) (lf 7852597349) (lf 100066027552796)) (node (node (lf 7896026205551489900690) (lf 8781695088973470040072) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 117661167575174) (lf 1958097) (lf 7379508363183486566428)) (node (node (lf 126455515504774) (lf 13154058308) (lf 126455515504774) (lf 126455515504774)) (lf 7449747527) (lf 2105537) (lf 137997836812296))) (node (node (node (lf 4765048839) (lf 1130512370469748792) (lf 4765048839) (lf 4765048839)) (node (lf 65424633159703) (lf 9076843028238220197958) (lf 65424633159703) (lf 65424633159703)) (lf 1810525) (lf 3408225)) (node (node (lf 46731190542357) (lf 108860778528776) (lf 46731190542357) (lf 46731190542357)) (lf 12685058205) (lf 7449944167) (lf 112161729380396)) (node (node (lf 10330573028832560988168) (lf 140747018862606) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 57729796874309) (lf 9224480056519836713138) (lf 109961766567966)) (node (node (lf 15772000427) (lf 140751448047696) (lf 15772000427) (lf 15772000427)) (lf 14295916691) (lf 3195149) (lf 1130537656284774412))) (node (node (node (lf 110511187370117) (lf 1153059506470518852) (lf 110511187370117) (lf 110511187370117)) (lf 35737953558581) (lf 1008927826794610844) (lf 3285391)) (node (node (lf 99516339626117) (lf 7231871349203642138632) (lf 99516339626117) (lf 99516339626117)) (lf 1581121) (lf 15503777959) (lf 112163071557696)) (node (node (lf 1286173) (lf 738672808166719510) (lf 1286173) (lf 1286173)) (lf 128106595131529) (lf 13798700558169410289718) (lf 100067638165556)) (node (node (lf 11142112669538808283150) (lf 747687704002871332) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 990909030104334484) (lf 3211559) (lf 1130512368053829652)))) (node (node (node (node (lf 1138823) (lf 2056280) (lf 1138823) (lf 1138823)) (node (lf 16308936883) (lf 9445561719338782097446) (lf 16308936883) (lf 16308936883)) (lf 53332287348821) (lf 3506497)) (node (node (lf 112711552835723) (lf 1130534363923857512) (lf 112711552835723) (lf 112711552835723)) (lf 516157) (lf 140752589668560) (lf 85772107743256)) (node (node (lf 118208171548823) (lf 891787498916200456) (lf 118208171548823) (lf 118208171548823)) (lf 954875284611965060) (lf 15906676909) (lf 7896071238244798824472)) (node (node (lf 125906229436549) (lf 108862791794726) (lf 125906229436549) (lf 125906229436549)) (lf 130305886871749) (lf 135256306679992) (lf 1130480481410842632))) (node (node (node (lf 11074117765) (lf 1130504672680280102) (lf 11074117765) (lf 11074117765)) (node (lf 6936804533563976614036) (lf 9445669822222513602628) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1810635) (lf 3391829)) (node (node (lf 95668115988618) (lf 81372987424776) (lf 95668115988618) (lf 95668115988618)) (lf 4362575917) (lf 7315693637) (lf 116558702215196)) (node (node (lf 1253401) (lf 9003074032256896827400) (lf 1253401) (lf 1253401)) (lf 1646665) (lf 2105581) (lf 7822320292945868685340)) (node (node (lf 2617548809) (lf 140750642741316) (lf 2617548809) (lf 2617548809)) (lf 1712209) (lf 3195139) (lf 1130537656016338952))) (node (node (node (lf 13355786375) (lf 1130533261190987832) (lf 13355786375) (lf 13355786375)) (node (lf 101717107957927) (lf 1108013059601662040) (lf 101717107957927) (lf 101717107957927)) (lf 6510321693) (lf 3162467)) (node (node (lf 83418980840614172431630340) (lf 135249057988616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 4362592303) (lf 7449927719) (lf 1425454)) (node (node (lf 828746454143238280) (lf 101165002326036) (lf 828746454143238280) (lf 828746454143238280)) (lf 57729259970569) (lf 13724904574675183108148) (lf 7084333445201925619756)) (node (node (lf 1417261) (lf 17180917848) (lf 1417261) (lf 1417261)) (lf 64327403610181) (lf 3424537) (lf 1130504671069667342))) (node (node (node (lf 900803497552822404) (lf 1130533262130511942) (lf 900803497552822404) (lf 900803497552822404)) (lf 35737953558553) (lf 6376054815) (lf 3277173)) (node (node (lf 6641530511650192507012) (lf 8560036922513145774088) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1441222253865320504) (lf 1908967) (lf 116561655005256)) (node (node (lf 990878240020267148) (lf 9445561710542689075222) (lf 990878240020267148) (lf 990878240020267148)) (lf 1044949476249747592) (lf 16577781943) (lf 7822284278442500816950)) (node (node (lf 16040452267) (lf 9445480653445977653284) (lf 16040452267) (lf 16040452267)) (lf 1098999269653250196) (lf 3522861) (lf 1130533258775068692)))) (node (node (node (node (lf 872488965) (lf 16846274670) (lf 872488965) (lf 872488965)) (node (lf 64324987297813) (lf 1044926379995103270) (lf 64324987297813) (lf 64324987297813)) (lf 48934106505241) (lf 3195205)) (node (node (lf 112711552966797) (lf 1130534364192292972) (lf 112711552966797) (lf 112711552966797)) (lf 1548459) (lf 1594336947366314084) (lf 109961363914776)) (node (node (lf 118208171532435) (lf 9445624753240890982408) (lf 118208171532435) (lf 118208171532435)) (lf 1630279) (lf 16040943791) (lf 109961363914776)) (node (node (lf 125356406513796) (lf 140748629475366) (lf 125356406513796) (lf 125356406513796)) (lf 114912724033677) (lf 2056427) (lf 1130485978969063432))) (node (node (node (lf 13221798021) (lf 137999850078246) (lf 13221798021) (lf 13221798021)) (node (lf 9002857884217955877012) (lf 8707908145663846449220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827019) (lf 3424599)) (node (node (lf 1543675923) (lf 7305586267904576503816) (lf 1543675923) (lf 1543675923)) (lf 4094074909) (lf 15638241445) (lf 100066161770526)) (node (node (lf 31337759301641) (lf 129751768203276) (lf 31337759301641) (lf 31337759301641)) (lf 40136939708425) (lf 1908945) (lf 116558702215196)) (node (node (lf 7046750217) (lf 129755660517446) (lf 7046750217) (lf 7046750217)) (lf 53331750395977) (lf 3318163) (lf 1130484879725854732))) (node (node (node (lf 11208417415) (lf 1130512371275055172) (lf 11208417415) (lf 11208417415)) (lf 135802102669463) (lf 6241755165) (lf 3211625)) (node (node (lf 99516339626131) (lf 7231862342004387381256) (lf 99516339626131) (lf 99516339626131)) (lf 4228243487) (lf 16577798375) (lf 116560312827956)) (node (node (lf 101165338640520) (lf 140747421515796) (lf 101165338640520) (lf 101165338640520)) (lf 57730333745161) (lf 16443547861) (lf 105564659515436)) (node (node (lf 90673421238057828838834188) (lf 135255768875116) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 102762974726248130400632900) (lf 3473693) (lf 1130531059349127182))) (node (node (node (lf 1006739467) (lf 138002668650576) (lf 1006739467) (lf 1006739467)) (lf 3825639449) (lf 14967038111) (lf 3277175)) (node (node (lf 7822230220957683957892) (lf 7231952413996934955016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11953940565911115726917) (lf 15638241481) (lf 1736788)) (node (node (lf 10551960982613777399830) (lf 8707908120375079010326) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 13758980235) (lf 16577896681) (lf 7822320312737077985344)) (node (node (lf 16040452239) (lf 8560181053094384680996) (lf 16040452239) (lf 16040452239)) (lf 65426915254295) (lf 3391797) (lf 1130511268676403222)))) (node (node (node (node (lf 4630618117) (lf 17181139072) (lf 4630618117) (lf 4630618117)) (node (lf 134702322573461) (lf 9003056034351061729318) (lf 134702322573461) (lf 134702322573461)) (lf 53332287234073) (lf 3342661)) (node (node (lf 918828892453707914) (lf 1153059509691744372) (lf 918828892453707914) (lf 918828892453707914)) (lf 2056383) (lf 1925351) (lf 1245208)) (node (node (lf 118209782210711) (lf 1062924286098604040) (lf 118209782210711) (lf 118209782210711)) (lf 118210990497927) (lf 16040927441) (lf 86871887822876)) (node (node (lf 127005875364007) (lf 135252279214136) (lf 127005875364007) (lf 127005875364007)) (lf 8707854109071898132620) (lf 1711431637323710524) (lf 1130504670667014152))) (node (node (node (lf 4764803079) (lf 1130537658029604902) (lf 4764803079) (lf 4764803079)) (node (lf 65424767508531) (lf 1044943972181147718) (lf 65424767508531) (lf 65424767508531)) (lf 2056403) (lf 3359067)) (node (node (lf 1220629) (lf 90169080578056) (lf 1220629) (lf 1220629)) (lf 499741) (lf 16443547813) (lf 1294366)) (node (node (lf 48929945329673) (lf 90169483231246) (lf 48929945329673) (lf 48929945329673)) (lf 57730333745223) (lf 7852679251) (lf 7379562407478526738462)) (node (node (lf 7046897673) (lf 13959364688) (lf 7046897673) (lf 7046897673)) (lf 123159329734856) (lf 3178761) (lf 1130512367516958732))) (node (node (node (lf 4899020805) (lf 1130533261996294212) (lf 4899020805) (lf 4899020805)) (lf 9076653869361651925142) (lf 15101304989) (lf 3195245)) (node (node (lf 99516339658901) (lf 8707601867903835865096) (lf 99516339658901) (lf 99516339658901)) (lf 12819292335) (lf 16040911047) (lf 112162400469046)) (node (node (lf 1286299) (lf 10067050518) (lf 1286299) (lf 1286299)) (lf 128107132035271) (lf 1103514964915290292) (lf 100067235512366)) (node (node (lf 15906218149) (lf 140753863966836) (lf 15906218149) (lf 15906218149)) (lf 134705007206597) (lf 3408159) (lf 1130485979774369812))) (node (node (node (lf 7453250302387237781643) (lf 1130537660848177232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 106115288719513) (lf 12986944728738600517712) (lf 3375485)) (node (node (lf 47830836387863) (lf 9445561702846107680776) (lf 47830836387863) (lf 47830836387863)) (lf 11953940565911115702276) (lf 9224444023324234301610) (lf 7895918115857467949080)) (node (node (lf 999886538786652302) (lf 108862657576996) (lf 999886538786652302) (lf 999886538786652302)) (lf 59928820162635) (lf 16577798329) (lf 7896161332227578953792)) (node (node (lf 1581231) (lf 1062939679261392932) (lf 1581231) (lf 1581231)) (lf 135804116164807) (lf 3359035) (lf 1130538756467507222))))) (node (node (node (node (node (lf 1106053) (lf 16845930564) (lf 1106053) (lf 1106053)) (node (lf 11289920813158069854226) (lf 7674674288259443916838) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 1108007568553951382) (lf 3375425)) (node (node (lf 9887797121270128132100) (lf 138005084799064) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 12416622745) (lf 1153045214564942032) (lf 3506557)) (node (node (lf 118207768879251) (lf 8781532959386884407304) (lf 118207768879251) (lf 118207768879251)) (lf 125908377247941) (lf 15906726061) (lf 100065759117336)) (node (node (lf 3557138469) (lf 135250937036836) (lf 3557138469) (lf 3557138469)) (lf 59928551661581) (lf 140753999134952) (lf 7822338331533634011208))) (node (node (node (lf 11074084997) (lf 137999715860516) (lf 11074084997) (lf 11074084997)) (node (lf 103915996881045) (lf 8560181070686570725444) (lf 103915996881045) (lf 103915996881045)) (lf 12765570287955020955674) (lf 3457357)) (node (node (lf 96217938911371) (lf 7231763262812585050120) (lf 96217938911371) (lf 96217938911371)) (lf 2056347) (lf 7047258181) (lf 105563585773596)) (node (node (lf 7896026202252887867526) (lf 9003056017858387312648) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 126457260597382) (lf 17248919785) (lf 7822239228152575868956)) (node (node (lf 126456052375686) (lf 127556503011396) (lf 126456052375686) (lf 126456052375686)) (lf 5436399631) (lf 17248821441) (lf 1130531058946473992))) (node (node (node (lf 9597689991) (lf 1130517868027969592) (lf 9597689991) (lf 9597689991)) (node (lf 93694038668630720082395158) (lf 1062963868517204048) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510321749) (lf 3490145)) (node (node (lf 46732801155093) (lf 9127526408) (lf 46732801155093) (lf 46732801155093)) (lf 12684992669) (lf 7986815079) (lf 1409068)) (node (node (lf 84122774184073) (lf 828740402667782158) (lf 84122774184073) (lf 84122774184073)) (lf 44535120437257) (lf 2007157) (lf 112160789856286)) (node (node (lf 11745452171) (lf 15570108504) (lf 11745452171) (lf 11745452171)) (lf 16309215443) (lf 3195157) (lf 1130485979371716622))) (node (node (node (lf 83572078723204) (lf 1130517868967493702) (lf 83572078723204) (lf 83572078723204)) (lf 3825655861) (lf 6510338135) (lf 3482023)) (node (node (lf 117108525670533) (lf 7305658325498614562824) (lf 117108525670533) (lf 117108525670533)) (lf 11806492703664705601592) (lf 9076870068535266164902) (lf 116561118134336)) (node (node (lf 10478164998020038606868) (lf 8560027923010472411158) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 128107132035209) (lf 16577880279) (lf 105565196386356)) (node (node (lf 11142328850567594852366) (lf 8560036937906308562980) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1098999269653364884) (lf 3391789) (lf 1130517865612050452)))) (node (node (node (node (lf 1204359) (lf 16846225512) (lf 1204359) (lf 1204359)) (node (lf 12282388627) (lf 8560181054193896308774) (lf 12282388627) (lf 12282388627)) (lf 48934106603545) (lf 3522881)) (node (node (lf 95118293049477) (lf 1130537662458789992) (lf 95118293049477) (lf 95118293049477)) (lf 11584834534455200006170) (lf 140752589652176) (lf 86871619387416)) (node (node (lf 100615582834823) (lf 8560181037701221892104) (lf 100615582834823) (lf 100615582834823)) (lf 1026932878649892996) (lf 15906480301) (lf 8265006119719660945432)) (node (node (lf 98967590576260) (lf 11140792358) (lf 98967590576260) (lf 98967590576260)) (lf 112713566560397) (lf 140753999036600) (lf 698136016694919176))) (node (node (node (lf 13221601413) (lf 1130511269750145062) (lf 13221601413) (lf 13221601413)) (node (lf 9002857885867424759972) (lf 1044942872669519940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2056413) (lf 3424597)) (node (node (lf 95668115988614) (lf 8707529810309797806088) (lf 95668115988614) (lf 95668115988614)) (lf 4362575901) (lf 7852564549) (lf 1277980)) (node (node (lf 13745439023113) (lf 107761535320076) (lf 13745439023113) (lf 13745439023113)) (lf 44535120453701) (lf 1941713) (lf 109961632350236)) (node (node (lf 7046750245) (lf 114362497499206) (lf 7046750245) (lf 7046750245)) (lf 5436448841) (lf 3219847) (lf 1130538755527983112))) (node (node (node (lf 10134610055) (lf 1130534360702631992) (lf 10134610055) (lf 10134610055)) (node (lf 105015777091751) (lf 1153049056546455640) (lf 105015777091751) (lf 105015777091751)) (lf 761941) (lf 3195235)) (node (node (lf 86321931657363) (lf 140746616209416) (lf 86321931657363) (lf 86321931657363)) (lf 4362592287) (lf 7986798663) (lf 105565196386356)) (node (node (lf 84122707067016) (lf 108861583835156) (lf 84122707067016) (lf 84122707067016)) (lf 57730333810761) (lf 16443662549) (lf 95669054717996)) (node (node (lf 11068316684945203691532) (lf 129757942218856) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 48933972254741) (lf 3375389) (lf 1130511268139532302))) (node (node (node (lf 109961364447366) (lf 1130534361642156102) (lf 109961364447366) (lf 109961364447366)) (lf 3825655833) (lf 778271) (lf 3309941)) (node (node (lf 7822122132367603810436) (lf 8707610875103090622472) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1441222253865304120) (lf 15638257865) (lf 1638472)) (node (node (lf 990895282651873428) (lf 8560181045397803286550) (lf 990895282651873428) (lf 990895282651873428)) (lf 1044949476249731208) (lf 16577650871) (lf 105565330604086)) (node (node (lf 12819226791) (lf 8560118002699601379364) (lf 12819226791) (lf 12819226791)) (lf 1761367) (lf 3457327) (lf 1130534358286712852)))) (node (node (node (node (lf 1409359877) (lf 16510050422) (lf 1409359877) (lf 1409359877)) (node (lf 93091568025198314593337380) (lf 1062940778773020710) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 53332287332425) (lf 3227973)) (node (node (lf 774704907278172292) (lf 1130537662727225452) (lf 774704907278172292) (lf 774704907278172292)) (lf 2056381) (lf 1892581) (lf 112160387203096)) (node (node (lf 118209782145171) (lf 8707800026287440527368) (lf 118209782145171) (lf 118209782145171)) (lf 5839069255) (lf 16040911023) (lf 112160387203096)) (node (node (lf 3691372583) (lf 108863999754296) (lf 3691372583) (lf 3691372583)) (lf 8707854109071898132676) (lf 8658002029) (lf 16845438984))) (node (node (node (lf 1006706695) (lf 1130531060959739942) (lf 1006706695) (lf 1006706695)) (node (lf 9002857885867424645268) (lf 9445777908613570691140) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2056415) (lf 3178841)) (node (node (lf 10134659219) (lf 675614716802023432) (lf 10134659219) (lf 10134659219)) (lf 499765) (lf 15906676933) (lf 109961766567966)) (node (node (lf 48929945346057) (lf 135249326424076) (lf 48929945346057) (lf 48929945346057)) (lf 48933703852103) (lf 2105553) (lf 94568603549726)) (node (node (lf 3825508361) (lf 130855172161606) (lf 3825508361) (lf 3825508361)) (lf 14027432137) (lf 3449251) (lf 1130494775330652172))) (node (node (node (lf 13355901063) (lf 1130517868833275972) (lf 13355901063) (lf 13355901063)) (lf 135801968320663) (lf 761885) (lf 3228009)) (node (node (lf 117108525670547) (lf 7305649318299359805448) (lf 117108525670547) (lf 117108525670547)) (lf 12953575607) (lf 15638257863) (lf 1474612)) (node (node (lf 101165338624136) (lf 8707908119275567382548) (lf 101165338624136) (lf 101165338624136)) (lf 114912455614661) (lf 16443547829) (lf 116559775957036)) (node (node (lf 11611234469) (lf 140753327095916) (lf 11611234469) (lf 11611234469)) (lf 102762974726248130400632852) (lf 3490077) (lf 1130533258372415502))) (node (node (node (lf 9597722763) (lf 1130531063778312272) (lf 9597722763) (lf 9597722763)) (lf 4362543129) (lf 1843297) (lf 3449251)) (node (node (lf 7822230220957885309060) (lf 7674674271766769500168) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11953868503918762827780) (lf 1908937) (lf 1753174)) (node (node (lf 10551960982613777399822) (lf 9076843001849941131286) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 15772246155) (lf 16577896633) (lf 7896107289032050409536)) (node (node (lf 131403384938639) (lf 9076689887159191650340) (lf 131403384938639) (lf 131403384938639)) (lf 65426780905495) (lf 3424565) (lf 1130531059885998102)))) (node (node (node (node (lf 4630683653) (lf 17181925504) (lf 4630683653) (lf 4630683653)) (node (lf 103916265447589) (lf 9445777892120896274470) (lf 103916265447589) (lf 103916265447589)) (lf 12691760790363645214744) (lf 3162439)) (node (node (lf 918828892453707908) (lf 7231754255613330292744) (lf 918828892453707908) (lf 918828892453707908)) (lf 1466539) (lf 1990887) (lf 86871887822876)) (node (node (lf 118209782145159) (lf 1107960283043397640) (lf 118209782145159) (lf 118209782145159)) (lf 127007083520135) (lf 1958121) (lf 7527046286976412385308)) (node (node (lf 127005338427527) (lf 140749837434936) (lf 127005338427527) (lf 127005338427527)) (lf 8707854107422429315212) (lf 2105473) (lf 1130511267736879112))) (node (node (node (lf 1543626759) (lf 1130538757541249062) (lf 1543626759) (lf 1543626759)) (node (lf 31339772698647) (lf 1062958370959065158) (lf 31339772698647) (lf 31339772698647)) (lf 2056395) (lf 3391835)) (node (node (lf 29139004465171) (lf 91268592222216) (lf 29139004465171) (lf 29139004465171)) (lf 12953559221) (lf 15369543845) (lf 98967589650476)) (node (node (lf 48932092846101) (lf 108861181181966) (lf 48932092846101) (lf 48932092846101)) (lf 48933166964745) (lf 16577896691) (lf 7822284265248361283614)) (node (node (lf 3154485291) (lf 127557308317776) (lf 3154485291) (lf 3154485291)) (lf 5839167571) (lf 3211529) (lf 1130517865075179532))) (node (node (node (lf 4899151881) (lf 1130534361507938372) (lf 4899151881) (lf 4899151881)) (lf 9076626847213796245654) (lf 14832804045) (lf 3244397)) (node (node (lf 117108525703317) (lf 9002749773083725561864) (lf 117108525703317) (lf 117108525703317)) (lf 12819292319) (lf 16040911015) (lf 116560447045686)) (node (node (lf 1302683) (lf 127553416003606) (lf 1302683) (lf 1302683)) (lf 114912455614601) (lf 2023543) (lf 7527136368864564609070)) (node (node (lf 130303739076749) (lf 140753998184566) (lf 130303739076749) (lf 130303739076749)) (lf 121510330671253) (lf 3440927) (lf 1130494775867523092))) (node (node (node (lf 1155085) (lf 1130538760359821392) (lf 1155085) (lf 1155085)) (lf 12953526455) (lf 12987084341976450695256) (lf 3391869)) (node (node (lf 47832447000599) (lf 7305793433487435923464) (lf 47832447000599) (lf 47832447000599)) (lf 117111747322053) (lf 1941613) (lf 86871619387416)) (node (node (lf 999903581552459926) (lf 114360215797796) (lf 999903581552459926) (lf 999903581552459926)) (lf 44535388921869) (lf 17248985321) (lf 8265096213702441074752)) (node (node (lf 1581229) (lf 1107975676206186532) (lf 1581229) (lf 1581229)) (lf 135804653068487) (lf 3391803) (lf 1153003976569085974))))) (node (node (node (node (node (lf 1138821) (lf 16845946950) (lf 1138821) (lf 1138821)) (node (lf 12282405043) (lf 8560118003799113007142) (lf 12282405043) (lf 12282405043)) (lf 1108003719927611542) (lf 3408193)) (node (node (lf 95118293049483) (lf 140754333728856) (lf 95118293049483) (lf 95118293049483)) (lf 12953526425) (lf 123709958095056) (lf 3539325)) (node (node (lf 87421443301511) (lf 9002893888271801679880) (lf 87421443301511) (lf 87421443301511)) (lf 117111747289221) (lf 130307900154029) (lf 7379562404179991855128)) (node (node (lf 99517413499013) (lf 140748495257636) (lf 99517413499013) (lf 99517413499013)) (lf 100344827939109294114947084) (lf 1153056760913526968) (lf 116561655005256))) (node (node (node (lf 13221568645) (lf 1130534359360454692) (lf 13221568645) (lf 13221568645)) (node (lf 134702859460757) (lf 8707755023276515573828) (lf 134702859460757) (lf 134702859460757)) (lf 1827037) (lf 3490125)) (node (node (lf 96217938911367) (lf 639585919782993928) (lf 96217938911367) (lf 96217938911367)) (lf 9224227824150015983770) (lf 7047258149) (lf 109961632350236)) (node (node (lf 7896026205551489900678) (lf 9076842994153359736840) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1035945575462789254) (lf 15906709713) (lf 100066027552796)) (node (node (lf 1035927981531652230) (lf 129755526299716) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 7449747471) (lf 3162371) (lf 1130533257969762312))) (node (node (node (lf 10134560903) (lf 138001058037816) (lf 10134560903) (lf 10134560903)) (node (lf 93696104730989123407855654) (lf 1153035862406791248) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6510321741) (lf 3514795)) (node (node (lf 29139004465157) (lf 127552476479496) (lf 29139004465157) (lf 29139004465157)) (lf 1564735) (lf 7047274567) (lf 100067235512366)) (node (node (lf 101715094462601) (lf 8707908115977032499214) (lf 101715094462601) (lf 101715094462601)) (lf 57730333745221) (lf 7852679253) (lf 116558836432926)) (node (node (lf 15772016811) (lf 15838576728) (lf 15772016811) (lf 15772016811)) (lf 14430134419) (lf 3277077) (lf 1130493675953225742))) (node (node (node (lf 900803497552822404) (lf 138001997561926) (lf 900803497552822404) (lf 900803497552822404)) (lf 31339772813337) (lf 794719) (lf 3178869)) (node (node (lf 117110136348821) (lf 7674593206973476683784) (lf 117110136348821) (lf 117110136348821)) (lf 11806492703664705601592) (lf 1908841) (lf 1572928)) (node (node (lf 10478164998020038606860) (lf 9076536757075279380502) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1044949476249747652) (lf 16577880247) (lf 109963242962996)) (node (node (lf 11745452199) (lf 8707610890496253411364) (lf 11745452199) (lf 11745452199)) (lf 1098995421161226388) (lf 3457325) (lf 137998642118676)))) (node (node (node (node (lf 1204363) (lf 15838961772) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 9445624769733565399078) (lf 1482805) (lf 1482805)) (lf 53332287348809) (lf 3547567)) (node (node (lf 112710479093893) (lf 1130538761970434152) (lf 112710479093893) (lf 112710479093893)) (lf 1564861) (lf 942183) (lf 95667712540696)) (node (node (lf 118207768879239) (lf 8707754990291166740488) (lf 118207768879239) (lf 118207768879239)) (lf 1026937276696404100) (lf 1067481769849749676) (lf 105563317338136)) (node (node (lf 125356406571173) (lf 127554489745446) (lf 125356406571173) (lf 125356406571173)) (lf 121510062301381) (lf 140753864818872) (lf 1130481580922486792))) (node (node (node (lf 11074183301) (lf 1130512369261789222) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424759956) (lf 1062957271447437380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1810587) (lf 3539285)) (node (node (lf 783713206178758790) (lf 82472499068936) (lf 783713206178758790) (lf 783713206178758790)) (lf 532541) (lf 7852564517) (lf 94568603549726)) (node (node (lf 31337759301653) (lf 108861046964236) (lf 31337759301653) (lf 31337759301653)) (lf 48933166964805) (lf 17248886993) (lf 112160655638556)) (node (node (lf 3825524745) (lf 13288276038) (lf 3825524745) (lf 3825524745)) (lf 6510223437) (lf 3260675) (lf 1153059502443986952))) (node (node (node (lf 11208351879) (lf 1130537659237564472) (lf 11208351879) (lf 11208351879)) (node (lf 101717107859607) (lf 1153052355081388120) (lf 101717107859607) (lf 101717107859607)) (lf 6241820701) (lf 3228003)) (node (node (lf 99516071190675) (lf 6125057697579801018376) (lf 99516071190675) (lf 99516071190675)) (lf 4228309039) (lf 6912794663) (lf 109963242962996)) (node (node (lf 101165338640532) (lf 9932832788) (lf 101165338640532) (lf 101165338640532)) (lf 48933703852041) (lf 16443662517) (lf 98967589650476)) (node (node (lf 11068532865973856059428) (lf 135255500439656) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 64327403610133) (lf 3391773) (lf 1130512367651176462))) (node (node (node (lf 109961364447364) (lf 1130537660177088582) (lf 109961364447364) (lf 109961364447364)) (lf 4362543157) (lf 15101321431) (lf 3162487)) (node (node (lf 7822230220957885309074) (lf 9002758780282980319240) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1153027620231151800) (lf 1908965) (lf 116561923440716)) (node (node (lf 990895282651873420) (lf 1044917583902081046) (lf 990895282651873420) (lf 990895282651873420)) (lf 630859) (lf 1112522164304265398) (lf 7896107283534492270646)) (node (node (lf 11745419407) (lf 9445561718239270469668) (lf 11745419407) (lf 11745419407)) (lf 65426915254343) (lf 3506479) (lf 1130537656821645332)))) (node (node (node (node (lf 4630585349) (lf 16846340214) (lf 4630585349) (lf 4630585349)) (node (lf 101716973740197) (lf 1153012772662607910) (lf 101716973740197) (lf 101716973740197)) (lf 53332287332377) (lf 3260741)) (node (node (lf 918820095354028164) (lf 1130537662861443182) (lf 918820095354028164) (lf 918820095354028164)) (lf 1564851) (lf 1925349) (lf 116558433779736)) (node (node (lf 100615985488007) (lf 9445669789237164769288) (lf 100615985488007) (lf 100615985488007)) (lf 12027736550504451858438) (lf 131407344877742) (lf 116558433779736)) (node (node (lf 10847144912193109417990) (lf 12348751928) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 8117504253868195217548) (lf 1711438234930348092) (lf 1130493675550572552))) (node (node (node (lf 1543577607) (lf 1130533259983028262) (lf 1543577607) (lf 1543577607)) (node (lf 1499191) (lf 8707800060372300988486) (lf 1499191) (lf 1499191)) (lf 1826971) (lf 3211609)) (node (node (lf 14161207443) (lf 8559964864919107715080) (lf 14161207443) (lf 14161207443)) (lf 4094009373) (lf 15906676901) (lf 112160789856286)) (node (node (lf 48932092846103) (lf 8707908114877520871436) (lf 48932092846103) (lf 48932092846103)) (lf 57729796874311) (lf 1153052362330144976) (lf 95668115193886)) (node (node (lf 7046897701) (lf 135253218738246) (lf 7046897701) (lf 7046897701)) (lf 15101206733) (lf 3514795) (lf 1130504670935449612))) (node (node (node (lf 13356032135) (lf 138001863344196) (lf 13356032135) (lf 13356032135)) (lf 7010591510958326464662) (lf 15101305045) (lf 3260777)) (node (node (lf 117110136283283) (lf 738665111585325064) (lf 117110136283283) (lf 117110136283283)) (lf 12953575599) (lf 15638257831) (lf 105565330604086)) (node (node (lf 237595) (lf 101165136543766) (lf 237595) (lf 237595)) (lf 128106595147973) (lf 16443416757) (lf 117659287601196)) (node (node (lf 12684992677) (lf 135255903092846) (lf 12684992677) (lf 12684992677)) (lf 134704470319301) (lf 3522845) (lf 1130534357884059662))) (node (node (node (lf 13624254603) (lf 1130533262801600592) (lf 13624254603) (lf 13624254603)) (lf 101717107974297) (lf 70925010280529) (lf 3187075)) (node (node (lf 1237015) (lf 8560117987306438590472) (lf 1237015) (lf 1237015)) (lf 11953940561512800755716) (lf 7449976939) (lf 1835104)) (node (node (lf 105014031999119) (lf 91270471270436) (lf 105014031999119) (lf 105014031999119)) (lf 128656552321162) (lf 17249001705) (lf 109964048269376)) (node (node (lf 8781505959233624260750) (lf 9445624768634053771300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 103366625961301253300994070) (lf 3359031) (lf 1130534358420930582)))) (node (node (node (node (lf 4630814725) (lf 1130504672546062372) (lf 4630814725) (lf 4630814725)) (node (lf 101716973625493) (lf 8707908139066776682552) (lf 101716973625493) (lf 101716973625493)) (lf 12691792317210304249880) (lf 3211591)) (node (node (lf 25840603750411) (lf 7305541231908302716936) (lf 25840603750411) (lf 25840603750411)) (lf 2056371) (lf 133056612319460) (lf 94568469331996)) (node (node (lf 6715326495144419672198) (lf 1152996279988191240) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 127008023044231) (lf 17248936145) (lf 7822194192156302082076)) (node (node (lf 100067236438150) (lf 108864805060676) (lf 100067236438150) (lf 100067236438150)) (lf 8707854109071898083468) (lf 8657838145) (lf 1130512367248523272))) (node (node (node (lf 4764852231) (lf 1153059504457252902) (lf 4764852231) (lf 4764852231)) (node (lf 65424767508519) (lf 1153030364848652358) (lf 65424767508519) (lf 65424767508519)) (lf 1663131) (lf 3318163)) (node (node (lf 46731190509587) (lf 101164197019656) (lf 46731190509587) (lf 46731190509587)) (lf 12953559197) (lf 9003074085041038983332) (lf 105564659515436)) (node (node (lf 48932092846089) (lf 9530179598) (lf 48932092846089) (lf 48932092846089)) (lf 57729259986953) (lf 16443662547) (lf 7896071241543333707806)) (node (node (lf 11745468587) (lf 129756331606096) (lf 11745468587) (lf 11745468587)) (lf 14430150867) (lf 3326217) (lf 1130531059214909452))) (node (node (node (lf 9740205143286557491204) (lf 1130537660042870852) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 9076653869361651826838) (lf 14832803997) (lf 3260781)) (node (node (lf 99516071190661) (lf 9445471630853560107016) (lf 99516071190661) (lf 99516071190661)) (lf 12819226783) (lf 16577781959) (lf 1490998)) (node (node (lf 1269907) (lf 135249997512726) (lf 1269907) (lf 1269907)) (lf 128106595147913) (lf 1684411689229664342) (lf 105564793733166)) (node (node (lf 8707709974640019669132) (lf 6789149506826970382372) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 134704470204565) (lf 3473695) (lf 1130504671472320532))) (node (node (node (lf 24740957888517) (lf 1153059507275825232) (lf 24740957888517) (lf 24740957888517)) (lf 12416639129) (lf 12987084341976450695248) (lf 3416479)) (node (node (lf 47830836371475) (lf 882780299661443080) (lf 47830836371475) (lf 47830836371475)) (lf 125907840344261) (lf 7315497005) (lf 94568200896536)) (node (node (lf 999903581552459918) (lf 11006574628) (lf 999903581552459918) (lf 999903581552459918)) (lf 59928820162629) (lf 17248985273) (lf 116561118134336)) (node (node (lf 12886327468) (lf 8707908128071660404772) (lf 12886327468) (lf 12886327468)) (lf 135804116066455) (lf 3440955) (lf 16845668388))))))
set_option maxRecDepth 524288 in
private def p18182 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa193c4e3064d18fe26a832681eb112c07a40ad809a02b231ec15b14c50a862c982a08c77013c034462780420192307c04500c9059622e8a7882af055c0b2417582b205d20b3c15702cd05ce0ac817287bb0d1c1ee45d78c1e175a312c6470c89180e32386268b7f180c2df46238c7e188a300c6650c4917d633a85f48bfb19fc2fe45af8cfe16ba212c689084917de34485f6840b198c10245ff8cc619ca2e1c6790b85169e33b85a68927193c24944258c7610922fec63d08490a36300828c8be317fc14645af8bfa0a32102c5f10409000e2d780028b4f169c0014b1582b62c52587c4db06412afe19e8b0e813b057404e446d88da2afa05cc15f0171150e2c8854282d3056c0b4416b82b605aa0b8c15b02e113ee2c984fa82f705740bd418182ba06020bcc15d02f1298615d8a6084ab014c12a4b2789be2c9a557c053155d2c460278b10834f015c0d34b4b853a0a6412c4b49877e1002056c0ad0212067a5a3c10300212d162528b438c320f725a0c6530b8a032a59fc04903de068a59ec56d0b1510262048637083d2cee025832887bb00741ee4b398096136c1924a6f85b629ba59bc4290801092e12582a695fb14ac0ef461995fa186259ac4a309d12cce024806a9527001c054425584aa2a4a598c5ab0c3d2cbe27081a0965b06940d1824b153118ae33f862a87bb129412f43d987ba0f6218bc3f1062d2cae1278a88965301dc2204b0d89c22c32033c14900cd0fee1fe83fa964f01541ff8326964b11741f24b2389aa2c8602583248cb719e432d4b1f895a0f442a545fb8d1217ec1464b1d816604c41e6801d0195019e0118066963713541af8324963315b412e43eb828a01aa1f3c3e708520faa58bc56d080d2c5622f816a962713dc2804b1183de2ab21fdc3fb08812c3e01d8b048c9b19e432684928b6716cc30c466f8cee19ba586c25103492c2e2e785da9613071c1534b07802e1022557c4d7155d2c1626683ef062d2c0e0f88aac9603188c57ecafd09d12bfe219839483d707ac29b4afd8c7e196257dcac70ca1102625683cb05f1101e203843108112a5602b8a9495f30efc202425f879a0be212ec25d052e097a090c005024108d60288324846308d4148823095ef115c243c46f090d2a2602b8a8895eb042c239840495e7037422f83e492970084032800b0131049e093894b0276265a093c139027e253a091c127001a048a578caf115e626040da899895e706e40dd897895e3231c45f81b71175158626284a30a7213a432886770cde1582577c02b03192bb616684691571255e4ab894f132e04bc4ad495792ae252c09b894892af04f4098895695d70ee457145e78cca179a2f5c60f0bd50f661ec844095d301d404a4ae785b6095a572c0b502412b8e2d0848a95c314842c74adf816a03c256ec0e7045d2b6e03a80a895b301d404c4ad7886a0a9a569c0d515a516962d2848a95ab02a40e0807503bd123622b84590621122e2468427091517e633a85f895a7117c175416f82b605ba568c075012d19a633c8668959f07040084acd80860c5a335c6630cd52b2e26e849e8c3b187433b85ba95931a04316c6750c59150624f85910a821102172c2cb05c92b1e33b861c8a7f164429f4ac5894a0d0c17b453f8a7e110204ec10b08e6060204dc09b000e027252ec2dd14b92ae655c847c9587117417e83969583056416880f902e52afe0ac82d3014605d231cc2cb0c712af615c84ff0b312aee23f8ab985d22ade32286470c1505f60ae817c87f30fe42da85dc81eb055c23e83cf02c903be077800901e92ad60128ab3897601be110819280db01bc002806c952f011c03645ad80620c2a2d5c0030b5a16aa2e5c6750b9500060008a96956312c41844aaf849e06921edc4e303450f5e1eb83db08812ab626b81a2955711741cd4aa98aae162a553c20704b118e615782e88b6316c431c841c954b0efc220466d86ae2a722e2c6790b8916ce2d9866c954712f4019830c954318fc30c4a9f86b62a7626a832495370f34388407b82c201ea54cc1ed03ce0a9a54bc41d0c6e0be2319c6630c71176631985d8951f2a3c2ec4a9589c60c92549c4e103492a46162816c951f1a243204a8d81ca0354008416d88be05b2545c45d07c52a060ad8a80834f138c0d34a7f877e0fa2338c15b14fd171e33185c68cbb19c432e46138cf2184a544c4e303492a1e32e86710c2918c63448630950b173c32145e58cfe1792541c67d0c8518ce344867a8b6b16d43194a8188c229fe15f816e8c6f184c33c8636812711840494a7d8c2619e43294a7b8b6e1a1253cc0e9060e0faa53bc6070b9f19fc2e74a7594d20b922f9c67f0be529ce1de83f894e302ec2a283e494df081c536c1bf05820a9a535c15708aa0592534c67d0c0d299e16180db05d5299605186b494c705bc0b582c301e1298622a859694bf03840aa4a5d82ba04240be464b89720c3a055c0ab001602b2306c2e50b7316e430645a98b52192c24945ed8cca17b252dc0b5002105fe0ae817e94b30efc1f2467d8cfe19f252bc6050bc31a242ec45d58c8e1782049c15b01260b140b745b78b6e1752176c46708fd05b60ad80dd02d90bae0ad816c85170bb414582ea94ab055c22582ad02c9120e0ac8469059a05ca240c3710729108624184210901294e13582c905d50a8627d82a10881) (ReplayFast.packedGroup 6 0x42633c0cf0021150e10585428b6716cc17c4c65845a08bc631c02f0321318612a81f698bf08240084c5d86fe270a61ec45d05fa30f41f041e588da0b4c0f24c5b81c2193262cc02b16d9315e0b782eb00522b6262ac20b054d0c061808559097d314e15381c3093d31464ff8ac096eb0b0410b8b74989f003c0924b3b86da2cec1b34c4d8092067a625c2fd0729312610b82a6988f039c0b84c2b88be30aa622c1c31701310e16e82a6988313d42c74b6380562d8a5d7c2c3175d30fe080846b02e530f621c8394987703841f3464d85fa0f9a12cc2750515066e24f856b03360962301c5470c9915ae2b3856b093d17a630185e8987313d42c6451585860baa289c5130a2a127a60ec35318392a6e1a48a9a80f3056c03c4c0d8aae303261bc4c313050bd615a82f4986b0efc5f04bcd875e2f325dec2c317792ec61598bb084bf007412f4c01856e300211cc2bb04712e360278b8c980712ec6014bcb889a2f2a619c349160d0be600e82f8973f011c5cf4bcf85722f3a5d7c45f175d30c615f816c96cb00cc5b2432780ae0c9a617c2d917e530062298c00985b11c42444c2b85d605bc03a8a8c985303940b84c0d840e039c60645d5857611542e7867d02ae17545304c27889a030c15d8156984b159c2b58508984711641db848498431194225847c87f30fe40b940cb80e600640654c1f88d603ec0b94bc18aae2f0212bc10905ba095a11cc45502cd078e11c81e2983b129430c8b0698370d8c59140b5808e02d40a2812494cb001419246c994ca1b2254dc13b15351a2e345869101861a82345c0c9018a1a2a1c8c4a505ed0d561aa83911545077601581dc963f00cc609466b8cd6152a2d9c5b3163d3066088814e982f051403241dd896e07740c84c15804a304e0ed8bd882bf057c0b08057002130460f980aa80df01bc0c98c0f843e0f9252bc455057616624ffca5705cd0f6e02b83da8c13179c30445c7961a1012065c5c701950bd606289fe817f184c2d580bf05e9303613c822e98170e141a582f6981311a45f34c07859a0b9a2d8c3ef0b622c12602c4e300ae29ba601c221031d300604081668a13140c284849e89f311cc2b6811b080911062c984f9088101e622f807900ea110414a816e97ff112c5d84bfd822604640084bcd888e2f325fdc2dd08e6046c0be4bf988ca1e0a5fbc2dd021205e25fac473021605ea5f9c473021605f25f8c2dd022e05e25f7ca8508fd2fb6276831906cd2fae047817097d310e4219840497cf05d45f2ca8f08f92b26234874093ff11342a4859b15920ef420683d493cf236c4ff81b313cd2c5606e8b1497b70b0c5ed4be3837a07425f0c0dd07c52f7e087815297a30a1c5e84bdd809e067a340c08103a118b631686808beb17d410a4bdb81b605a25ecc4b703212ee62b7858c8bab02ec5dc41e58baa07925ebc28305dd17be25b818e8bab17542f74bd58b462ed25e9c45717552f4615f82ee979f13fc228859a957b114455e4bcd86de0e1a316c62d07a92b9e0cc8ae68a0b142c282849e97970ad42a485969793081c1174bc788660e6a5e2c2af14ea165a5e1ca690b312f0607083e4977f12e418640b9878602e2317c5d70c5d2ef606d822e97770efc2014bb98a8a08ba123c195048d2ede070822e88f31a143128478976b0b5413e82ee9767137c1904bb18182055a5d7c0e705d52eb610185fa975711bc2444ba988ae12225d3c4df16412e9625d818e974700bc0c6467188b619c25d0c055064509ee16a827b05dd2e7e0a28ae48d1f1a3c051868c973b12cc52dc025032118fe1af863e87a3013452d42f987a20be20fac04f03e92e6e00a834904bd2e660158190971f12f45c74b89805e2e225cbc47302fd29be25e803314dd2e5601784bb0452064a5c9c02d06152e4625e803306212e3e019830e94fb29f417b4b8d83de2b6a5c5c03316d50f7e01883de96ef12c45bb4b8989662e1e10f8192970b015c3364b8380aa2a725c0c37109f52dfe103825a96fb014c5b54b7b96f22cb424a81930322085c0ea8a99054e09340cf4b7983ae08740c64b7786ae0c325bac1d5054d2dce10382db04b52dc6213840496df041405c4b6d896606425b5c4d7096629be0d281a3032629bc0c84b69897a064a5b3c02706c201a25b2c4bd03212d8e0ec819096c304c45afc04107e216c62d88620966302cc039801916612d76023814700c92cc6598804096b700940c64b59809201925a8c04b06be01a24fac04b163502b60f780ac8c8b009c1b18068873f036c161846105d50e661cc842b073d07d60fa864492cf259c1f889f4862f12945a8404180820c5a5abc20704552d5627081a292c3071c24f46798cf2258249dc55707c118de1bf8ac4883f107c31b82f48cc7198c49d4b538b9e29524c1c4a109d1198e331898312752d4630c86649307012c4be83a70652136c4c14b4f8ca613a216bc2d705dd2d3606b80b88ccb006c33242f9895a0be253cc4b10619298e15f82ea93fb0b640bc49f587ea27f24b3c96307de259a410c2090171083610680b88d130f8c21c83968cff0124323467987e20fcc4fa46638cc625f2325c04900d10f7e1ef864a8cef012c191463f809618fa33ac37300f519ce4108823088119961c08ac48a7b163c29e858c8cc70e944bd464f88620f92323c1f10c8b13740d145c78b8e)) (q (ReplayFast.packedGroup 6 0x9dc5db4d4d89aa0c826a5cbfb0d45352627683668c5b2f2c2a4862c997b0acc0ab4c2d809e2ab2606c5b905152f8622f8be081a30afc66140b981a202e25ffc2c318192cc622b8c2c8ee70acc5ff403f807e2cc2384c15b043e32f44684233858631dc62f82328e0f1c243b984170e0d1c2620d84150e111d6e16582c90eb5351e15c85969a8b0adc0b34d4382222c5a639c0e10aae31cc649c2851925284e0678a129a8311a423287489a7f11a435d4a7b94f62af269bc8e908fd34ce271849e9a4700b418649199a66348a25fc555031212fa47fca2311fe34dc48c4d3d887210ac1f24d3b852e0a3c1164d39956e0a2a498c3851261311e1618c4684130f0c1044c4382ba310a691cd230d2528b615681669447288c5168333147534de198890a94470cfc1a58a229a6b12dc2874d338836105434b4d318de20ecc3764a13878e284a633caa3061216b425c82308ef712c4187470b8e161c24208877a8e17105c205870a98a715fc1194c498586317c63b822e97cb0abc6034b4d85922ae2104c20916992dbe25b8a5a942708245b74229954608a2503c21f1a6126664cc897893f32d94114c3e304520f824f6c2c118a5279625a830893c7008c633806a93bf012c47bc02500d123a6547817291b311a45f2817291a3087462448cf91b223a446881ad0372233a474c8d9037606c446748d191a206cc4ef48d991b223a40d481b5119d23a650381ab11ed23664f689e5035e236246bc9f911ae06b40dc88e891af235c0d989e293f327e448c81ab142534c6551822107cd34be161815b1a5b317c1534d2b809a01140a84cbb855e32ec64a4d2988d20b34693c47f151e05d2692c2d31811091e167824697cf11a41668be69a47105c3754c4f8016313a079c00d000a03ca663c54d198d34861698c1e839f17940e74cff840633fa68fcaef174605a261ac45f1869347622f816e81b3023406c816899b7001c66d4d1b828e05f2651ccf31945343e012806494d3118406c8d0e85cb0abc1318bcb14d20b9268cc557176d345e087804502a530a622f82c5011a30a263ec26518f934562398af89a2706144c34d118c0a3362687c08f02d50a8622082a09a1b15142c24d0b8aca15a4282454189be150267fc1bd056216ba535ccff14d509261338248975b0b3c5d648e194d6298405d88e09a1333f453d8bca9a0f09c42358bb09a0b08443064cd58ada16322facaad0b1917c62fa85f08bbf135424f42dd85ba177a470c54514b1174666a85d084230aec108425797ee042447082569a0712cc0c94c898ada04446444d01831610e456142118b9e19f4535821114c133fe1098a6099fb0acc22780c902ad33ee16482e6987f0b4461f4cf989a615ba67bc5cf02ad2da60198b6899eb01140544cf3801200340324cc78aa6127a650c2651415175e22a82bb0bae08e24ccccc7133102666788ca1013133c60058005013132d616f8cb499df11741ce843907d133b6010806519d7009c1cc4cb5996a029c023817899d3338c012822a99cf06c44784ce58f5616543d34ae7838a022433a4a8b877e062e17e8a8a822f045c57340e381c6062c1184cc989d63322671c22b19a60642670c2070aaa153c0cd4b098b262c2266fc3bf08ba0bf41f04cdd88ba296262ac59118a92a96014802b046122f622e8aa49177231c45e81ad1175336e00280a88043189c010800b01292fae23082c317d5336615582e899af177466ac5cb0281327e16e8c9e95bb155c56e4ccf8aae117c6674b9999a62e641154cd3845612ec1174c43840e310a668c5450aba161a667c0e714b107360de81cc999b14742c74cbb94d20ba22f6c2d902fd177e239811b0301078e2ed85df0b5e17b40f145d78bae32ea470ccb104b5233e47088cf036e23aa665c43b085a0f8a53ec38514f932b665688bf131206cc4cc4cc989c2161a235ca7705cd0fe61de846b07f1195632e86548187113c15680c302ad331e0d68988998b06740fb410d821a2b9a661c2d905dd3306005819e80f710cc043807a997f0aec5354543878a15942a78542847f264c11f899c997b10b428a4ca580fa329265dc6870b3532e60be804d02fd32de16080e3011a05a265ac0650c4e008c0b44cb3886205f264bc2010b5d214664b88f09053214444881b7105132c6270804f034532be65781b5035e25da657c8bd035222ea656ccad036206bc4634cad931e06ec45e4cab84320a9a654ca0b11e206d44f54ca7836e25da652c5b70471328e02381249943002409245f7809206922e4c5f70b9129ce2068a72993f15b408d825a993b03dc0be4c4788be311a2ccc4510706166264dc005033d326659781a7033e014c2034c9791be06b44944c95855e165a649c55701c208c20efc29903bd3246022804d0299323e087831b080d323621484390739322e53d8238978f109c5e344438886299a644c25d07b62c5a643c2c1031215541164c8589ea162a5a3c107168d320e02280688173040c05c4af3877e2bca63dc455057631ec0ab44f389e615542c54c69814e31a2640c18701be08c25f5c0e317d531fe0c1822a98fb06544c44c7b94f62982285c2c10a1606240ef4c7980a6068a543ca870a0131de06980e3002131d653b82e898e72d941f34add85862b72638c6390c0a31be2f0846c98db0bfc59d4c6b853a0a4c1164c69814a) (ReplayFast.packedGroup 6 0x20ec12a852d0cfe22545ac87c5112d097e196861f0c46184c32c825f0fde221c42781b1107614b433f8895186e225a000ca0f098e202c19689890002283c21d842d07c2158c2ffc8010362200a2b1c4c7004a202c19685630bfe221c5a187da8bff00945ae456396ba1fca120c5350b0900064058a0f098e0cb402487f70002010431085ff0ff60f2c1e788610fc214e42b18237048217dc420849509451fee012832d147e2d7a000c80b141e1fdc0248025065a226c5ae87fb0fe60f2c0008a3f82560192000c3ef000216c244dca0f0fee14cc2c547c5941e00941968295053e30dc1d484f70ca6196c3e28145045e064c0c684950396076459f85010f620e143e647c585360a7c12d87c503de31323fbc4c710160cb427082551136010433f8b3f0fed226e263832d1601224609b8b5e910f009410f814919e603c2439c8910b2a14b44444863865a13a2419c595112120be3298c368f2b148c42e44a3805e2e1a249c84b03761e9a1cac1b310750d564318887160e226a196c32d06aa201c3ca833d10150d0e21e842d072e07741ca432d86aa00941968d0316d20d0c51f886886870d541968b69004a340c1a1833110190d0e51f8858865b128c0228355065620bc249866b06861474419832d0fa20ea443c48338f9a0ea442e466b8cbe2a8a1a1c3430cd5124e4178355092612cc25e834310d1124e1aa8c15105e0094195843d085a06440ec84928f9f1f3c1d3886c8faf0e8c3eb482f86aa20cc417883d8a6621a2417c4a306aa012441781b110e520ce2518049107a0cec43981b1106521ce1aa832b085a10ec51f8a47171e2ad4607483d8946011429985230fa60ea444547f78fee0ea43e2466b90b20cb443a44a3804a0cac034449387362a8c24984a310ce0cb443944a386820cbc432449390a6215419a885686ab0cac1aa89df09250d566b58d6d0656128c42c84bd16d22a8c6998835163e197c4448355095219ac446465f887a10b458f8d6507350d562518d6d1ad6216451484db111610d42168593087a0a9425e8541111e34cc41a84c106562e3c5b48355111213dc335865f111919ae11081af1091197e1e4820f0a72152c2d48666894735ac1958351094606ec0d9865f152a20b232fc3130b2610f41528435085a00cc5b284bd16d228a45518b8f039634cc2a0820f09b60de41e48a4f105620f441c8ab3162620ec32f85390cd5128e6b583130656128425188550f5b14b442d44a396d22e3c2ab8ca8892735ac6b6832b0f4a1e745b48b8f0926128c2ab87aa892735ac3ce84bd1a661e6451484db0f5210d42168593087a0a942a087ad09820cac0198d6d0f4a359c3d083551ae21e9c32e84f7092614e43d58ab303621e6a6b8ca2909b61ea4551837916ca072c1aa8b130f4d35ae6b5834b06560d1c4ef87a29adf14b43d347af8a6a1eba6b5cd6d1ad61e9419589de9adb12cc2ef4d6b869222026b4c36d064918de00b86369a67164c2c88d329acf0d343d14ca98942128c44a887b06aa21ba515c5931455177e2c985910bbd302e01581d915b12d4629a858e8027004c2508c0a96430e1417b4a4f906220b44178355106d291e423833b10850d0e52383370686214a523c8650662215251fca3f06620cec42b4a3f90ce0d1c4294a39827a1072515c4db0a2d28a62c98591097a127a508c4a907960dfc1794a0f894a128c42f49f7809223da4c4cb01008125de25c8d50922f168c14182d691e30afc0b4456387de13342b14661843e2bba2b9c8bb037206cc4bb456b859a11a455d45278c0e182c2e7867d0c4a134e07a8a6087fb03e4560826719ad0fae023802307d5071e1fe8bb283470cac277857309a615dc330800511e200c401389891a76068c0d289170ad6149c28d81c7170213ec69e8ab0931315dc6af866111e2009c2bd803311bd245e48b8989147e0ce45234989867a0d3c51c4917923e245c19a891291bf32a40d788de91e3198400284d3065615dc2998325131228e45148341147d19862bb866111e214cc4fb8909123e0d0448b49f793ee0d3c1a48a2a93ef28c41a28a4691e315dc6af866113ee23c448f8a3f170a06bc50b48f1865615dc33089f711e20d3c6af85770a6628e45c281af142123c6277830f061a11746af857712262e1447885330a52359c6b288df8352237a4fbc9f7066a0cf4299891693ef247c19c8d6c8cc315dc4fb86610a6626264c48a31065a291a4c4c313066a2622330c9f70aee283c5148a3f068214cc4c442fb85f61982507c4d306562c824fbc32b149e35ac277830d061e357c2bb8b510c9601b45078d69173a06a44fb4d699abe15dc22e850d035227dc68185331ad135ae1958a4f1abe15dc6b549f7983627da6b5cb510c96283c0d48d6513ed293e2bb8d6b0a66291c28e83a3149d35b62998a469ad715dc19a8533138535a61cd84391781359e27784d307362ecc1b885658aca127a6b2c1d916c9358e09a83f1083935860ec8c589abf15dc2bd899c959b133c566498994560cbc51c497992f226240d588be9abb31d452a48e78352239a6adc2bf1a392a8621c842b07c10bee55082fa9ab311741f04d3b864e15b4544440987961022177c2bd1a760bba6aac4571aa9355e542847a9aab0f8421884889aa703e416888d89aa3115c52c4d4f850e168c6204b0b997e2c2c0b94bb7840e))) (q (q (ReplayFast.packedGroup 6 0x158e41d85210b2a20fa179c5910b26136c24f84bb09920bcc1308ae085e716442c984db093e12ec021832d05e6186456242f3865a007430c832d05e60f242b183cb0fde221c3304563908e221c3f343958482010c19685930b221e943d4879d09b6127c25d87ab072a260c329861314221e8a1cac7a509921e64151c0570c8d0906021832d04821e943ce84c305461e2c28b86648547010c1d5834318160e9c3c7425180ea2b440328011019a0baa120c24109861284025802509ee0cb415184950976094442b885f186e194c32b863300ca04ac19483ed0c061072128c32d054612ec12084c304a20cb402183950ac610ec21683e106fe128401283ab06860a7c32d8613162619941ee81cb0f861fbc0c68493110e2ef404d45638b6628421cac04306fe130c250832d110a0e5417985178c2609421cac4c3094213dc1968c370c06194a151c241004a06440ec80250322072c2508043065a0a8c3dc8383186e195458942a3804a06440e584c30942010c196837f1626196c128c65313050906012804309ee0cb442c84ab06fe09040c88b6303960a8c3df424189762234021885906fe0eac1a1842d087622041f083cb0f11010e1208043000220f41208d6d1019090602182410f2a09040218251072913160238c16872b00041ca84c50a461ea2262c35d1672204a128c2410086094400083958a4621b2128c24100860e541aa8523112e094441c84c90a2d094654482511132131428bcc1d11050e5612080430a4606ec42642418086090438484c30a2e0e542b186130b6206ec330c841108e213c1ee8b950fbd16c602182410a8a139c5a84563898612841968b4e872b145c250832d169e1e7428b84a109fa0cb4309803b0f162d8c25d856284831e1438484c30a2e128419687ad0ca6184c1aa85b104821e743d5803b05f21e2c3c881d90cc1090628b8355065a09041ca43558b221e4a120c6130a8a09042bc859506a909062a284e704811eb628b84a110c51e1600088068e13145c000832d04be214c4338c370ca6184c1ee87e3172a21bc2ca853510e116ce309882e8b6310d421d84e31512015c5958251080a0ca228bc52d1021097e1ae89de80870d0c021850f10ed010e12f8855000221946b68875094a0cb428b8879008630da28bc00110ca35b443a85170b66211228bc00110ca35b443a851710f60cb42d88831151208dc128856110f916c6000886504be21546b68875094a0cb42d880438ca6184c01d80428b6313242744517800221946b688750b2212ec5ca8d330f0a20c40d8884484bf00044328d6d10ea0d0c1968295053e097c3de85b110ee145c43d84bb172a300c5d28d3319d220c40d987a08a2f2154252803b0c26194c28b8845186e21e42d9c1bb03621e8433f88308b63164c69a451790aa129401d86130ca6165443f857910fa1314274425f800221946b6887510aa0cb40158aef0322083c25d887b04be087c24787e484bf00044328d6d10ea0d0c12f448f894a0be42d98613091e2d3a12fc02b03222bbc14a829f108a334c0dd87a104be124a26cc6190075010e0ec87bc8003010c0008808862f0ea43e842a3950e00ea021c7ad0a3a010c3d6800106860c4c2c987c5062e0e941518c0b0f6a06cc3d7878a85470a8c14d87c90f6206c40ec87cb15de1c2404d43178f7e00ac0ec8ad9074a1f4a021c7ad0b620cb42c983a50f6e1f1418b88890fa620d4255803b03e6010c3088ac70a2e13644478b0511010c5e2d8832d062d1f160f884dd0a2d1ede00087b38686143a18bc4c7062d1eb61d188128b63000442a85b10f5a147442c450f8b26143a3d7c025008a0d9c03447ad8002215421a829b07460e9442e87cd03ea20b40d881b310821e74012860f1a3630422d8c3a310b9143e25b81db0a1d124e0ec894a84bf036c04d403b80362c82009c37f07021fac0ee87b28003202c2998313065a16440008369002621643d2803b04be12ec5ca8ccb0fd2156c54d813b079a08840a885b11092223c0d782551069097e299801310b200043d2880b065a22341e58c330c22185c5638633157e358c44787f504aa20d40d788490af221ca009c4c70002202c19680130f3a06cc41685230a5a217442d8c370ca22b1c55f804110c209543f9401384be131c299880b062600041b485910926004c3c9c4bb172a1e161108ccb0ab5004e296880b098e00040098895183a1e9a009c80b0002131c0098785072a1eaa3c2c595183a1eba009c80b0a46004c2b1cce50f5d004e1968563112e30dc329861300260ea43e18b8d0fb1158e2638c1c89271e6c29684930ac630744274563865a10f421684bb172a2d8c66587df073a158c3db425f898e14cc405831300020da4196843d085a06ec0d8879d0f3235bc296825f09762e545b18ccb0f220e743c58563879a0e143c2425f8f3a09843d583cb11221e4c056c2550b150006299832d004a000425d8b95156a064440680ad094a097c3ef81b10fba14b433f81d90fd61fb43d98c37003629f2056c32d0a66202c0128001156a203426388410f5a06c4416867f16b2217461b8651158e01041d487f3015a1f3212fc32d0a66202c40684c716890006299880d101610ec21683e1004a0cb42638a0f0002217c12f80410ff22d74000880b065a131c21d842d07c2283c42f825f00821fe4012884f0362) (ReplayFast.packedGroup 6 0x9e4103849d092a066a2ffcb6516de0e622fbc051064514fe29f83d70ab51546222847c819732fc065823887ef0ef423283f6887f11bc5a4438d8c9e2ea21c5c46911d211ea058c4dd03e2092c0d0406f864a126c1bb406b953e00145bb401988722a8c5c78b69003201ac52f80e104422c92035c4bd00d618b44d78019118601bc5518389135a0d3c349406f827604fc4a684a3132901ae00c8aa3071210fc219803316ca2da425e806b094618ec21f8001180a32b2035cb8f154610e45b4855716490066551837106e60e241c5838d08722e3c1e48b69041e00cc25e85f700de01ac00889e3025602c41048a13164a2e842a8892f1366057c4d8894d093e00642608b41130501be024806f0096262c0d889b08bef2a8c21c8b8f08ba00cc5b485f718360e244d680450bfd18ee00089ad118626c40dd81b306a226544c58b7b16ea013c02981ed02f61b2449e462d95460dc45b484bd09aa127c2a183208bff24f428e87848bef2f04035406f8096265455a806e8b2300bc5b544e1804a064a25ac44d0c5910ee013830a80271c3438585ff0bee10ec2738013103a164c2c8863b0b16138412a8d3b093e19cc25a84c70a421d9c3f8884d1096010457d8c368c77164c2c884b91a662b2c31d8673800219cc421463b80021d9c40f884d03721e6c31d83a90f951d9e00081b70376209c3cb863b07521f1a386c43b00261c32385c43b00261c2c386c001104a06dc423470b8bfe10ec009870b0e1a1d9c0db88408ecf129c0db8843098e06e43cd84e9098e194c3288613158e0f7402087df07d61fc2386c0010ffd1c2e54a85f68bff004c21d85f70e1a00042ff870b0e1b2a54523470b8676000454a8673836e208a2ffc1b7104917de00985ff087510f61318cfa88772074298880c886b1cb43b38d090f0d0c5e26b85f68027207429a83170026000440081ad0ffd0c5e385880c8483012c0344013903a14843858a9500262a54000824112fa219443c81b90f4218ec18b4241952a090421a80010746209c0dc87a8886b000421e8435085a10ec3cf81b90ce5090631d82410f9d18ee024863b03de2a4a009c01310e91c2e2c1881c87c331d40b34293877e0f82115c29d052608aa206c70b081904860048120881b1df43c0840d0e191e765a986428f2b0aa413882e68f270abc576479190a206ac0dc8a1c8c2b18544c347898b4630e23c2c3a713691c261c0837f126519ae4d08931137d1976225865c8ccb11242cf8c948cc32adc173465f875e11fa1fec0c507f9197623d8a850ee5195e547847a8c5f155c61d43d599fa18bc1ea439d873a14b41cb41e5837a028c0f24655857a168c30c4637856a29d45e5461985b22f5a30ac8cd0356264a301c5451a9d171e65789788b67190c2d8c67d179509be137828a8b5310dc24445998ab6163a2b1c46f0805150616c8b9688e311c422dc45b0911143e16f8bf289ef109c17544db94460cf41a9834914491346197833b1201132e1a3890c892711a41688d36891f0e8c4eb439594f630021aac2bd122d0d0e1c189a6866f0aec2e7867d0b3208e2196c545017631ea126c07d1916295a125c24d04950ca6329865b0cd21404248854a80cf0124033403b895600ea0afc15f138a26ec19b89ae854b0a944ac83f3136d0a961f883ef12bd0a7e1d2894082bf057c4de833b1359057e1a683351361010e019800102be3012000c04310120ca40008b69053e155c1524329853e00045b48557171d0a7e000829f097a128c216843b07ca0bce5c782a5876a2e4214fc53316a1094613c8aa884830e943eb404384a20eac0008a290cd6010c1b18d6d09a21e7c1d187a8808709040008b690756197c5c8866b00660a5414f804306d634645ac8803101a06c4400424180020eac32f8b9116d212f42c9843d054a10d4216824084a30eac0008a2916d212f42c9843d054a10d421680590cd6197c2768b9106d609060218541155101be2518b248087000425e8033085a10ec037401390d20e8c445400180860eac00080590f0a35b4009836d1529004e00987851ada000402c8043065a090442c8835002e12ac1bf82f70c2206bc4248355111a0ca444582f309960942194c52110650bce3e983a71115094642c84ab07560144128888b09ee16a429c888f09be35a2128c1f3145509060008241036620b2120c0430026000419686370c26194c0d981bb10560d544c184c30ac620e2009c00100b21e146b6804307560db43c28d6d0002010c1d583430a1e22240d98a95106d000600980011ada1e7c5ce81cb10a612cc02183ab06860cb42878b6310d61eec255837f0076185432e8b130a3a21b2009c001100e010c1d5834304820e54009850f0f4d004e12885b10b660ca43e085910b26224c26d849f09762254252804b004a010c1d58343065a191c24981d9106e063404d82f3041e036c2478012865309442d885b3094a010c33286130ca6012c19684e909920ca441b45b380860eac3d945b18b26164442d885d096e136c24f425180860eac1a182510a1e216a128c32d0986010c25284e90ca6184c332804b004a0eac1a1850f052a10b43e08251074e1f521cac24100860eac1a1850f111109061208395101a20142d8804b065334cc25d8a8909c60ca459e843508762cac2e345178a2e28422d8c81300860dfc25082f31001)) (q (ReplayFast.packedGroup 6 0x26dc26387e30029013600a804d172a2762026c0b1065600644db84c7139201344af80410c46196459a404d801a232c0588361138200644db8815008e01344c887c909ba123a026c0150362097c4cd4019801a232c60d83590162273a006c015001a273c02689851712266c40a80310032257c27081f28033005400689cf139201344c28b89133604fc02c881501ee054c0d78991003216420f9c1af1321013600689cf009a26dc5c281f2809b00344e781ab13222c44026894085472c4414f400d8546005400680b1139206cc4c88329136e131c19584bd0942128c5c8805313360f24448895e801b06cc4c88329136e00344e083a51282013c250400d85460e3c1c980b105fe0bf40d9899100b2005401884a10946003402981530c7a03b2250c015006220540dd81b913361f1c4c24329902a1f5c151c1b9130902c600a80b11336097c4c281b9035a232c033899084bf12f425140b1802a00c40dd81b70362232c4c289910fb612f45c780e1032502be263825f136d00fe0588356802b00544e78815007e232c05789b7054626143eb81b313210a8e00a89cf007e06e4465425f8992130c4c882a313ad02be01f88cb002a273c05781bb133502be00a89cf098e25444e4803f11960d4c40a81b9130a00cc55989d9079e2d840d9895f1322014c3e3403f939200fc4c28241136e00544e784c7015e129c0db899b160200544e784c7004e01045ae895e8483009c1ac824083eb2a544c840af804e00544e7832b067609044db403f939200544e7803f06760d344db825f138100fe4e4803f136e097c1ac861c807f30544e984bd16c624d405780270326083c0c881cb002a273c2508951098e00fc4e081f513362ad44ec83cf06522cd20fac4c7094213a4329865b16260e944eb894103ea06c44c8461d982a009c25e819316c62e3c551845d0736155c69e403f802a273c26384bd16c624d4013895106c2320c0348941008e00fc4af40af86f20e0c5518361138101c60fa848e802b00544a080af00e2232a2ddc94100e3306c03840af802a02bc299894113820e943f340af802a2504057895f00aa01c2026c04d0a360d5e1d489d6815f25444e4813b002a016407b814d0032261405781f383562642057c94100ae01c629989b7009b0e944e04019800a272400c8407054a1a6200ccd6118260c4c1ab8b770a662e3c00c8aaa802b2544038804d008a0144027895f119626dc4c8812d002a27243f0833d0fda187456640719392205c40a87d5130a19b44db87d1132200cc4a887eb1196005409d833d182635845b68d0313a624d40e581d703aa1fb42de85bb0b862b1c56682a50a6627041d1838313ae02140f98071015e05dc69647ed8072017a3f5c03306c6320a3eac7d5162226423f4c52913a51f9e33689b68fab06b44e787d50c8b011432247e580a22b6a3eac1ab1195145e1a489c889c706ec465435d933606dc4c28c1513a60cac33f89d7049e0d846b28b65186e270449a81cb0ca60e0c32d87d4849f272419589a906ba26dc26383a7132219fc4eb824f133606dc4c28c1513a630dc32986510c262b1c1ee804112a213144af424f8cfe275c26384e3004625441ee8611158e01041d4895f128207bc12744e396b22d74095814912be2d7c1e68950874f131c0d681b1130a266c0128c15156a2d744e989d912be0f2c0208b5f0c3e04c430989510076087c49a81d916b50d76195835d13820e9c4c884c9035a06c44c2899b182a2ad44e9851713b10e9e33f84e313ae2cfc1d389408fc71314020895e8fc3013402882a4834716240d1858e8fbf0edc57147dd8012001409247db804a2cca386c773150a1c323ecc2ad0c0a181c2f085cf090604c40ab47cd84f21f323d6c45d0f590fde20583f68faf000460245918002164230cc2bd0c31134619e84d08fab128458947d3800220a23e8c001171513860008b7c890b115c242411184fe0442262c0230989003e004800e8527115c14944b389661382283c50718891e5e000879683c70b3c0f140bf803a02fa3e7c2b314d5026662780988f9b0b6c67047cb80022dd23e4ca2914dd1f1e0008b7a8f8b000446847c3850a34623e0c27f19a91efe1668cd88cc3198423e47bd98de19023ddc2ad1ab91ee647281ad12191ede13f8c888f6b15cc2c185c68f3f03043cf47b38576167c13482e68c77103c610445588aa0ab4174863b197516a621785a88c771514303863b04611e660d687988f631684611426384c60b245e2423f847e277231bc2c904c618da235c4691581030e156846b0185121623784848aa3105c2a847af889232ea3d6c3b518950bd627f82f488e3168423845738ae622ec4c781ab13011eae15289af13920fd44ad467992ce19e44f8411182222c623d4c2b31a0d092610182488f470ebc35b47a189a223f204bc00b000a025a3cfc5d1197d18be4ff81728bfb18bc5518c92845f081c13b822e889b11342fe479b98de17323c3c0fb082223623c2c447059a167c27f870a8f03104423e477d82fe32e4615476788ca1542007c00f001a3122386c41118411c2e1578bc305d119ce142814e8c9f173c33e88e08c7702ec2e78cbe889f178424143d599ae05ca1e8c5cf0cfa32fc53885968193113c06483d4849f093c626407580c60184008402980ea00a41e8462d82fe0a3c0b7419b8936) (ReplayFast.packedGroup 6 0x1e0a14ac2070ba9067e5ee819f00a627f212ec18504ca27ba127c0a3127109362248abd04972a0c32f41338a8a04ca11ec5450b1500760c68ba50039062e223865e81ab03540c5421d89720c2210bc55719bd07d62a28c84830315a42b2402985b211cc014854082d711cc5fe818081d70bf405840e58112023c008407982da0a3c5f94071876a01c203bc473175e0efc22f815b00f2296417583e302d6154c1478295060614fc0be807717f901e623983bf01aa03940fa807917fa004418d80ea83eb11cc1df845f02b605ec0bf862d17fa0a6c5944029805205f20f9c10b01b619ca069c3c70226034c41041f1850e1e2205cc0dd02da29a458a8291011202e45a38011051e32440bc41ed85be31a40bc41dd857e2f520edc2bf05b21df20e4c3b70b49063e1908323092a0014186413f861a0a4a09cc207193d02d617e80b50a8a30f455084fd049a2b0a099c4fd187903c6240849e81d711cc5dd40bf944224a40d78a1c80e30bf422e80dd17c201c434483c307821424044807509da0db205ac45d18f6298405d8685194a1a22058c4f5076a0db202bc417179612d434284230c4a1542027c04f00ad02be00880eb01e2021c68e4083858a05ba019c033156501c63d684390315019e1d88aba80bf279c02f8a190356248202fc1b9035a23b202bc7091259013e33587090685013646f8a0b13de06ac47d40418352287201fca21141606b44f7403b8f2221444f581b3140500de3da8614806b11bc3d8402f8a4207da015c44908f22f2a00fc4490b3e1c2a00ecb65005e0f9a00bc45f151a296200ac0b3007a169a006c015139e00344d48017068e272200cc4f702f9005e00c89d3003a005c465401d803a264400a89cf102a205c0dd81b9133600d44c24017802e00544e7800d049d007600a89cf036606b400e88ca8033005c0068015139e00644c881b3003d006600b800d002a273c00c89850372007e12788ca8033005c00f800d135200544e784a5102a006432389d709861f1c01584d91269007e00a89cf13360d742714019802a273c40a881700160014027804900ae250446589b70376266c5bc801903aa00fa00ccb79031a064410b8495092e2a640d081c90495005e00689a9002a273c2528815102e00644658017037606cc0dc899b1322261400f803513a613a43298613072200ec1bc89350056076467887c6806b12dc0ed8c13031e001c002821d042e2cb454c849b0392092c0cf401f802a02bc4e74019939200644c88015139e00d44c281b71336019c4a8801f136e131c00689a907ba1844563804112be051c54b4035803227dc4c8401f83ea006600c8985002a273c00689a913be26dc1d389c8803b30544c24019802a06b44e74015802a264400c8985003a06a44cd401d8b0616044ee89d90b2a1fa200cc9c90032232c4fa89b7004a007c00a8991001a26a400e8b89156a25444ec82f90c222b1c5668b5d0549007601a8019119627d44db801f002a264400689a9133600741f68407159a18843198037098a254201bc3cd147100764cd801911960d944e089f5136e007c00689a9006e254400e813d009a2764204847713ba0e8c28c89d6809b266c09e89c1001a26a41e6801d0032232c00f8d61182a1c2420f84770afa277201bc99b002a264400c88cb13ea26dc2678b9d09660b0400f800d1352205c5ca89d9079622444af80b5173e2d2c6214035802a264400c88cb13ea26dc26784b3041e007c00689a9006a011c4af82a5080e010430f85c5163a25445c4899b04ba08f43b74035803223dc465401f8032232c00689a9065627241978b23136d006600689a90a2e00544c880191336007c5c481ab1309007e4e4800d135214a44e984ab12a22e6c30d85bf002a264401c800d1352005c4e4813b00bd00660f980158a6600544a8800d1352006446589c1068a00dc4cd81b5130a007c00e8b111ac2250449a803500e60e0402f85bd0b8602fc04140378032232c557895f006e00344d48345003e00544a8801d00be16f430982f90161007e00c88cb002a254409c812d13362abc4af4019962225040248019163626da00cc3a90cfe275a00ac01507da0064465863f139213141524019803e270400689a9002e0d14026895f006e00644c28b89172a266c4ec8133095a017c2de861305ee0dfc1c089d303ba24d200cc01f138206d400c899a809b2abc4cd84d7009a31e200fc015003e0d6c4e489b7054a014c5888b0306ae250200fc9c9003e232c00a83ed064e135c1528aaf18f201344cd401f802a0fb41b2863f13920fac1524015802a007c03888cb06ca019a038c00d13522abc4af80710c2e18cc2c089c913b20d2409a83cb083901c600689a90b02272461989d8803f270400a801f1196019c1af89b700e20a7a058c58113b1007e00a8b89130a270400cc00d13520d1400f8aaf12be160c4ee8581139211dc4ec81350811005600a88cb133600644db804d07b5006600a88cb1336135c1898019185a2ab463c81a11282257c5f8813302a6101c38080a30df5006658880191281013640a8817036a26140178b6d1a0607b410c8a6c80330ea40f889d6802b00541b2835f13820a8c4db40158046192a006c015139e003446586450b7500560588019136e01344c280150c461964253832b098e13a200ac00d119602c44e4832b0032)))) (q (q (q (ReplayFast.packedGroup 6 0x69c4e584f50b0a155c06c41a7830e2fec23980150a860e9c1df80550aae100418c81a709ea141455480230ae614840ea8189043e127c69e84fa874f061c5fd801509ea0c7c203811900460e6e29a836a863f13d400a831b034e008c06c898d138a06cc4624023858201943138d0f00460f4a0c3c473002a061c4e58919077e01542ab8401153a16120c3cbfb08e6061c1df8af90802069c0368b83046b2aa45038572830f2fec054c91900da3264462898d035e06cc4cb8583138902762c781a31abe09a436c408b95ea0f14085840708821434142808b0b1216342aa84f509d62a7424f80050a0e0c3c28d84808117042c2038be908822bd42868a130122022c1da8c8f07360ea4175408b878a1434509809d092a0c7c18782eb0152022c646409d850a08d41d3809d052e321a048c2c1030e024406f83d2874f143424f83250a0e001428f83a68753022c054423d8db20ecc36d40f18a4a13ac21e40c78a6208f43d740a18ab20ea202ac3bf0802015457c407b88e605742ab83bf19be2c9422e8d5902ca004c1ec83c70841015e66d82dc802b1b9c224805708461b5423c80f1002a190c32485b900f61aea00ac46708fa197c15483c906560fb40fa86b7059a1ea420e863505d20b3423386050c0e17842e7848302ea295405080c7002903c623c80190d3a1b5415480570846112407886430c9219f42dc8c950746301c2a286a304c215b464240f188ce112432f847f0d520eac2868cdf05fa11742a9854d17da03c223cc4790daa015c21183bf089213e424786490b720e8c36f448f88ce197c0fa86f088f31b54233805708460efc00c844909f21a8c13183a30a8a182c66f86250cbe1aa2211c01906bd0cb60518d2883eb337c1968a8a817b07d464a408585921ea202bc01908ea112402b86e10d9a1a941d8846708fe190c2e78cfd0dca32f405d867d05661f3c2cb864f0a8a11741f383bb154625f202bc01900ae0b9408884490846119c23b82cd0f5202141d183b10d26091436c4085859a072c30286070bc2173c2418175145a295401e8073018e02f41d780850b4e170223bc3b10d69108e02b81110032108c30383a3076210d436c83bf09f1108e08882e50b9e1dcc239815d075e0ec421a86930dd20efc085845d078e0faa172c3b10d4d04461d886ce80af006402b844908d211fc32085e1090619242dc86430b9e0444154856a822303dc35082ad14aa301c05d8261025e053c348405780321b54211844908ce11fc32186490b9e16e452a8773074602ec02b868d0d6609fc60c40578746173c67e8111077e015a088c2e50dba042c0888b1688471124350869d08ce11fc32485b90746352a210c37317fa0fae68a83c38ad20f0a1d3c30f09010e962ad85848723190c32485b900f50d7e37986ad1a121b52175c3a701160042172c68b0d561a5c06086d284971b5c36386b30273028c5f3405188d2349a00cc09300a204e437386f10dda1b5415783b300320efc61484230d36106c13884210c9216e46038cfb0d76015e27c86de80331b543798057082a006469f802a848b350c088ca95022104e602880930892333c37386f10de61bb415784150766108432485b902722bb435d413980ee0d7c36f8a530d3502be37784150dd101de13c813880a30b14028816d00a2024c22486e70de21bcc00c8d3f015e01dc36a40af86be014200cc47314ba00641af86df05ca1b2a03bc24b17950146162805108be30a466786e70d361b54157827100ee34fc35d8ad305d60b34057862f063603dc07c8b170dbd014606c805082ef0ebc34a40d98d36105c3794051865611240288d3f08fa190c27a867d138a1b9c35d869b1aa6199436f85610ada0032028c44900a20b7406c405180ae1124028856d01b31b9c34d86df055e0b241c8408388ce1982028c0d308e60b144e58cb7048a01441d2817707d605a2028c4070882014406c80828847108c61a444188522dc221ec4fb093d10e61d78d2888472efc57940578d361bcc36a80c50d361bcc02b86d4883f0624635850a874f0e9c008440986e62a32153c2a7017d0fae162815b07c32bf41eec00119550f4e57e829d18a608aa1d2c08707490f3613582710ec50f2e0628056878f110428343c3877e331c0c083a9860a35621d3cacf0ce90e960468bfc87470aa421e4105821e041206cc08701b10e46233826b0cc10a66022817a848b0a6465c8ace822711cc16f817f02fa044c6344195832a09121c7c19519410e061df845d17810dfe0088c8f0af20d82082c10500210d961d786f086bf32dc1af4361802201d45ef435f81b6284c5ed80870022043c339435d8b3e1b9a172c2e50da908460a78d17042213d4620858d172a342c56a421182a6053c0118c8283cb14440f241bf855a0f8206cc08d002103561e180d4819b09e45b9407b855e0844603401985be06fc16280d9003207b46348b4700f605fa00cc103019a00621adc5a317a10d5e15981668687009c0aa420d83da10c4066820c81b30b1406c432988c22a045348a63011203345a381ec8607112423f8a83157906860d0849d092a156c66442a78376339a0ebc1d503ae0a9a17cc06d119d013e027866a85ef0d9c26f8b3a854b0bc41e9400f97d60b0c10382791792045c0078c7718d22b9a151c2cb0f51091e1018246853f09ac628429b8b3e) (ReplayFast.packedGroup 6 0x1d3a054c4690315005636584490de202a40b1804f002a1ab40b486ba82c7062402786c481c313fc5f140a98d3605942ce804f06ca005423481630d5a0b4c05486df158203e42ed838b082e038466786f281c3013c36282d302b233fc36a40a984fa15b416a804f02c61ab405480e103b62462070c2d308d205641c5847b0d8a03dc32181bd0572325c12d40a984fa15b402783bf17fe117c07081db0b1a0bac03685330151058e0b182590f3608e2180c3af1aad0bfe20b83fc85d72d945d183e285cf0ecc360416582ca1bc20edc56d04fa1e220b2c3af02c905a615f82d908e6076c2f68cdb15b219540be8adf02d1059602781650d890b8655e86c4854f2af439a42998dfa106c3a142598d5a0204362424b88ce062a097c12f0f3908fe2cf87ae847b112c3ec4225844a0f7211ac40b0ecd08a602786f4808b0114313419b85b6066a10fc2bb0c9d086615d852684230b243d941d588ae0e320e1c04f0d85049e2248126802b0d9400a4167875e1de200ac35d02ce070c00a87030e6e1124234847f0c9216e413a8be4802b070c0b38ac90eba0c0c00a874a838711240e18167065a1d1400f80150e69070e0e184470ef1070e0e1816715921ef423f41c382ce1d0200fc2cb003d062627f82b9180202042e985e717c5059e0c4859f0312059c38a8467089211fc0e0c6490b7209620b3c189002a059c23383030e99007e27f801e82cf0b2c22384670cbe19242dc869b0f2a069c3a7807702cd069e1658cd883131de400a846706ba0c0c35f418788361dda0c0c6290bd62f8a0b3c6ff14a61d420b2c4670605058615d816682bf15e42034127855e198208ec6cb01461aea08cc41b0dd902f65ee80bc818f031c36540f19962101a076c7b7193103861ed8c99162e15b413e80530be9031e23686ba817b0b7466080bc817f109c57f40bd85ba326c0b540b1808e012c5dd40af813a1012054c97d015223d40d58a04815306d44734041933201040d88ca6808326040d4898e807f00fc02081b1036e27aa050c0bf054e23ec0d98a0a80830104501409d97061002048c127115622fc09e88c48117176c2f0807b8b9e19f432084d2809f07f400a40438a7a1662011c199023a2c6200ac35d002a1b9a00cc0a3181100560fc8023002a010c1428381009e00644e5899d0156250c03d856d0eb6022c62085450f5d022e364841504d21b7203dc0ab1286272c2c684f5048a1b2464c8415047e1b72032c55509de163a00cc019002a008c021804f050a284c04880ab05d6002c087837f0ce6054c12280bb00961d6c20385770a6a1eec0af86a6809f0e0414285430582042c5f98bf501160a5c1088569190e013a021c023002a0b0403280ab00f60efc22e8557164a028449d8cdf02ca035c009806d05d6010c04e8943119a1a3c02e86c88087081c2b68279023a08b42038043163102761df82e1193202742e38219015215dc65640a98a86015421b8aa909d627b204ec5570b06087a03dc065002a112405580d9127e1a3c04e82790ada34fc23e86430cfa02f403d409d8496354c35d407b8032112403280ab1a7e246423e893f0c861a3c2e786ad184e1bca032c015004601ec0768bfb0a8602a427a83b5023202c41b582ff0632013e24f85210a0d008e0118015050a013c4ce806509ea1f044e88c990362264a032c9cb050a11d42fe8c67015e26ac0328d0b13aa0eec62e4065850a11d43db8c99077608fc11e89c2809f005401182851426006402784f50f6e32643ad80c70ae2342c6408361038214d407880e100ca34f404e818081e332b423a846301e20d9c5c8899904d2115435140f182c20d6425f81810b260dd41fd40c78046005402787b7193213d414285431426323c2798aa9195a018c03a8311159e031c18c8bed0a3e1392063c505093e0dd404ec52109f5013e00a8023050a006423a85fd18ce0eec122809d0ae215dc6858c81165e32b45d3806902be025c02786e8813b005401182850eb6031a032c1890601008e2248015041e072c0328023103203c41e4855713b634fc0c3856d1a161d6c17089d5165e12a44c9809d065613d44e8858f09922cd413086530cb619a42a582af092214ec17385010c0a182c212862506f611fa04ec1870ada2cbc2ab881b00da069c0c081c30c2a1f1404e41a7831218520c3c5570b12161413c84f5193201b40ea40f1804603b606c89ca8047019400c8015058203c42b685710aee15e417080ed165e32b40368023012e0c6c023841f17760604213843703860f8452c40ed81e215e42bb856d002a00640c3831f0736008c6798005008e03b44ab869a81e3019400a81a7077e155c07884f5155209e41708c99043e008c18d8047080d087e2b9821f0f9610bc1f240f18aae0efc2a182c100da03c464c83db040e09e4200822d084e08a2078c23509de13ac2c18519093e171c0e18229085603c20d3c015030e13d40d382790532008c18d8047162d0a661cd83db1959069e00a818709ea0c7c203839b008e008a0c3c47512320eec69889ba80cb00541f6847317f6061c0d389cb01b2155c4ed8c9913260a6419584f513a2132459a8651158e2b344dc83ff063605ec0d98cdb00ca233214ccbfb1396036464c855700da02740eaca070c29069e0c38bfb002a15dc2bc8c99195a0466239802302320a620c3c015030e)) (q (ReplayFast.packedGroup 6 0x17840de82b90c8211ec1d886ed03b61b7c0f1894483a704dc02781d3077e117414185a30aae27e417741d38d96112406c82ea830f13ac28e85291702127a0c0c5090901006600c86f4811719ec34185fb0bce080463f81d280330064365807706ba0604045844705c6061a153c7850d89061e0278639054e181a0c0c35d0116062c3a0408b8ef2167c3bc8c710e8901ee0c0838680331b2c17680190f06167c638878280eb0aec045401986ba00641768c710d95006636582ed00ea00641c0877f045211a423687530e52176c2f082b900f500663878019042e061c17a401988920b4c00c877e80eb1b2c667844917d61184161877f0602284c14280db05d605c420a8089020a054403a87768603333c3bf84490e1e105c17542f588920baa176c0770d750b8e05184388033105c00c42d7857a0a1406d835b11e20a5c5cc41d7855e11242058aec82af299c21680db02b60a0415e82d5040e075c5ab40cb807a032c0ab42a588921e4a10fc3b108fe087c321407780ee1b52124cc5f19c508462788c6c80ef01dc32a86e682df0924014c46114c600a40b7420988ba02d410f877483e7026434d41cd8822102c38b41bf8822103c05a871281af106c23e40b78412035c05b8b2482f7106c093416d8556073207ac2ad089606fc38583831575021e2a282a480ef1b2c36a807701ea0a1404384490452119416582e306ba0abc35682d7055e0b0411484650596155c5db86df0422181c55c8abb066e103c1d586f1029702d4376408d850a155c3e18bb70b12163c1058cf8810f036c5ed8515011a021c2138b4702f633d40a540f58daa167c03b80f503e60b0c37a816d08920abc165846505af2ae40e0c40b0de503d6362801f0de20b2c2248cbb0a8a0abc174860b0c4a181c2e786ad0f76119c05d8abb01ea0ec4379864d0dd9030e2ab8cdc80ef1a6c16b80c30eb2167c224807703810b5e061859f089218e43058625063209ae5fd86f481871b7c36a869b0b3e1124529860b0c4a0c6437a860704d6026416482d70d5a030c379845d043d0b5e2cf844914a6182c31283190dea0b241358ccf01b2119c09342d1984a161a0f2c1e50a6d0ac615888dd140206cc4f441298012001409442b1856206b40dc88ee8563286c0d5892483630ac416881b1037623b2168ca19035e2482158ca1f11f206cc5044135929e252409a88aa853700c41864239923629240d98a14842b09fc12b420583222bc20dfc453037d074606780df0021073e2ec8c3e8007081400140c98a9203220ccc2bb07a106563cd8c00831b114c516418991fe136c3d041638dfe0e5437c40cb8166032a08ac267022a2ec204cc6f1032a167c04c411581821742070c203022902660ca832d01c2058c1ae81950b3a04dc15f8619176a1bd404c86d50d8a0bd43794099857e0b6422f8d5b18ae02640bc416381c20cb40ca813702c6063414d813d01f61044176844703120a6c09e82c317fe09e43bf83af01f610446a0844708f60e2c3208643058e0b4c318867d0ebe29cc5e7855d0a8a2dfc5538bc903322b920c4c76d05a206220c6c137032a0cb407081630f060bb409e876509fe03ec2088185039e04840c6897e839f25c42f7896282c704dc0ca86f5082235042ce81cf06aa0a0c0e886c5056234c435d86df02c613d418d80fb05a2176c379867d07f233445e741d186aa2ffc11c86bb0d8a1bcc0b186cb02b20ae427f83bd0bb606f422685e506fa07420e7c137032a1bd46a0859d039e1b141588d310d761b7c36a84f501f60b441338c3f0bb617742f985f904290ac62088447065611ea0e7c2bf0b3a09f416b86d50d961b140b182b1030a06f427f81cf0bb508e6208844708f619042f081638d76348436540e1865a065409b80e117f20c02070c195026e1bd4232841104b2058c070831f0d59058e12c827d02c603861aa80e104721ab2070c5d30bce1b1436582b901c1058e12c859d0d5a111c0b185cf0c8611ec69886c509ea13fc2eb85450b1d0c0622382ed0e520a6c600841106010cb60ca81fd06b90c7e20886df0daa03f418f432b8d7619042f08ac10dbd0c7e133879e8637155c2c7431988ca1e0212dc25b0d090936233824c822b0b3c08a43118b06235a0c5c4690f7a062a175c0a31a490a2e1e6828a852b0aac154874e832b065409b844703831bd42328411038211f2136c465082234e423e425b8c4a062a0cac1950dcd08b635f8c010d49089613c8294832b07f409b86f508221194223825b08f90456136819481c70b4c3c340cd8a8a1992011c56d05b6056c16182790336081c2a180cd00462c2424f81150f9a334c0718011045a07141124137802a1bc2097c2ad089611a4166813708fa198409788d8847b167c387401584920d7411e817705d608f4223801506320aac23383110e090c66027823d0dfd08ee11d85ae86230b2455d423d875e005402782eb055e08f200ac01505ff07ec37342eb97f60baa11ec467031608f432482c904d61832176c59f0ea50bae175835d049307ec00a42158562092410181850aba343410a42eb888e0bac17f87a305d90bfe175804f0c860a9e33e82a685d711a40c5804f04b7190c33e82e0847b0c0c3a8413d8b3e1d0209bc2ad027a08f460385cd026e113a09eca55055a08f409e8c0683130ebc1c5416988d20bfa0b1cbb11802) (ReplayFast.packedGroup 6 0x20c5d780950e32030c20783b50e250256010800f01062ebc224845d042e1bf437c871308d2087a041c0d90047083c0558355004208f401140378dfa1c5c38781d70e31008e010820f01560d5400786fd054a1c3a010c20f01560d541ae820f0156020c2088417006e00845d7809508d20b34157829f0dea008c3b84095882e003c3a34021806e020c20d84170822083c05582af012a11a409782cd053e008437a82170e590086395872500421cc204ac4170822003c3a38749042e0a6201bc083082e00dc04a8baf0efd025600780370106104420b841b012a083c05584490e5202dc053878303ea1dda05bc41b082e104407c846b0926176c1d582090dc9029e23a840d0e0e1dac010c4f504f2008459e40958e7a1cec10b873e8107020c2348095059a09d40934095806e1b9a041c00f0d75014e1648082808b026438a4037841e0d54055402f889211ea007c00f005b083c055835506b900860cd85550a9e1f344b085090a262e02007c20f015607e400781370dea119404c81770041003e007820f0156155c16f815d005a09e4053802f0c1e07bc0f487c5006d00be10780ab05be05e410780ab001e0b7c2ab802d04f2029c0228b5d189e02dc0928053005e2d9401b402f88ba0f9c0738094805b155c16f80b701a6081c0cd8117005a0044634817902fe07140748113017e0c140178531030e159c2c4402f8aae09442c78255005d044e295852905a103a629a85330a4631842c340d38aae02dc16f80a7008a31a416f817905be155c0538c4f01a62d9463580b70022014c0fb85211999034e62782df014e11745d78095812a05fc219839c814f117418380e914fe0fa43ee8cb2805b117418380e9005a0fa41e08508814333dc321404d91fe062426d84d1099501162ab82df02ba11cc10b80b7002631a409188bc805b0c1c0748aa519dd003e007809908ce083c055817703f2008604c86ff01320c0c38a400f841e02ac0fc802d001e09e4010806d09ea0ed402280d317d61bd43078b59009a07343318a4d035a285a022c06d076a07e416f811d08e6150c089817f004e01145f685088043008401680a108e604f437a40a1805a083c055800f05be05740bf81ef03d21f1430a4021801e00b410780ab09ea0082026c2df02ba1f145ec81ea80430b7c0ae88cd13a206cc0dc8993130e079c3e2400f805a083c05581f900420b0c65a820f015607e4016802117d605ac573800f01a60b0c16f815d0142004c0328191009a079c62a8d2d030e06745dc40a1841e02ac0fc802d00422fac0b58ae7001e034c16182df02ba13d41da80a70aaa153c28985370a1202843e981e7033a34b2053c2c30b0e3124071819118ca31ac1058513198a15ba010c99d014e01b401084f5076a17fc4e881b7130d029e4ce88cd014e1bd40be813d827a272a0bec4f503762742053c8cd133a0b7c239817f03de06bc4c9402d841e02ac0fc802d0586034c37a85350a6214ac0df81cd196a083c055800f17d6034c16f81d3002607940be80a5014e07a469741e586422a2424a819111ad05f610780ab15ce15e42bf80d30dea2fac16f817d16ca0c4411980530cf2078c0dc8a4b14760fd44b741e3923a22d41fa890a83a70db41b58b6515120c420dfc20f015600b41618cb5041e02ac0168beb03f214c400780d3037e162c0718204837f2fac2aa8204805b14c410780ab005a081c13c811703f20b7c29a852b19da32b457881ef16ca05f605f817e827b104409e402d8a62083c05581f9037e047416f85350a5600b40be8c4f012a0e645e38b6502fe07bc2b9417d82f205f45748bc6805b1f740be8bc7005a02fa08ec2df00da33cc0108ca3076a05f40f68427086604720dfc20f01560b7c0ae8473022605fc29a85310a5607bc0f48045195a1f142b94045808a33aa007c20705be0574161800f032b2c243e6416b858602940538c77049104f6205840f0e21048e1b9816a823b009c1cb40d385be034c5f58c6915ce05aa055c0ab0d35038e24c84950add030e38a81bf0df102ae06182bd01c616745da80770d96006435d80fb07da048c055824e81c70064365804f01860af45ea80c300ee1b2c00c8283057a0fb409185a303fa038c08e873908920c643128643059e03f439a871b0ffa06f415c85d504020a3208ec5570b460a0c62380e715ba08c41058b6318b212542b7858681c70fb4091873908920c6432086310c86119416780fd0e8e1cd453987fd12d606f415c823a81871a6c00c86cb00ee030c2cf80e3023a104416980fb013211242328557027a2c2c05d864d03a61dda09ecbaf0e510476071841105a603ec224838b0efe307c2ee85b50bb603ec0ac8465077a0fdc1d0844c81c704f4061c449063219242dc86390e82013e22480e280331bd400ac019018601dc365804f002a1b1435d81950d59022e55e82b909fe022a00ac04f06f20b5c00a40c381860bb400c86cb00ee0b8c37882810b3a0e7c02783810d5a11241698469023a05d42ed85cf0cfa0aec65f86c50de6078c20a83cf0dda166c27a83b509fa0792171c0c30d960bb403b86f1009e31cc1cf82d30d5a11a408e817500ea1bca061c0c305d9074e234846d0762195a061c0190d9601dc0e9859d026e013c17182830aae030c0328c6305dd0b8e224828301b2078e055804f08d2056408e80c70d8a))) (q (q (ReplayFast.packedGroup 6 0xb9423f40378d8a00dc010808b057e0a1c00186d30b462ed468f825d0db900de01b802100060a1c3c48d4f0b4613d402184bb008a0afc0fd827b01c603b401f4045806e008400184450572353c2a285970d0a16dc36a8cfd0d5900de0108003050e00dc2058045057e1bd41ad85a303f60b544ce8d1f1932261c0d48992808b00dc20a8003086900de01085a3139500b623480a108f900860168753049a00b40108778805b01e401082a70de1008637386c5006e1bd401080030daa112401686f301ba2a2c57982450a8a098c36f402d80061b5401682cd0a9208fa01bc02d0042000c166846905561b54224800d0de601c403386ec805b008400f800308ce1ac422480370d7201c423b847f005a192201bcbcb0d0e00b62dc826e80430124016816708ce1a94225847f0c86173c010402d803e0124016803708d2019402280510d850116234804480cb000c35e86d1075e020a01bc46708961abc3d18036805b1c6c34f86a9049619242dc802c80931b9c36286ad00f2000c045812b009211a4225839108fe0eac1d8814a80930f2423482ad0896012423f8a8500c9022e001835e80f3007c35d40518722092a01bc47f0c86173c60087448047112416980a30762014200fc023003e1b1437a80790d5a00dc1b28467011500de00f80230dea042c0ae845d077e11cc1f5850306e20a82011c0950046007c58a807d0d8a1bc4170868309fe180401b4095803e02e4011c09500460d9204ac0950d89022e225808a812b1194356844b0046022e23f86430b9e3004378408388961b44366808117de063203fc2f70f11008e00180230daa0b6414385a303f6330c365829104ae1b7c0cf838e8047007c001802280930eac05a81108047112422e84650d5a1b54011803d88fe18ec1d5814a8047190c01181990dbe10c452e402b84b21bc2011c6490b720e8c373401f8de600ac00f8c2f0dcd007e00f80230de900de5e686f08057000c14a802b0dea2fcc28782c700ee0ba42d886068057007c011c40b08ca0d940158022803f007c01b8c2f0a1e07fa01bc037007a1bd42058077077a118425a80bb14c61b9a01ec3290dcd00de37a840b08ce29a4222803d006e1b2c1658003052a2ae201ec445007a18dc36f403d80060a545a68762806f2974084820c803f1bcc35680370006007c2e78643046a34243b28c2f0ed100de3568003003e008c2e7860704dd008e00186d4803f33f436a400d8b6608d2001c20f001a0bb4007800308861b1400f820f001e000c00680190d96029c207840b038206f406d82c305a6056414285571926311c0c1807d012a022c01b401f801e0b5c001c4490046083c00686cb05a60064007812b010600f411b8003081e102c02482b90e5215ac00f870b19760eac399872d02661cba024c20f001a0064205840f0d960b4c232800f02560aec1ca804914c21514054800f006f1dfc3bc8c5b0eed000e232847d0c9216e40d3872908ca11f4321867d0b9e190416988d901fe302404f81bd0576058401b807f14c2151c00140a9834e29dc0324083841e003400c803d0106102c15e800f040e1f0c3794083857a083c00c846508fa190c11286ac807b083c0068019001e00f42058c730de500f6107800d0d960b4c00c88d902021b7a011c20f001a003c00c83ed004631cc01e40238106008c00686cb02721d4a011c207041e003c006801907da0af43e180a9007a008a054c2bd0c8608943904083841e003436582d300320fb40078c730105029e00682eb0d9500de15d8036812b069c304816c809319ec34285e10b6e0122032c449059a11a46888037089d01260b980378bc2032c0ba400d801e31cc00680370d7501163788365060500de01b80450092003c06d87bf0c0a178424180f70ce5012601b800f05ae1b9a022c037001e012437a804500ca0b3422480838ea2040401e88d880cb00dc00782d70d7d01260078037008a1d44007803701b6284c14282d70d7e150c161808317d611846718171052e0a7404480e5020a34ac0a8804903ee148403285128107020c05481c2810719241348c0c808b036c161815b040e0b6c0ca822e807b1d542058756806f1b1401b800d0d75000e234847d0c82056446c8c090bf600f400140378d5a1bcc234821906aa1efc373402d8f7e1a92011cc21046a1c7a006c00f001a081c0848277021a2fdc05281d1029d00360078023006e0b7c5f98285005a15540068a5b133a261c0db81a913a20c5c4c94037819e037c022400d801e0b7c5f986f518e6008c14285550afa296c01b800d019e01160a281ec801b003c16f8bf30dea0a140118c730afa155452d80370ae200342a78513029e08ac0818c690a6a07dc3318a89008a0fbc4d881b7132901164cb81b7138900de0318037132e27140db897e806f103c0224023801e0b7c5f98285010605540a980cf01be041c63480110046071401b899d119a06d44c34083801e0b7c142815d02aa054c06780df044e086c0838c69002205fc0e28ad6808b102c37540378a4214c405681f6805b08c4012802383222db4071858a804308b4371400f801e083c0fc80aa801f00b401180210132003c5ff81630e29003e0108099001e00dc37e80450dfe1c140e78abc806f04dc38c40238042026409b800f041e02ac1aa80368043083c055802106aa08f4011802106f2) (ReplayFast.packedGroup 6 0xa609f829300623542011cb37091100860108a0d035627ca010c1b90366278200fc3ef07e225d200ec28f03bd006609a8019025a04ec4ad4019918a04c445740178aae354200ac363004e0c3a008c9c507e226c2007c3931725003623880038dee004400680190005003636a800f002e07cc00a800d00220d7c34d841108361bd40fa86ec802b0034356400f8046003c00b8015003e1b9a00ac00d056a1be4394827108920052007c023001e005c008869b0dce0074386826a801f003415a87290892005c37c800f17f600fc37a401f8896004434d80850dbd0076008869b025e1aea00ac00d0022014c393400f80222bb438d400d803a003400786d4801b003400e801f005a00f4010802902b60044224803f0dea0efc239802f002613e445e803706e2181c1e1867d00aa005464a403f889209c4008826c805b00b435d4021803a0044010403d814a2b9a01bc00f00220a2a016c011003a007c014802d04e20b34234802f02f61bb2016c0290022007423482710552301c30586250aa21bca014c2ff0019008e0fd800c803b005c34d401983f2003200bc00d0022010a006c00d0d9500562a28016801b006403b800d0046005400e8449003e004423386ad0e1a1dcc37a85cf03ea190c06b86ec803b004400c80770256083c077801d00e10056011801900ee00540064023803201dc15a8449001a007c00880230052024c37a86c5063206f432081dd0b461b7c40c8bac8047003400c80770046007c00886e708ce014420d802f0dd9008e008801900ee0034010c3cb0de5007606280c10e65005622480110d5a0a8c373400d8d36004400e81fd002a006403b800d0dce0b2c008801d04521194224820f06be1ab401f803c802b006403b800d00221a6c00a86e705961bc402286ac801b0034010869a801b006403b80110046019438b800d17961c6434380370b721c3c0d380930dfd008e00c80770022016437a800d0de5006600c86ba8043004403340198d9601d401180190892008400881f30d361ab402786d5056a030437a802d03ea0462011c6cb00ea006400886ad00f21bc4024802280f3004400e82d30d5a11a40fe80f50dcd01d6365801900ea1bd402c802f0047004401186ec80eb01d4008801d009f0044027869a80eb024c008818b0de101c62d18952803301c4234801106be1bcc35680030582006403a8235187e190c11286de80e301c400886f300ca008434d83cb0da901c602c86f5089200440f986f30d960074006823508160b4c16286d50c86236406d867d02021b7c0ab822f019a1b9a033ca91003901960088093003901660088164802b00440fe801c80230d7402c835500320af400880150b3a008404686f3077a102c224846500ee031c2ed85e10c56190423d83ab00f207c427a8d4f010e0bda02cc6d500230d740fd8010805f13d41da80eb05fa03541b3804b01ca2b0c2048d0080231b2c1ae859d002200bc34d801f00b20194014846103ba034437a8a630dbe098405d80fd01c217240a04065802200bc34d805906ba0b6423386ad0892197403c80650dea11cc0ed86df193a0452032c46700b2197403c83ab003e0d741f680670dbe09f403880650de501c627a82fd00fd016600f841701161174379402f86ba0b64365859d050e330c1488215033e31f436f40118d961aec06385dd0bc2172c320807101061a6c00f82d306ba1184045802f075601e400886f503b61b7c13380f902d2050c379805901d5004627a846101160d7415f846707da03ec04a80bb018a05c4379808f0112035417e801116760c746a4409584e60f52017c467005d022e20d841708221bb437986f5076a337c17e8bed0a9a060466340838d960d74107859d17a20a1c61882d50dbe068463e4071818e176c2e7835d0d5a11241ab807103fa00aa038c0c70bb6173c35687730d3633f4379844906ae01f465e80bb0bc21904233808b08f601c4041822881170eac680807987621bb2038c0c70bb6173c35687730d3611241ab807d197a02ec15985e10c8217742fc86cb0d760b4c0ac846708f61b2c1ae859d050e020c37a87b70dbe01e42c4854500e21b1203cc6df0d96157403c408386ba0a1c107859d07da103c37684f51a9e0ed4041853d1a02156a041c495076a084203cc265048d01c610181bd030a09942f8406788961044033406588160192033c0fd022901961de80c880a309c41658126808b00fc125404383f2007201fc2b30c8634143244037857e05ba00ac3ed002900a615f8028801f04ac0074021841e02aa00cc20f0031007e0958098803b0074010801f00ce1abc234803f006e096c3018a60806f00fc00e8021003e00dc61880450d5e11a4028806508fe190c33e8a610d821514143804280cf007402286c280cb0b9c36140518896111c38e4045808a00fc01b801d0d8201261da80b4808b00dc01f844b08ba011437a8467043d01160108287007e112c31d86430cfa0aec2cb85450087168c0d1401d806e007403c8469004230c401f844b1a9e15146a386850b6e18946a2847f075602d4015403f804200dc61886ac803b1bb4010803f089600dc14380030b46068c2a28d470d0a189431d86f5003a091436a825d0dbd00fe01f8021006e000c2d18c310e460074689403f889201e42348021006e30c414385a3034615146a386850c4a)) (q (ReplayFast.packedGroup 6 0x29400c80910242047c12985350192036c01180c3085a001a00fc0c7014a000c2978ab100aa29e4067804a802b000c052806c8023001c045400b8f1a1e3c06380a5000e2a7c45288a9011a229a001c09f015a14cc00a80bf0022000c2c6858f1766010401e40038022005437a80bf050a09fc001803d064e0c8c5d98321174200142c2849d092a064c2ad80d300161b7c08086ba8017235c005805d015d000e13f8011002a02b437a80bf018e063c00f802100060c2a010c5851546001458680430042009200fc18f154615d425c821d061a034c094801f0cf2009c041807903c5009e00f80270372242a013c06300ba0fcc4594011802202fc05680c70b1e00a40138bbe8053005433b8066802b032405f80cd017e00d404f8245002a10ec5588aa3043a0c2c18489e5000a125400081a5007616541584015802a02fc04f80d1005e00a40a9402f8066005401e80bf013e043c01b40158066027c0178014806f0c94593849d092a00dc14283a4806702fc29980c4805f0c4c0334029850a032406c80cd012a02640a68569017100963dc88d4801722d4458808d116d00060058025000201dc03f8a4480030094000800b146e021c05a40258002002c487891500ea02d2005c001001614cc4d980831399002e000890f00ca02ac48d800b0b0215ec49589d3004a14e426683ef171e1dec46d8031095e22b41e782130a96199c337855e804b274c06b83ef0de9002e00080650156031c02a80448003000417880710002002c012891501262912005c52f00150096178808900a5002e6a680c9018a030c060806a800300040268a950052002c50c803900b6017c0d88b8f0066097c6b280d512aa24dc1908ba10bee2c3c5d984c112e6251c01289d3048602cc03980e0801700a4005800100a2203c6a68a9d000a1dec03e8389019500a60058001146600d46a6400b8002014440789a7000f063c064800b005e001c002832500de125418483d700510146444885b0962177a026c0011206248425884d5009a2994186404d89621e9c4078d4d153a0014187807d07120142000c0591206246c02689150f4e203c00089d3038e01a426f8bb300160c94002802e80d303041c480a88003246c026891509ce203c54a80690192000402f40698dea2e841f988b880b301644d3400b801616b202cc05d09ce0164193823880b3017402c8a45101e032400081b913f5018e031891100f2249a031c07f00ba290a024c09d0092023c02e89a280c3028c05b8a4d011e28c2024c0490139012e09080188093271404989a4808f029c02e8083135d01061ef8154804b28644a381e114a1005600a80250159005600a80c9008e012c03080dd0852030c06f8066804b00440248063048a00940348a8913ea0102034c5330022018c0404049814a01a200ac0c9002a032c0588b66802b009c00a84bd05e6012200ac24112f6005412080111329005600a8241036e26c2070c5ab0bc6065a06fc577080d02b605f80c4800702b40014095812a000a04cc099000503762b1800280fb01f40014017802e000a01ac0350005036e2d480028047008c001402f805e000a014c02900050126024800281b3116c00140d7887e000a06acd510005034e598800281a32eac00140cf97a6000a066cba90005032e57b8002819311bc00140c7876e000a062c48b0005030e2448002818311640014051800611bc242857700a100f61b4803c817f168400140bb8f2e1e643d240b981e60c9205bc05d012628d2051c0a3123d02b60568d5481530fec5d9400b85360f6424a80a900160c92035c9c711920174049807f139a269c03589b2816b246c03b8a3c815f259445b81ab12d102ae05580af00f2020c48d40af921e017451e40ad8b0a0754071829a81572484524807f148101c6038891b12060234490407180e228bc02e8a3280e3023c0498a4880cb01c4487891b00ca240a038c071145e01fc5134071812601c451e40898112021c51740a9892e0c141bb40a7918a01e4461409d918e02744624037884e10a401b40a58772000a051c929011a2422050c905011a248a04ec08d1181022e48f892900f2244a040c06700620d0a03ec46f117901ee0fd86cb013e07f4362807b0de20724001407b837a0ae4001845101160dbc27f80810d5a19c403e807a810313fc228809d0bd2020204fcaeb0005014e029891a813b0adc3404081810213fc1c340118006051c0a487df15d6004204cc4411755019e03389b1138a01944d240118b42026433b86f50f5615d42bd81d5002210ec033c06700f202344cf4067935e019c4d14099975610a42208ba70ac50256237840302be10a4244401180222572049c3490dd9023e1a586ec811b0d1c376405b80b61bb2045c3ad0dd902261a286ec810f0d3c376408588261bb2041c33f0dd901fe19e86ec80f30cec376407786721bb203ac3350dd901c619986ec80cf0cc43764065865e1bb202ec3530dd901661a886ec809b0d34376401f803e013200ac4b100290156258829a80a70d04376405195f20efc04e404f88321bb200fc01f12de0fd4525404d92da28ec1f98a42804711bc0114049891a121a022c15501221a6a00cc14d003100060008aa3171e0e2445e4043862a1bb201fc05d0dd900f602686ec806f02bc2c6401980321a6a017c30d12ee0c2a016c1cb0055) (q (ReplayFast.packedGroup 3 0x348c06b84b916aa0ac2004c09b00560022003c0a5018e00140ae85330a6a004429680010b2a01ec001869b118a021437a804f0a462a5400380a1002a002404b809b03b207e43f282dd0016021437a804f04ea0be4158801305120234111801711d607843b0401580f6000c34d802b005a07e413a80130956006c1c282fb1625004e48088e3120e23cc0d688d304422acc02b8288800f2a5405d80068023004c00880608013228c450878b00f2023444f8007113900160028015014a14cc02440058006029406380150d36007c002830b001214d406740098dea063c04280471389001600a8031000a002400180c70d36) (ReplayFast.packedGroup 2 0x5f80c5014a0004001803f0d350006000800d00090006052800300da000403d86e680030294063800502ba14cc29a80110a5a00042ca80030d36231404286f5000e00f4551800903f2002c00e800f017a0b7408d80f0801f02940638533007a2a8c2b9400b814a031c5518097001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18182 : (runProg 6 (evenMask 217) (s18182,get4 s18182 0) p18182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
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
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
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
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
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
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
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
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h39 h62 h63 h72 h80 h84 h88 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R (R (R Z4045 u8 8) u63 63) u72 72) u127 127)
  have u81 := (R (R (R (R Z4046 u8 8) u63 63) u72 72) u127 127)
  have u33 := (R (R (R (R Z4047 u8 8) u63 63) u72 72) u127 127)
  have u97 := (R (R (R (R Z4048 u8 8) u63 63) u72 72) u127 127)
  have u20 := (R (R (R (R (R Z4798 u8 8) u63 63) u72 72) u84 84) u127 127)
  have good : Claims4 f s18182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6300 u16 16) u80 80),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1254,Z7554,Z1254,Z1254⟩,(R Z2236 u108 108),Z3595⟩,⟨⟨Z267,(R Z6632 u108 108),Z267,Z267⟩,Z1451,(R Z2460 u16 16),Z3876⟩,⟨⟨Z531,Z6842,Z531,Z531⟩,Z1752,(R Z2757 u56 56),Z4973⟩,⟨⟨Z776,(R (R Z7405 u16 16) u80 80),Z776,Z776⟩,Z1937,(R u124 Z3093 124),Z5738⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6366,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1348,Z7722,Z1348,Z1348⟩,(R u45 Z2297 45),Z3647⟩,⟨⟨(R u39 Z315 39),(R Z6724 u108 108),(R u39 Z315 39),(R u39 Z315 39)⟩,(R u93 Z1496 93),(R u49 Z2523 49),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z560,Z6869,Z560,Z560⟩,(R (R Z1812 u97 97) u103 103),(R u120 (R u88 Z2875 88) 120),(R (R Z5101 u63 63) u127 127)⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z7445 u16 16) u80 80),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R u39 Z1978 39),(R u124 (R u120 Z3307 120) 124),Z6000⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6496,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1370,Z7782,Z1370,Z1370⟩,(R u109 Z2328 109),Z3758⟩,⟨⟨Z471,(R (R Z6783 u16 16) u80 80),Z471,Z471⟩,(R u93 Z1531 93),Z2575,(R (R Z4803 u8 8) u72 72)⟩,⟨⟨(R Z588 u16 16),(R (R Z7080 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1829,(R u113 Z2933 113),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7466 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2115 109),Z3372,Z6084⟩⟩,⟨⟨⟨Z176,Z6564,Z176,Z176⟩,Z1413,(R u109 Z2364 109),Z3816⟩,⟨⟨Z501,Z6807,Z501,Z501⟩,(R Z1604 u127 127),(R u113 Z2616 113),(R (R Z4849 u8 8) u72 72)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z7311,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1857,(R (R Z3021 u60 60) u63 63),(R (R Z5571 u63 63) u127 127)⟩,⟨⟨Z1167,Z7492,Z1167,Z1167⟩,(R Z2183 u108 108),Z3465,Z6196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6320 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1286 93),Z7583,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2240 u108 108),Z3617⟩,⟨⟨Z282,Z6656,Z282,Z282⟩,(R Z1460 u84 84),(R (R Z2484 u80 80) u108 108),Z3881⟩,⟨⟨Z544,Z6847,Z544,Z544⟩,(R Z1759 u97 97),(R u120 Z2772 120),Z5005⟩,⟨⟨Z927,(R (R Z7412 u16 16) u80 80),Z927,Z927⟩,Z1951,(R u124 (R Z3101 u108 108) 124),(R (R Z5801 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6400,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1353,Z7740,Z1353,Z1353⟩,(R u109 Z2314 109),Z3679⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6742,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u29 Z1501 29),(R u49 Z2527 49),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z564,Z6873,Z564,Z564⟩,(R (R Z1817 u97 97) u103 103),(R u120 (R u88 Z2879 88) 120),(R (R Z5147 u63 63) u127 127)⟩,⟨⟨(R u20 Z991 20),(R (R Z7451 u16 16) u80 80),(R u20 Z991 20),(R u20 Z991 20)⟩,(R u39 Z1996 39),Z3318,Z6016⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6512,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1383,(R Z7818 u108 108),Z1383,Z1383⟩,(R u62 (R u45 Z2332 45) 62),Z3764⟩,⟨⟨Z478,(R (R Z6788 u16 16) u80 80),Z478,Z478⟩,(R u29 Z1554 29),(R u49 Z2579 49),(R (R Z4816 u8 8) u72 72)⟩,⟨⟨Z605,(R (R Z7173 u16 16) u80 80),Z605,Z605⟩,Z1833,(R u62 Z2965 62),(R (R Z5302 u63 63) u127 127)⟩,⟨⟨(R Z1091 u81 81),(R (R (R Z7472 u16 16) u80 80) u108 108),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2136,Z3432,Z6120⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z6580,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,(R u20 Z1418 20),(R u45 Z2386 45),Z3843⟩,⟨⟨Z505,(R Z6811 u108 108),Z505,Z505⟩,(R (R Z1630 u16 16) u24 24),(R (R Z2649 u56 56) u60 60),(R (R Z4859 u8 8) u72 72)⟩,⟨⟨(R Z718 u80 80),Z7326,(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z1868 u108 108),(R u124 Z3033 124),(R (R Z5642 u63 63) u127 127)⟩,⟨⟨(R u88 Z1177 88),Z7498,(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2187,Z3533,Z6212⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z6332 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1323,Z7611,Z1323,Z1323⟩,Z2249,Z3632⟩,⟨⟨Z292,Z6672,Z292,Z292⟩,(R u93 Z1485 93),(R u49 Z2499 49),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z548,Z6854,Z548,Z548⟩,(R Z1763 u97 97),Z2787,Z5014⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z7421 u16 16) u80 80),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1962,(R u109 (R u93 Z3150 93) 109),Z5964⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6420,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1357,(R Z7753 u108 108),Z1357,Z1357⟩,(R u109 Z2318 109),Z3716⟩,⟨⟨Z406,Z6769,Z406,Z406⟩,(R u29 Z1505 29),(R u113 Z2551 113),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨Z569,(R (R Z6938 u16 16) u80 80),Z569,Z569⟩,Z1821,(R u120 (R u88 Z2884 88) 120),Z5172⟩,⟨⟨(R u20 Z998 20),(R (R Z7455 u16 16) u80 80),(R u20 Z998 20),(R u20 Z998 20)⟩,(R u39 Z2035 39),Z3324,Z6032⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6532,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1395,Z7833,Z1395,Z1395⟩,(R u62 (R u45 Z2337 45) 62),Z3793⟩,⟨⟨Z489,Z6795,Z489,Z489⟩,(R u29 Z1565 29),(R u113 Z2602 113),(R (R Z4829 u8 8) u72 72)⟩,⟨⟨(R Z615 u108 108),(R (R Z7200 u16 16) u80 80),(R Z615 u108 108),(R Z615 u108 108)⟩,Z1837,Z2982,(R (R Z5453 u63 63) u127 127)⟩,⟨⟨(R Z1119 u24 24),(R (R Z7478 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2156,Z3454,Z6140⟩⟩,⟨⟨⟨Z194,Z6600,Z194,Z194⟩,Z1425,(R u109 Z2412 109),Z3854⟩,⟨⟨Z509,Z6817,Z509,Z509⟩,Z1712,(R u120 Z2666 120),(R (R (R (R Z4875 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z722,(R Z7378 u108 108),Z722,Z722⟩,(R u109 Z1905 109),(R u124 Z3079 124),(R (R Z5692 u63 63) u127 127)⟩,⟨⟨(R u88 Z1181 88),(R Z7532 u108 108),(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2198,Z3559,Z6252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6345 u16 16) u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1341,Z7618,Z1341,Z1341⟩,Z2257,Z3639⟩,⟨⟨(R Z296 u72 72),Z6696,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u93 Z1490 93),(R u113 Z2508 113),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z556,(R Z6863 u108 108),Z556,Z556⟩,Z1799,(R u120 Z2871 120),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z979,(R (R Z7438 u16 16) u80 80),Z979,Z979⟩,Z1973,(R u62 (R Z3182 u61 61) 62),Z5980⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6436,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1362,Z7775,Z1362,Z1362⟩,(R u109 Z2322 109),Z3729⟩,⟨⟨Z455,Z6774,Z455,Z455⟩,(R u62 (R u29 Z1509 29) 62),(R u113 Z2556 113),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨Z579,(R (R Z7053 u16 16) u80 80),Z579,Z579⟩,Z1825,(R u49 Z2895 49),(R (R Z5257 u63 63) u127 127)⟩,⟨⟨(R u20 Z1005 20),(R (R Z7460 u16 16) u80 80),(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u120 Z2073 120),Z3339,Z6064⟩⟩,⟨⟨⟨Z141,Z6548,Z141,Z141⟩,Z1408,(R u109 Z2357 109),Z3799⟩,⟨⟨Z496,Z6800,Z496,Z496⟩,(R u93 Z1582 93),(R u113 Z2612 113),(R (R Z4839 u8 8) u72 72)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z7298 u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1848,Z2992,(R (R Z5520 u63 63) u127 127)⟩,⟨⟨(R u88 Z1133 88),(R (R Z7486 u16 16) u80 80),(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2171,Z3460,Z6160⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6616,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u124 Z1443 124),Z2456,Z3868⟩,⟨⟨Z518,Z6834,Z518,Z518⟩,(R Z1736 u33 33),(R u113 Z2719 113),(R (R Z4920 u63 63) u127 127)⟩,⟨⟨(R Z771 u80 80),(R (R Z7400 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,Z1924,(R u124 Z3085 124),(R (R Z5724 u63 63) u127 127)⟩,⟨⟨(R u120 (R u88 Z1231 88) 120),(R Z7546 u108 108),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,Z2212,Z3575,Z6284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z6308 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u29 Z1255 29),Z7556,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2237 u108 108),Z3613⟩,⟨⟨(R Z269 u8 8),(R Z6640 u108 108),(R Z269 u8 8),(R Z269 u8 8)⟩,(R u124 Z1452 124),(R Z2461 u16 16),Z3877⟩,⟨⟨Z539,Z6843,Z539,Z539⟩,Z1753,(R u120 Z2763 120),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z883,(R (R Z7407 u16 16) u80 80),Z883,Z883⟩,Z1940,(R u124 Z3096 124),(R (R Z5742 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6368,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1349,(R Z7734 u108 108),Z1349,Z1349⟩,(R u45 Z2302 45),Z3649⟩,⟨⟨(R u39 Z320 39),Z6725,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u93 Z1497 93),(R u49 Z2524 49),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z561,Z6870,Z561,Z561⟩,(R (R Z1813 u97 97) u103 103),(R u120 (R u88 Z2876 88) 120),Z5117⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R (R Z7446 u16 16) u80 80) u108 108),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R u39 Z1983 39),(R u124 (R u120 Z3308 120) 124),(R Z6004 u108 108)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6500,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1380,Z7785,Z1380,Z1380⟩,Z2329,Z3759⟩,⟨⟨Z472,(R (R Z6784 u16 16) u80 80),Z472,Z472⟩,(R u93 Z1532 93),(R u49 Z2576 49),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R Z590 u16 16),(R (R Z7081 u16 16) u80 80),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1830,Z2942,(R (R Z5276 u63 63) u127 127)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7467 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2116 109),Z3373,Z6092⟩⟩,⟨⟨⟨Z182,Z6568,Z182,Z182⟩,Z1414,(R Z2381 u126 126),Z3823⟩,⟨⟨Z502,Z6808,Z502,Z502⟩,Z1606,(R u113 Z2617 113),(R (R Z4850 u8 8) u72 72)⟩,⟨⟨Z671,(R Z7313 u108 108),Z671,Z671⟩,Z1860,(R Z3023 u60 60),(R (R Z5597 u63 63) u127 127)⟩,⟨⟨(R Z1169 u24 24),(R Z7494 u108 108),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z2184 u108 108),Z3500,Z6200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1287 93),Z7587,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2243,Z3618⟩,⟨⟨Z283,Z6660,Z283,Z283⟩,(R u29 Z1468 29),(R (R Z2486 u80 80) u108 108),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z545,(R Z6849 u108 108),Z545,Z545⟩,(R Z1760 u97 97),(R u120 Z2773 120),Z5006⟩,⟨⟨Z929,(R (R Z7414 u16 16) u80 80),Z929,Z929⟩,Z1956,(R u124 (R Z3102 u108 108) 124),Z5956⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6408,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1354,Z7747,Z1354,Z1354⟩,(R u109 Z2315 109),Z3708⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z6749 u16 16) u80 80),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,(R u29 Z1502 29),(R u49 Z2528 49),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z565,Z6875,Z565,Z565⟩,Z1818,(R u120 (R u88 Z2881 88) 120),Z5150⟩,⟨⟨(R u20 Z992 20),(R (R Z7452 u16 16) u80 80),(R u20 Z992 20),(R u20 Z992 20)⟩,Z2030,Z3319,Z6020⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6516,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1388,(R Z7821 u108 108),Z1388,Z1388⟩,(R u45 Z2333 45),Z3765⟩,⟨⟨Z483,(R (R Z6791 u16 16) u80 80),Z483,Z483⟩,(R u29 Z1555 29),(R u49 Z2588 49),(R (R (R (R Z4825 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R Z612 u80 80),(R (R Z7191 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1834,(R Z2970 u60 60),Z5420⟩,⟨⟨Z1095,(R (R (R Z7473 u16 16) u80 80) u108 108),Z1095,Z1095⟩,Z2150,Z3434,Z6128⟩⟩,⟨⟨⟨(R Z191 u84 84),Z6584,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1419,(R u45 Z2395 45),Z3847⟩,⟨⟨Z506,Z6812,Z506,Z506⟩,(R (R Z1631 u16 16) u24 24),(R u124 (R u120 Z2659 120) 124),(R (R Z4861 u8 8) u72 72)⟩,⟨⟨(R Z719 u80 80),Z7352,(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1869 u108 108),(R u124 Z3034 124),Z5656⟩,⟨⟨(R u88 Z1178 88),Z7500,(R u88 Z1178 88),(R u88 Z1178 88)⟩,(R Z2188 u108 108),Z3534,Z6216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6336 u16 16) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1327,(R Z7612 u108 108),Z1327,Z1327⟩,Z2251,Z3633⟩,⟨⟨Z293,Z6676,Z293,Z293⟩,(R u93 Z1486 93),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4741 u8 8) u72 72)⟩,⟨⟨Z551,Z6855,Z551,Z551⟩,Z1765,(R u120 Z2817 120),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z7422 u16 16) u80 80),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,Z1963,(R u109 (R u93 Z3151 93) 109),Z5968⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6424 u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1358,Z7754,Z1358,Z1358⟩,(R u109 Z2319 109),Z3719⟩,⟨⟨(R u1 Z408 1),Z6770,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u29 Z1506 29),(R u113 Z2552 113),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨Z573,(R (R Z6941 u16 16) u80 80),Z573,Z573⟩,Z1822,(R u120 (R u88 Z2885 88) 120),(R (R Z5177 u63 63) u127 127)⟩,⟨⟨(R u20 Z999 20),(R (R Z7456 u16 16) u80 80),(R u20 Z999 20),(R u20 Z999 20)⟩,Z2041,Z3326,Z6036⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6536,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1396,(R u45 Z2338 45),Z3794⟩,⟨⟨Z491,Z6796,Z491,Z491⟩,(R u29 Z1567 29),(R u113 Z2603 113),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z7201 u16 16) u80 80),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1838,(R u124 Z2986 124),(R (R Z5463 u63 63) u127 127)⟩,⟨⟨Z1120,(R (R Z7481 u16 16) u80 80),Z1120,Z1120⟩,Z2157,Z3455,Z6148⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6604 u108 108),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u20 Z1427 20),(R u109 Z2421 109),Z3855⟩,⟨⟨Z510,Z6829,Z510,Z510⟩,(R Z1733 u33 33),(R u124 Z2668 124),(R (R (R (R Z4888 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R Z747 u16 16),Z7383,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u109 Z1906 109),(R u124 Z3080 124),Z5710⟩,⟨⟨(R u88 Z1184 88),Z7533,(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z2199,Z3564,Z6256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6346 u16 16) u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1343,Z7620,Z1343,Z1343⟩,Z2260,Z3641⟩,⟨⟨(R Z297 u72 72),Z6708,(R Z297 u72 72),(R Z297 u72 72)⟩,(R u93 Z1492 93),(R u113 Z2511 113),(R (R (R (R Z4750 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z557,(R Z6864 u108 108),Z557,Z557⟩,Z1800,(R u120 Z2872 120),(R (R Z5072 u63 63) u127 127)⟩,⟨⟨Z980,(R (R Z7442 u16 16) u80 80),Z980,Z980⟩,Z1974,(R u62 (R Z3183 u61 61) 62),Z5988⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6440,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1364,(R Z7776 u108 108),Z1364,Z1364⟩,(R u109 Z2323 109),Z3733⟩,⟨⟨Z459,(R (R Z6779 u16 16) u80 80),Z459,Z459⟩,(R u62 (R u29 Z1510 29) 62),(R u113 Z2557 113),(R (R (R (R Z4783 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z580,(R (R Z7068 u16 16) u80 80),Z580,Z580⟩,Z1826,(R u49 Z2901 49),Z5258⟩,⟨⟨(R u20 Z1009 20),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R (R Z2078 u72 72) u103 103),Z3351,Z6068⟩⟩,⟨⟨⟨(R u20 Z157 20),Z6552,(R u20 Z157 20),(R u20 Z157 20)⟩,Z1409,(R u109 Z2359 109),Z3811⟩,⟨⟨Z497,Z6801,Z497,Z497⟩,(R u93 Z1590 93),(R u113 Z2613 113),(R (R Z4840 u8 8) u72 72)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1850,(R Z2997 u126 126),(R (R Z5531 u63 63) u127 127)⟩,⟨⟨(R u88 Z1134 88),(R (R Z7487 u16 16) u80 80),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2179,Z3462,Z6172⟩⟩,⟨⟨⟨Z244,Z6620,Z244,Z244⟩,Z1445,(R Z2457 u16 16),Z3873⟩,⟨⟨Z519,Z6838,Z519,Z519⟩,(R Z1737 u33 33),Z2731,Z4931⟩,⟨⟨(R Z772 u80 80),(R (R Z7402 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1927,(R u124 Z3087 124),Z5732⟩,⟨⟨(R u120 (R u88 Z1236 88) 120),(R Z7547 u108 108),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,Z2229,Z3589,Z6288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6312 u16 16) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1278 u17 17),Z7580,(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R Z2238 u108 108),Z3614⟩,⟨⟨(R Z270 u8 8),(R Z6644 u108 108),(R Z270 u8 8),(R Z270 u8 8)⟩,(R u124 Z1455 124),(R Z2482 u108 108),Z3878⟩,⟨⟨Z542,Z6844,Z542,Z542⟩,Z1755,(R u120 Z2764 120),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R u20 Z894 20),(R (R Z7409 u16 16) u80 80),(R u20 Z894 20),(R u20 Z894 20)⟩,Z1943,(R u124 (R Z3099 u108 108) 124),Z5754⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6376 u108 108),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1350,Z7735,Z1350,Z1350⟩,(R (R u45 Z2312 45) u61 61),Z3675⟩,⟨⟨Z340,Z6738,Z340,Z340⟩,(R u93 Z1498 93),(R u49 Z2525 49),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z562,Z6871,Z562,Z562⟩,(R (R Z1814 u97 97) u103 103),(R u120 Z2877 120),Z5131⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z7447 u16 16) u80 80),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R u39 Z1984 39),(R u124 Z3309 124),Z6008⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6504,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1381,(R Z7798 u108 108),Z1381,Z1381⟩,(R u45 Z2330 45),Z3762⟩,⟨⟨Z475,(R (R (R Z6786 u16 16) u80 80) u108 108),Z475,Z475⟩,(R u93 Z1534 93),(R u49 Z2577 49),(R (R (R (R Z4812 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z593,(R Z7121 u108 108),Z593,Z593⟩,Z1831,Z2946,(R (R Z5284 u63 63) u127 127)⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2121 109),Z3413,Z6108⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z6572,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,(R u20 Z1415 20),(R u45 Z2383 45),Z3830⟩,⟨⟨Z503,Z6809,Z503,Z503⟩,(R Z1628 u24 24),Z2626,(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R Z694 u16 16),Z7314,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1863,(R u124 Z3028 124),(R (R Z5607 u63 63) u127 127)⟩,⟨⟨(R Z1172 u24 24),Z7495,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z2185 u108 108),Z3528,Z6204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6328 u16 16) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1292 93),Z7599,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2246,Z3619⟩,⟨⟨Z290,Z6664,Z290,Z290⟩,(R (R u29 Z1483 29) u61 61),(R (R Z2487 u80 80) u108 108),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z546,Z6850,Z546,Z546⟩,(R Z1761 u97 97),(R u120 Z2776 120),Z5007⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R (R Z7416 u16 16) u80 80) u108 108),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,Z1957,(R u124 (R Z3103 u108 108) 124),Z5958⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6412,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1355,(R Z7748 u108 108),Z1355,Z1355⟩,(R u109 Z2316 109),Z3710⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z6759,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,(R u29 Z1503 29),(R u49 Z2530 49),(R (R (R (R Z4767 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z567,(R (R Z6936 u16 16) u80 80),Z567,Z567⟩,Z1819,(R u120 (R u88 Z2882 88) 120),(R (R Z5156 u63 63) u127 127)⟩,⟨⟨(R u20 Z993 20),(R (R Z7453 u16 16) u80 80),(R u20 Z993 20),(R u20 Z993 20)⟩,(R u39 Z2031 39),Z3320,Z6024⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6520,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1391,(R Z7822 u108 108),Z1391,Z1391⟩,(R u62 (R u45 Z2335 45) 62),Z3767⟩,⟨⟨Z486,(R (R Z6792 u16 16) u80 80),Z486,Z486⟩,(R u29 Z1556 29),(R u49 Z2589 49),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z7193 u16 16) u80 80),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1835,(R u124 Z2975 124),(R (R Z5430 u63 63) u127 127)⟩,⟨⟨(R Z1116 u24 24),(R (R Z7474 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2151,Z3451,Z6132⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z6588,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,(R u20 Z1421 20),(R u45 (R u39 Z2397 39) 45),Z3848⟩,⟨⟨Z507,Z6813,Z507,Z507⟩,(R (R Z1632 u16 16) u24 24),(R u120 Z2660 120),(R (R (R (R Z4867 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R Z720 u80 80),Z7364,(R Z720 u80 80),(R Z720 u80 80)⟩,(R Z1870 u108 108),(R u124 Z3035 124),(R (R Z5662 u63 63) u127 127)⟩,⟨⟨(R u88 Z1179 88),Z7516,(R u88 Z1179 88),(R u88 Z1179 88)⟩,Z2189,Z3540,Z6220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6342 u16 16) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1329,(R Z7613 u108 108),Z1329,Z1329⟩,Z2253,Z3635⟩,⟨⟨(R Z294 u72 72),Z6680,(R Z294 u72 72),(R Z294 u72 72)⟩,(R u93 Z1488 93),(R u113 Z2506 113),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨Z554,Z6858,Z554,Z554⟩,(R u39 Z1770 39),(R u120 Z2820 120),(R (R Z5028 u63 63) u127 127)⟩,⟨⟨(R u20 Z941 20),(R (R Z7435 u16 16) u80 80),(R u20 Z941 20),(R u20 Z941 20)⟩,Z1971,(R u62 Z3169 62),(R (R Z5972 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6428,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1359,Z7758,Z1359,Z1359⟩,(R u109 Z2320 109),Z3725⟩,⟨⟨(R u65 Z434 65),(R Z6772 u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u62 (R u29 Z1507 29) 62),(R u113 Z2554 113),(R (R Z4774 u8 8) u72 72)⟩,⟨⟨Z574,(R (R Z6944 u16 16) u80 80),Z574,Z574⟩,Z1823,(R u120 (R u88 Z2886 88) 120),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R u20 Z1003 20),(R (R Z7457 u16 16) u80 80),(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u120 Z2068 120),Z3333,Z6052⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6540,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1406,(R u62 (R u45 Z2339 45) 62),Z3795⟩,⟨⟨Z492,Z6797,Z492,Z492⟩,(R u93 Z1580 93),(R u113 Z2604 113),(R (R (R (R Z4837 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z7278,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1845,(R u124 Z2987 124),(R (R Z5493 u63 63) u127 127)⟩,⟨⟨(R u88 Z1122 88),(R (R Z7482 u16 16) u80 80),(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z2159,Z3456,Z6152⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6608,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u20 Z1430 20),Z2435,Z3861⟩,⟨⟨Z511,Z6831,Z511,Z511⟩,(R Z1734 u33 33),(R u124 (R u120 Z2671 120) 124),(R (R (R (R Z4893 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R Z748 u16 16),Z7386,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u109 Z1917 109),(R u124 Z3082 124),Z5711⟩,⟨⟨Z1193,Z7537,Z1193,Z1193⟩,Z2209,Z3566,Z6272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z6348 u16 16) u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1344,Z7622,Z1344,Z1344⟩,(R Z2266 u60 60),Z3642⟩,⟨⟨(R Z299 u72 72),Z6721,(R Z299 u72 72),(R Z299 u72 72)⟩,(R u93 Z1493 93),(R u113 Z2512 113),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z558,(R Z6867 u108 108),Z558,Z558⟩,Z1801,(R u120 (R u88 Z2873 88) 120),Z5093⟩,⟨⟨Z981,(R (R Z7443 u16 16) u80 80),Z981,Z981⟩,Z1975,Z3264,Z5992⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6444,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1368,(R Z7777 u108 108),Z1368,Z1368⟩,(R u109 Z2325 109),Z3735⟩,⟨⟨Z465,(R (R Z6780 u16 16) u80 80),Z465,Z465⟩,(R u93 Z1527 93),(R u113 Z2558 113),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z581,(R (R Z7073 u16 16) u80 80),Z581,Z581⟩,Z1827,(R u113 Z2921 113),Z5261⟩,⟨⟨(R u29 Z1044 29),(R (R Z7462 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 Z2084 45),Z3352,Z6072⟩⟩,⟨⟨⟨(R u20 Z161 20),Z6556,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1410,(R u109 Z2360 109),Z3813⟩,⟨⟨Z498,Z6803,Z498,Z498⟩,(R u93 Z1591 93),(R u113 Z2614 113),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z7301 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1851,Z2999,Z5533⟩,⟨⟨Z1140,(R (R Z7488 u16 16) u80 80),Z1140,Z1140⟩,Z2180,Z3463,Z6184⟩⟩,⟨⟨⟨Z247,Z6624,Z247,Z247⟩,(R u124 Z1446 124),(R Z2458 u16 16),Z3874⟩,⟨⟨Z522,Z6839,Z522,Z522⟩,Z1749,Z2734,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R Z773 u80 80),(R (R Z7403 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1928,(R u124 Z3089 124),Z5733⟩,⟨⟨(R u120 (R u88 Z1242 88) 120),(R Z7550 u108 108),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,Z2232,Z3591,Z6289⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6316 u16 16) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1281 93),Z7582,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2239 u108 108),Z3615⟩,⟨⟨Z281,(R Z6652 u108 108),Z281,Z281⟩,(R u124 Z1458 124),(R (R Z2483 u80 80) u108 108),Z3879⟩,⟨⟨Z543,Z6845,Z543,Z543⟩,Z1756,Z2770,Z5002⟩,⟨⟨Z926,(R (R Z7410 u16 16) u80 80),Z926,Z926⟩,Z1948,(R u124 Z3100 124),(R (R Z5773 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6388,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1352,Z7736,Z1352,Z1352⟩,(R u109 Z2313 109),Z3677⟩,⟨⟨Z343,(R Z6741 u108 108),Z343,Z343⟩,(R u93 Z1499 93),(R u49 Z2526 49),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨Z563,Z6872,Z563,Z563⟩,(R Z1815 u97 97),(R u120 Z2878 120),(R (R Z5137 u63 63) u127 127)⟩,⟨⟨(R Z988 u81 81),(R (R Z7448 u16 16) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u39 Z1987 39),Z3317,Z6012⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6508 u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1382,(R Z7802 u108 108),Z1382,Z1382⟩,(R u45 Z2331 45),Z3763⟩,⟨⟨Z476,(R (R Z6787 u16 16) u80 80),Z476,Z476⟩,Z1553,(R u49 Z2578 49),(R (R Z4814 u8 8) u72 72)⟩,⟨⟨Z599,Z7158,Z599,Z599⟩,Z1832,(R u62 Z2952 62),(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2122 109),Z3417,Z6116⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z6576 u108 108),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1416,(R u45 (R u39 Z2384 39) 45),Z3842⟩,⟨⟨Z504,Z6810,Z504,Z504⟩,(R Z1629 u16 16),Z2628,(R (R (R (R Z4858 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R Z695 u16 16),Z7318,(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1865 u108 108),(R u124 Z3029 124),(R (R Z5616 u63 63) u127 127)⟩,⟨⟨(R u88 Z1175 88),Z7496,(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R Z2186 u108 108),Z3531,(R Z6208 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6330 u16 16) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1307,Z7604,Z1307,Z1307⟩,Z2247,Z3620⟩,⟨⟨Z291,Z6668,Z291,Z291⟩,(R u93 Z1484 93),(R u49 Z2496 49),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨Z547,Z6851,Z547,Z547⟩,(R Z1762 u97 97),(R Z2785 u126 126),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z7417 u16 16) u80 80),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,Z1961,(R u124 (R Z3104 u108 108) 124),Z5960⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6416,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1356,(R Z7749 u108 108),Z1356,Z1356⟩,(R u109 Z2317 109),Z3715⟩,⟨⟨(R Z352 u103 103),(R (R Z6764 u16 16) u80 80),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u62 (R u29 Z1504 29) 62),(R u49 Z2531 49),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨Z568,(R (R Z6937 u16 16) u80 80),Z568,Z568⟩,Z1820,(R u120 Z2883 120),(R (R Z5164 u63 63) u127 127)⟩,⟨⟨(R u20 Z997 20),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u20 Z997 20),(R u20 Z997 20)⟩,(R u39 Z2032 39),Z3323,Z6028⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6524,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1394,(R Z7829 u108 108),Z1394,Z1394⟩,(R u45 Z2336 45),Z3769⟩,⟨⟨Z488,Z6793,Z488,Z488⟩,(R u29 Z1564 29),(R u49 Z2591 49),(R (R Z4828 u8 8) u72 72)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z7195 u16 16) u80 80) u108 108),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1836,(R u124 Z2976 124),(R (R Z5442 u63 63) u127 127)⟩,⟨⟨(R Z1117 u24 24),(R (R Z7477 u16 16) u80 80),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2152,Z3452,Z6136⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z6592,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,(R u20 Z1424 20),(R u109 Z2409 109),Z3850⟩,⟨⟨Z508,Z6815,Z508,Z508⟩,(R Z1655 u80 80),(R u124 (R u120 Z2665 120) 124),(R (R Z4869 u8 8) u72 72)⟩,⟨⟨(R Z721 u80 80),(R Z7377 u108 108),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u45 (R u39 Z1873 39) 45),(R Z3051 u127 127),Z5666⟩,⟨⟨(R u88 Z1180 88),Z7521,(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2197,Z3542,Z6224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6344 u16 16) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1335,(R Z7617 u108 108),Z1335,Z1335⟩,Z2255,Z3637⟩,⟨⟨(R Z295 u72 72),Z6692,(R Z295 u72 72),(R Z295 u72 72)⟩,(R u93 Z1489 93),(R u113 Z2507 113),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z555,Z6862,Z555,Z555⟩,(R Z1789 u33 33),(R (R Z2839 u103 103) u127 127),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R Z962 u17 17),(R (R (R Z7437 u16 16) u80 80) u108 108),(R Z962 u17 17),(R Z962 u17 17)⟩,Z1972,(R u62 (R Z3181 u61 61) 62),Z5976⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6432,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1360,Z7771,Z1360,Z1360⟩,(R u109 Z2321 109),Z3726⟩,⟨⟨(R u65 Z447 65),Z6773,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1508 29),(R u113 Z2555 113),(R (R Z4775 u8 8) u72 72)⟩,⟨⟨Z575,Z7022,Z575,Z575⟩,Z1824,(R u120 Z2887 120),(R (R Z5234 u63 63) u127 127)⟩,⟨⟨(R u20 Z1004 20),(R (R Z7459 u16 16) u80 80),(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u120 Z2070 120),Z3337,Z6060⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6544 u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1407,(R u109 Z2356 109),Z3797⟩,⟨⟨Z495,(R Z6799 u108 108),Z495,Z495⟩,(R u93 Z1581 93),(R u113 Z2605 113),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z7296 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1847,(R u124 Z2988 124),(R (R Z5498 u63 63) u127 127)⟩,⟨⟨(R u88 Z1132 88),(R (R Z7484 u16 16) u80 80),(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z2170,Z3458,Z6156⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6612,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1442,Z2452,Z3866⟩,⟨⟨Z512,Z6833,Z512,Z512⟩,(R Z1735 u33 33),(R u49 Z2682 49),(R (R (R (R Z4897 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z767,(R (R Z7398 u16 16) u80 80),Z767,Z767⟩,(R (R Z1920 u97 97) u103 103),(R u124 Z3083 124),(R (R Z5716 u63 63) u127 127)⟩,⟨⟨Z1200,Z7538,Z1200,Z1200⟩,Z2211,Z3572,Z6280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6360,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1347,Z7718,Z1347,Z1347⟩,(R Z2268 u60 60),Z3644⟩,⟨⟨Z314,Z6722,Z314,Z314⟩,(R u93 Z1495 93),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z559,(R Z6868 u108 108),Z559,Z559⟩,Z1811,(R u120 Z2874 120),Z5095⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z7444 u16 16) u80 80),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,Z1976,(R u62 Z3280 62),Z5996⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6448,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1369,(R Z7781 u108 108),Z1369,Z1369⟩,(R u109 Z2326 109),Z3756⟩,⟨⟨Z466,(R (R Z6782 u16 16) u80 80),Z466,Z466⟩,(R u93 Z1529 93),Z2574,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z585,(R (R (R Z7075 u16 16) u80 80) u108 108),Z585,Z585⟩,Z1828,(R u113 Z2927 113),Z5262⟩,⟨⟨(R u93 Z1070 93),(R (R Z7463 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2110 109),Z3359,Z6080⟩⟩,⟨⟨⟨(R Z163 u8 8),Z6560,(R Z163 u8 8),(R Z163 u8 8)⟩,Z1411,(R u109 Z2362 109),Z3814⟩,⟨⟨Z499,Z6805,Z499,Z499⟩,(R u93 Z1593 93),(R u113 Z2615 113),(R (R (R (R Z4848 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z7305 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1854,(R (R Z3020 u60 60) u63 63),(R (R Z5541 u63 63) u127 127)⟩,⟨⟨Z1146,Z7490,Z1146,Z1146⟩,Z2182,Z3464,Z6192⟩⟩,⟨⟨⟨Z264,Z6628,Z264,Z264⟩,(R u124 Z1449 124),(R Z2459 u16 16),Z3875⟩,⟨⟨Z525,(R Z6841 u108 108),Z525,Z525⟩,Z1750,(R u62 Z2754 62),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R Z774 u80 80),(R (R (R Z7404 u16 16) u80 80) u108 108),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1936,(R u124 Z3091 124),(R (R Z5737 u63 63) u127 127)⟩,⟨⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z7552,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,Z2235,Z3593,(R (R Z6296 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18182 ok18182)
