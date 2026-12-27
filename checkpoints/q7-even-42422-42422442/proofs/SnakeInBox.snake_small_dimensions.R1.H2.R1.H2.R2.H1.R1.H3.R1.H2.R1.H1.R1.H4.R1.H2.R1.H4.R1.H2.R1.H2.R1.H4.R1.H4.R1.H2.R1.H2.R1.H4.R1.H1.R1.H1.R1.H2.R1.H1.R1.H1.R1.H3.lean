import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s41978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 1071984265065775208) (lf 57349)) (node (lf 3825541157) (lf 13087211548) (lf 3825541157) (lf 3825541157)) (node (lf 1728707) (lf 11543347244) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 7822239238048180518958) (lf 7852564517) (lf 7852564517))) (node (node (lf 110510650499207) (lf 3359035) (lf 882782498147827724) (lf 110510650499207)) (node (lf 4362461229) (lf 954868679756505152) (lf 4362461229) (lf 4362461229)) (node (lf 59928551661581) (lf 17046683724) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 963886876543598676) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140973581) (lf 3228003) (lf 1153029269094957112) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 139647641436176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 117653516156956) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753663541480) (lf 1130504671069667342) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 237595) (lf 1135014318145765392) (lf 1153052362060709992) (lf 237595)) (node (lf 1564827) (lf 1134986279256686608) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 7379517376979811090472) (lf 8389369933) (lf 8389369933)) (node (lf 66528306077785) (lf 1130534360702631992) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1597575) (lf 3178765) (lf 1108016360619688046) (lf 1597575)) (node (lf 15637749897) (lf 963877533244899358) (lf 15637749897) (lf 15637749897)) (node (lf 1026930679425286276) (lf 131953073193006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 7896107282434980642868) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3162439) (lf 9076626824669780443150) (lf 11476770955)) (node (lf 7583834153) (lf 123158389325900) (lf 7583834153) (lf 7583834153)) (node (lf 62127843418185) (lf 16107110512) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135037413930598572) (lf 1130504670667014152) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1543675923) (lf 3342703) (lf 1044942872669372484) (lf 1543675923)) (node (lf 12416639127) (lf 9297870661063897497616) (lf 12416639127) (lf 12416639127)) (node (lf 53332287348809) (lf 756691606870229022) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727597867061) (lf 1044920335634071572) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12819095695) (lf 12080144436) (lf 12819095695) (lf 12819095695)) (node (lf 4094009373) (lf 11543085084) (lf 4094009373) (lf 4094009373)) (node (lf 17114603743) (lf 1080956277062467624) (lf 17114603743) (lf 17114603743)) (node (lf 2056427) (lf 1130534361507938372) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 738665110377365512) (lf 9463472261)) (node (lf 3020201997) (lf 810742495423397932) (lf 3020201997) (lf 3020201997)) (node (lf 57730333745223) (lf 109963377180726) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205487820840) (lf 900819989085880374) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 79174300680324) (lf 3244369) (lf 9076861015148939018260) (lf 79174300680324)) (node (lf 16308953267) (lf 1080981571400237142) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 774711497837576220) (lf 14430134419) (lf 14430134419)) (node (lf 16175194343) (lf 140747891343368) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981059645083369476) (lf 3441021) (lf 9076861041537218084932) (lf 10182981059645083369476)) (node (lf 66524279136297) (lf 6641611572038928285712) (lf 66524279136297) (lf 66524279136297)) (node (lf 123159866671304) (lf 9371756724247253647390) (lf 123159866671304) (lf 123159866671304)) (node (lf 9298262528114529304756) (lf 140754333909014) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88253503491431971867082756) (lf 14362001475) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341879) (lf 95668115193886) (lf 8523341879) (lf 8523341879)) (node (lf 15101321433) (lf 7084333445201925619756) (lf 15101321433) (lf 15101321433)) (node (lf 14093884496544902529086) (lf 138004547862598) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4764852231) (lf 3457325) (lf 1044909887320539144) (lf 4764852231)) (node (lf 1062952877763625100) (lf 95662612439086) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595131529) (lf 138551351017536) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110232232) (lf 9298113886230101524552) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 87420906365063) (lf 3359067) (lf 882795692287361060) (lf 87420906365063)) (node (lf 93091568025198314593222676) (lf 9663905808) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307415701) (lf 94566053412892) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913489) (lf 972862741059141644) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256777031044682629126) (lf 878288798419763216) (lf 140751984590928) (lf 10256777031044682629126)) (node (lf 105565532881064) (lf 819734302119346192) (lf 105565532881064) (lf 105565532881064)) (node (lf 2056415) (lf 774711502937882664) (lf 2056415) (lf 2056415)) (node (lf 140204310323415) (lf 1130537657895387172) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1026919682362613892) (lf 17047249022) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4362592313) (lf 100066832859176) (lf 4362592313) (lf 4362592313)) (node (lf 1925351) (lf 900814491527741484) (lf 1925351) (lf 1925351)) (node (lf 141304358772929) (lf 138004682096720) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 155655) (lf 3416479) (lf 1130538761970434152) (lf 155655)) (node (lf 57728185999397) (lf 756691603313459230) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412128261) (lf 131952938975276) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241477) (lf 900815588086579246) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261111941) (lf 3350935) (lf 972854491232206860) (lf 110512261111941)) (node (lf 3154452497) (lf 109964249628744) (lf 3154452497) (lf 3154452497)) (node (lf 100344827939109294114947084) (lf 14228062292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016382146554406048989228) (lf 9372026971011221946454) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5435957263) (lf 3211625) (lf 1062950674377605176) (lf 5435957263)) (node (lf 31339772796951) (lf 819734300642738192) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804653084887) (lf 1080980466318344220) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852679251) (lf 1130531059349127182) (lf 7852679251) (lf 7852679251))) (node (node (lf 1269899) (lf 10603749406) (lf 1153056760375722092) (lf 1269899)) (node (lf 2056371) (lf 9298113855443775946768) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 9371765736944066543656) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466164312) (lf 1130538758749208632) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 873778601320824964) (lf 3244303) (lf 140754334679156) (lf 873778601320824964)) (node (lf 128105521160329) (lf 107212987891742) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736550504451858498) (lf 100067638165556) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040927463) (lf 1008905279020564532) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 140747018469390) (lf 7453250302387237781643)) (node (lf 11216124835161132335144) (lf 138546787221571) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 62127843418129) (lf 17046683768) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856929839) (lf 137997836664840) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10134659219) (lf 3195253) (lf 1044942872669454404) (lf 10134659219)) (node (lf 16577388723) (lf 756683907336044560) (lf 16577388723) (lf 16577388723)) (node (lf 66526963769429) (lf 7379472335485979164702) (lf 66526963769429) (lf 66526963769429)) (node (lf 112434676557187077582389300) (lf 1130538756333289492) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15101075615) (lf 12885426211) (lf 15101075615) (lf 15101075615)) (node (lf 12953559213) (lf 12885426204) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 8265096200508301541416) (lf 14967038111) (lf 14967038111)) (node (lf 14020088513050138345532) (lf 1130538759554515012) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10000375941) (lf 3408159) (lf 7969822176946659196936) (lf 10000375941)) (node (lf 90673421238057828838834188) (lf 107213927055404) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874309) (lf 123157516910646) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205353373736) (lf 9371909859828724056118) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 94567664820356) (lf 3424597) (lf 972859988790345750) (lf 94567664820356)) (node (lf 31339638579237) (lf 131949449314371) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 92364077334556) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194287) (lf 1130484879725854732) (lf 16175194287) (lf 16175194287))) (node (node (lf 116558232961156) (lf 3359103) (lf 118753162035270) (lf 116558232961156)) (node (lf 66524816023593) (lf 783705505100316688) (lf 66524816023593) (lf 66524816023593)) (node (lf 778323) (lf 9371900839435329765406) (lf 778323) (lf 778323)) (node (lf 69827109511271) (lf 90170355925028) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 88255274414894044026257412) (lf 15033983072) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 109961766567966) (lf 12953575607) (lf 12953575607)) (node (lf 17248821465) (lf 9297942734051098345516) (lf 17248821465) (lf 17248821465)) (node (lf 141304358953199) (lf 138005084799046) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1122439) (lf 3244337) (lf 972852292208951304) (lf 1122439)) (node (lf 4228243471) (lf 1144021519413788718) (lf 4228243471) (lf 4228243471)) (node (lf 127556839309448) (lf 117661166649416) (lf 127556839309448) (lf 127556839309448)) (node (lf 109412288176133265261412394) (lf 9298239987019668127816) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10671497359) (lf 3490139) (lf 140748494782500) (lf 10671497359)) (node (lf 99517816152213) (lf 95667175669776) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 963865983540641820) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584194665) (lf 1062934733606715404) (lf 7584194665) (lf 7584194665))) (node (node (lf 100615985488019) (lf 864770297789153296) (lf 140753058463824) (lf 100615985488019)) (node (lf 1007677) (lf 9297978747454954586128) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 783718699239850024) (lf 1728667) (lf 1728667)) (node (lf 1144050111280365782) (lf 140754334023716) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 15503581353) (lf 107213926793244) (lf 15503581353) (lf 15503581353)) (node (lf 12953559225) (lf 116559507521576) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 963864884029259820) (lf 1925315) (lf 1925315)) (node (lf 141303419248833) (lf 138005219033168) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 1130537662727225452) (lf 286739)) (node (lf 7046766601) (lf 819741998096760862) (lf 7046766601) (lf 7046766601)) (node (lf 97926681115941660810297348) (lf 98967723868206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 8855401021365870575662) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454313395251101828) (lf 3506497) (lf 140746884251660) (lf 7379454313395251101828)) (node (lf 7583686673) (lf 109964249989192) (lf 7583686673) (lf 7583686673)) (node (lf 16040845455) (lf 131955757547606) (lf 16040845455) (lf 16040845455)) (node (lf 139104396091621) (lf 9372081028500401651824) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5435957257) (lf 3342697) (lf 1153040264211398712) (lf 5435957257)) (node (lf 11437260579666835947542) (lf 1080943082922541072) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 999917878962176150) (lf 117655797940252) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16443662515) (lf 1130493676355878932) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478164998020038606860) (lf 13087604776) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548349) (lf 1080943083460100112) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 7822320299542938452008) (lf 6510338135) (lf 6510338135)) (node (lf 13872496542763149099064) (lf 107762542051396) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 2483101701) (lf 3293461) (lf 7231754255613330292744) (lf 2483101701)) (node (lf 7181033515) (lf 878296496611885096) (lf 7181033515) (lf 7181033515)) (node (lf 1646665) (lf 116560312827956) (lf 1646665) (lf 1646665)) (node (lf 1958119) (lf 8855401024664405458996) (lf 1958119) (lf 1958119))) (node (node (lf 24740957921293) (lf 3375437) (lf 828743700665794580) (lf 24740957921293)) (node (lf 11216124835160998084624) (lf 963886874261880899) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 12396716465226405969936) (lf 810734797835190300) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 110621361578709332567834670) (lf 1130531058946473992) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14161436819) (lf 3424633) (lf 1107993268392165444) (lf 14161436819)) (node (lf 16577388695) (lf 7084324422609508073488) (lf 16577388695) (lf 16577388695)) (node (lf 123709622509781) (lf 9371720695450234617886) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664461525) (lf 1130511268676403222) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15033958558) (lf 13422362691) (lf 15033958558) (lf 15033958558)) (node (lf 16980091053) (lf 14362001436) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 9298122875837170237480) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 10402529350) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 882780298453483528) (lf 13221666949)) (node (lf 130304812884133) (lf 94566053601324) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259970569) (lf 139650191573046) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 1135012667535753280) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603750411) (lf 3408215) (lf 1153040261929697302) (lf 25840603750411)) (node (lf 64324987412501) (lf 1144046255204073539) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 1144006672784883740) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718439) (lf 828747552983023628) (lf 17114718439) (lf 17114718439))) (node (node (lf 116560313360516) (lf 3506559) (lf 1044953867785797702) (lf 116560313360516)) (node (lf 11511308769138242404392) (lf 9297942718657935556624) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 104576584825608356753915930) (lf 9372080983420424912926) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975260759) (lf 1130522264732368932) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99517145063557) (lf 983075) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292335) (lf 123155906297886) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 9297969755648862617644) (lf 827459) (lf 827459)) (node (lf 9445881521099733975230) (lf 17180876870) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1122313) (lf 3391797) (lf 8560262102494514708488) (lf 1122313)) (node (lf 11745452175) (lf 1080971125033140276) (lf 11745452175) (lf 11745452175)) (node (lf 7181279307) (lf 138551887888456) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 9372081006510169096264) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 3408225) (lf 1071946878650286116) (lf 11745222795)) (node (lf 103916265447573) (lf 109960827043856) (lf 103916265447573) (lf 103916265447573)) (node (lf 9002984002601856041108) (lf 1135002771930857500) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107241) (lf 1098963530625744908) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118208171532423) (lf 107212048007184) (lf 140753326932048) (lf 118208171532423)) (node (lf 94905178124558540946620442) (lf 8855337954478412857360) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 9297942731852075089960) (lf 1810525) (lf 1810525)) (node (lf 1144050110474928310) (lf 138001057890360) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12282355847) (lf 5100822556) (lf 12282355847) (lf 12282355847)) (node (lf 1153027620231151800) (lf 11275272232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 1144008871808434220) (lf 7315726437) (lf 7315726437)) (node (lf 1157564758318907584) (lf 1062968269717995608) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1130538762238869612) (lf 1204357)) (node (lf 11342749833) (lf 86866519416862) (lf 11342749833) (lf 11342749833)) (node (lf 125907571875973) (lf 11677564974) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041038983332) (lf 9371954891426951331886) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1138699) (lf 3195205) (lf 1153051256375050252) (lf 1138699)) (node (lf 4362444817) (lf 1144024269602144328) (lf 4362444817) (lf 4362444817)) (node (lf 130856783528078) (lf 131956428636256) (lf 130856783528078) (lf 130856783528078)) (node (lf 1135039063399416036) (lf 698139315229851656) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956873) (lf 3162479) (lf 9076870042139403075640) (lf 9731956873)) (node (lf 12416639155) (lf 6641539514444890226704) (lf 12416639155) (lf 12416639155)) (node (lf 1108007568553951382) (lf 139646433427484) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007157) (lf 85222083837972) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 11677319203) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140541) (lf 1143993478646005776) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 900812292504485928) (lf 6376054815) (lf 6376054815)) (node (lf 1007723) (lf 1044942876092203076) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630618117) (lf 3326231) (lf 639585919246123016) (lf 4630618117)) (node (lf 11745452171) (lf 1008913530189774888) (lf 11745452171) (lf 11745452171)) (node (lf 40136939708425) (lf 12080578612) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 9298167918430513791028) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42334217805837) (lf 3490125) (lf 140747421122580) (lf 42334217805837)) (node (lf 12282405043) (lf 116556286296131) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 1080950779503951900) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735787) (lf 1130534357481406472) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46731190509587) (lf 3219847) (lf 9076770969544670511172) (lf 46731190509587)) (node (lf 31339772813353) (lf 8855211853688846254096) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008925627905638600) (lf 8855220868584682405918) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1135041812513980628) (lf 1044920335768289302) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 352291) (lf 1597516) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 16912449564) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 9298167911833444024360) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445872513899808129212) (lf 138003205521478) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 8707745983091911983112) (lf 1006706695)) (node (lf 1062952877763674276) (lf 878301994572759086) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57730333745161) (lf 117660629778496) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461640) (lf 1144024264971223112) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961448981879765196806) (lf 3211609) (lf 8560118002699601379364) (lf 9961448981879765196806)) (node (lf 64324987297813) (lf 139646433427523) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510599237829) (lf 94563100622876) (lf 121510599237829) (lf 121510599237829)) (node (lf 9372026984762366017710) (lf 85221546967052) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 30238650327047) (lf 13087408144) (lf 1062968266563715152) (lf 30238650327047)) (node (lf 106115288703145) (lf 810727105817378832) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056413) (lf 774711499985092648) (lf 2056413) (lf 2056413)) (node (lf 113038991888536552793096246) (lf 1130533259848810532) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 125905692565637) (lf 16912449603) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325167) (lf 139648580960286) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 900814488574951468) (lf 1892581) (lf 1892581)) (node (lf 141304359002337) (lf 127553751547984) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 79791760605864921497911300) (lf 3408183) (lf 1152999579327774732) (lf 79791760605864921497911300)) (node (lf 16040583343) (lf 100063611740214) (lf 16040583343) (lf 16040583343)) (node (lf 59928551710733) (lf 15033172044) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722712141) (lf 1144031961552699468) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11745353871) (lf 3514795) (lf 8707908128071660404772) (lf 11745353871)) (node (lf 134702322458773) (lf 123154966773776) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254355) (lf 954873077803057180) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153054011731837160) (lf 140747891376140) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 963857191810515078) (lf 1080943082922860560) (lf 1153051261475323992) (lf 963857191810515078)) (node (lf 1548443) (lf 954842291477512208) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 7822230227550390878248) (lf 6510321693) (lf 6510321693)) (node (lf 66528440393785) (lf 1044936279022436408) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 126455515512966) (lf 123158389325852) (lf 126455515512966) (lf 126455515512966)) (node (lf 614467) (lf 98967589650476) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1135001672419835948) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 140751984877656) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 1099005862830047336) (lf 90117)) (node (lf 2751766537) (lf 138546787147804) (lf 2751766537) (lf 2751766537)) (node (lf 1613893) (lf 116559775957036) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 819750797746552878) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111943) (lf 3391803) (lf 7969876222341210996748) (lf 110512261111943)) (node (lf 3154485265) (lf 963875879145463872) (lf 3154485265) (lf 3154485265)) (node (lf 100344827939109294114947140) (lf 117661971955796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 9371909876321398472788) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361898509) (lf 3309923) (lf 1107986671322316856) (lf 44531361898509)) (node (lf 9002857884217955877012) (lf 756683904920027152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 123151745384476) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753663525096) (lf 85221681184782) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 253979) (lf 1143993478645571600) (lf 9076870070726705397868) (lf 253979)) (node (lf 2056383) (lf 1143993478645645328) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 7896026211044618059816) (lf 6241755165) (lf 6241755165)) (node (lf 66528306077753) (lf 1098979474550980664) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1204363) (lf 3244301) (lf 140753461534830) (lf 1204363)) (node (lf 101716168319113) (lf 1008893184392585246) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670170696942895236) (lf 11677925422) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986864231) (lf 8855337974269622157364) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624254603) (lf 3211591) (lf 1153022669206519822) (lf 13624254603)) (node (lf 7583637521) (lf 131948912148547) (lf 7583637521) (lf 7583637521)) (node (lf 44535388905489) (lf 138554572243056) (lf 44535388905489) (lf 44535388905489)) (node (lf 1135039063399366828) (lf 882790748243132424) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 3422724115) (lf 3457393) (lf 1062957271447289924) (lf 3422724115)) (node (lf 16577405111) (lf 9371657637358869921808) (lf 16577405111) (lf 16577405111)) (node (lf 66526963769431) (lf 9297915704756752678942) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306044981) (lf 1130531059751780372) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 8191210140077751713934) (lf 13087703092) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 11677319196) (lf 8389107757) (lf 8389107757)) (node (lf 15101321375) (lf 92367030419496) (lf 15101321375) (lf 15101321375)) (node (lf 2072701) (lf 1098986071620747332) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 738665111048454152) (lf 10000343173)) (node (lf 7315234853) (lf 900814488306475052) (lf 7315234853) (lf 7315234853)) (node (lf 48933166964745) (lf 12214435894) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807456308923179341512744) (lf 963870381587398710) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 774698310208405636) (lf 3162451) (lf 1153055654958497812) (lf 774698310208405636)) (node (lf 16308920467) (lf 117655797940291) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 810740295393411100) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 140754333794312) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283283) (lf 3473789) (lf 1153051260133146692) (lf 117110136283283)) (node (lf 35737953542185) (lf 6715398548333900709904) (lf 35737953542185) (lf 35737953542185)) (node (lf 778333) (lf 9371765731446508404766) (lf 778333) (lf 778333)) (node (lf 1135041811574325428) (lf 1130504672546062372) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 88255274414894044227608610) (lf 14362894422) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228243487) (lf 98966650126366) (lf 4228243487) (lf 4228243487)) (node (lf 17248821471) (lf 7379481350381815316524) (lf 17248821471) (lf 17248821471)) (node (lf 14093884496544902398014) (lf 130852286480454) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4764917767) (lf 3359023) (lf 1062924286098456584) (lf 4764917767)) (node (lf 1433647) (lf 107214061273134) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 139650862661696) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992018976014504) (lf 963880279473832008) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 96216999387271) (lf 3391835) (lf 8560172045895129923620) (lf 96216999387271)) (node (lf 101716973740197) (lf 86871082516496) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 1135001672419213340) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584211049) (lf 1130522263121756172) (lf 7584211049) (lf 7584211049))) (node (node (lf 10256777044239291965458) (lf 774698305241579536) (lf 1062977062656868432) (lf 10256777044239291965458)) (node (lf 516157) (lf 7822239221555506102288) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 9297933724652820332584) (lf 1826971) (lf 1826971)) (node (lf 140204310323383) (lf 1107975678689460260) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1026919682631049348) (lf 86865915133980) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1441187619047702584) (lf 105564391079976) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 9298059827641410191404) (lf 1990887) (lf 1990887)) (node (lf 141304224686305) (lf 134150821412944) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 286727) (lf 3449251) (lf 140754334580840) (lf 286727)) (node (lf 57727112224777) (lf 878296495940796446) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943860034904130) (lf 11543707692) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 7822320302841473335342) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261177481) (lf 3375425) (lf 1044912086343876620) (lf 110512261177481)) (node (lf 7583686697) (lf 963880284506996808) (lf 7583686697) (lf 7583686697)) (node (lf 100344827939107644646129676) (lf 138552693194836) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091627) (lf 1135024762164019286) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140957193) (lf 3228009) (lf 1107986671322398776) (lf 1140957193)) (node (lf 65424767508531) (lf 900799095143366672) (lf 65424767508531) (lf 65424767508531)) (node (lf 122610110881943) (lf 116556286296092) (lf 122610110881943) (lf 122610110881943)) (node (lf 111830139851395719213236274) (lf 1062934733740933134) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10478020865789331144716) (lf 13087522846) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1400987) (lf 9371900831738748370960) (lf 1400987) (lf 1400987)) (node (lf 16980353237) (lf 9298023796645367906344) (lf 16980353237) (lf 16980353237)) (node (lf 13872496543863466164280) (lf 140754334187576) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1089541) (lf 3457297) (lf 140753998405750) (lf 1089541)) (node (lf 1044936279962452104) (lf 1134993975838007326) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12027664485213765386246) (lf 105565196386356) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577798375) (lf 1080962874132234292) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3342663) (lf 1153040261392826382) (lf 1155085)) (node (lf 11216124825265393434640) (lf 138551552344140) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 62128917192777) (lf 139654889193596) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574767) (lf 85221278613512) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013707411) (lf 3252619) (lf 1062957271447371844) (lf 12013707411)) (node (lf 135801968418967) (lf 7895963147455695224848) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426865737) (lf 774706002426953758) (lf 66526426865737) (lf 66526426865737)) (node (lf 139104664576213) (lf 140754333892628) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15101075601) (lf 12885450816) (lf 15101075601) (lf 15101075601)) (node (lf 16980123837) (lf 13422362652) (lf 16980123837) (lf 16980123837)) (node (lf 2089183) (lf 8265105207707556298792) (lf 2089183) (lf 2089183)) (node (lf 114852565098911132447113276) (lf 140750642962500) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 8560117987306438590472) (lf 11074117765)) (node (lf 95119232770189) (lf 963864884029186092) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120437257) (lf 131953610063926) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 1008906380142968886) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 3473749) (lf 1062931982679932950) (lf 1171471)) (node (lf 31339638579221) (lf 131954482544752) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610133) (lf 963862685005709340) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718443) (lf 1130485979237498892) (lf 17114718443) (lf 17114718443))) (node (node (lf 116560313360530) (lf 3383707) (lf 127550328799302) (lf 116560313360530)) (node (lf 11511056563710617616424) (lf 7822203192758487072784) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 778315) (lf 9371909846634584522782) (lf 778315) (lf 778315)) (node (lf 69827109511255) (lf 137999715713060) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 99517413531813) (lf 16107044899) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 10603823134) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942040) (lf 7379508371979579588652) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304358953183) (lf 135250333057094) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 10134610055) (lf 3309873) (lf 1044909887320621064) (lf 10134610055)) (node (lf 7449468943) (lf 954870335466537012) (lf 7449468943) (lf 7449468943)) (node (lf 1044953874296242312) (lf 123158724870216) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040960235) (lf 9372026963314640552008) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 3539291) (lf 972867685371740196) (lf 11745239183)) (node (lf 134702322573477) (lf 98965710602256) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 1008901980485435420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584194641) (lf 1130533258238197772) (lf 7584194641) (lf 7584194641))) (node (node (lf 118208171532435) (lf 900799095143686160) (lf 1071986461069115472) (lf 118208171532435)) (node (lf 516123) (lf 9371765723749927010320) (lf 516123) (lf 516123)) (node (lf 2056395) (lf 7822203205952626606120) (lf 2056395) (lf 2056395)) (node (lf 1144050111280365750) (lf 882806692436803640) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12282306695) (lf 107214061027356) (lf 12282306695) (lf 12282306695)) (node (lf 141300197728441) (lf 117659019165736) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 1008900880974053420) (lf 1990851) (lf 1990851)) (node (lf 1157564759124345056) (lf 17181139024) (lf 1157564759124345056) (lf 1157564759124345056))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 1108015258624950299) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 878307491057238046) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115943859833552900) (lf 100067235512366) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 9371909855430677545006) (lf 16443547845) (lf 16443547845))) (node (node (lf 900812293645844612) (lf 3522881) (lf 8707836057283482812428) (lf 900812293645844612)) (node (lf 4362444841) (lf 1135017065582231619) (lf 4362444841) (lf 4362444841)) (node (lf 15973728458) (lf 14362280022) (lf 15973728458) (lf 15973728458)) (node (lf 132507057823917) (lf 698134917183275016) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035389073414974177288) (lf 3359083) (lf 9076861034940148318264) (lf 10035389073414974177288)) (node (lf 11437512784544570728498) (lf 1134986279256293392) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 9076798002144061571222) (lf 1135024762163740700) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 1130504671472320532) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302559) (lf 11543085091) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 9298239956233342550032) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 7896107275837910876200) (lf 8523620447) (lf 8523620447)) (node (lf 1024123) (lf 138001863278660) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630585349) (lf 3162391) (lf 630578719991365640) (lf 4630585349)) (node (lf 11745468587) (lf 810740295393411107) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 117659824472116) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023655) (lf 963869284357554228) (lf 2023655) (lf 2023655))) (node (node (lf 42333143965709) (lf 3391821) (lf 9002839851673342902292) (lf 42333143965709)) (node (lf 1466419) (lf 963886881576763476) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 819741997224149020) (lf 1728595) (lf 1728595)) (node (lf 13503521126143666995246) (lf 1062934733338279944) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 140750642348100) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 7379472327789397770256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441764553) (lf 6641611579735509680158) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664461493) (lf 85222218055702) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 123158188507280) (lf 13423370312) (lf 123158188507280) (lf 123158188507280)) (node (lf 1564735) (lf 15033171996) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 9371909852132142661672) (lf 53332690018385) (lf 53332690018385)) (node (lf 9445872513900345131228) (lf 8255045702) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 882780299124572168) (lf 13221798021)) (node (lf 130303739076749) (lf 107213927415852) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333810761) (lf 109964048269376) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789388457) (lf 1080973869248512072) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 25840603750407) (lf 3424599) (lf 9076861016248450646038) (lf 25840603750407)) (node (lf 31339638464533) (lf 1144046259834699888) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 783720896249823260) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203773452463) (lf 1130504670935449612) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 3539327) (lf 140751984590918) (lf 1237015)) (node (lf 106115288719541) (lf 9371729694952907980816) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 6641602578033813061672) (lf 1827037) (lf 1827037)) (node (lf 69826975260727) (lf 1044925283906158628) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 125906229469349) (lf 983107) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292319) (lf 131951999451166) (lf 12819292319) (lf 12819292319)) (node (lf 876647) (lf 7379517379178834346028) (lf 876647) (lf 876647)) (node (lf 9445881521099197104318) (lf 17181925446) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 22541129293831) (lf 3424565) (lf 1153040260990173192) (lf 22541129293831)) (node (lf 16040452267) (lf 98964100112436) (lf 16040452267) (lf 16040452267)) (node (lf 5167996939) (lf 139651399532616) (lf 5167996939) (lf 5167996939)) (node (lf 16040943787) (lf 963886874261880908) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911367) (lf 3440993) (lf 1098968476817162276) (lf 96217938911367)) (node (lf 101716973625493) (lf 9664299024) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 1144014369366392860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363565) (lf 1130537656284774412) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118209782210711) (lf 954870333050617872) (lf 140753461166160) (lf 118209782210711)) (node (lf 1564861) (lf 900799098364952592) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 7084360464600666636328) (lf 6510321749) (lf 6510321749)) (node (lf 9372058511608756486326) (lf 101165472284728) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15503646895) (lf 13086851100) (lf 15503646895) (lf 15503646895)) (node (lf 1597507) (lf 138549740404776) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 8855446056262632734764) (lf 7852597349) (lf 7852597349)) (node (lf 1157563658807279808) (lf 1130533263338471512) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 140753327317100) (lf 1597573)) (node (lf 15637749925) (lf 107212987531294) (lf 15637749925) (lf 15637749925)) (node (lf 125908377182341) (lf 116559910174766) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 7379517383576880857140) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3227973) (lf 1153052355886694412) (lf 1006739467)) (node (lf 7583834157) (lf 116553870311491) (lf 7583834157) (lf 7583834157)) (node (lf 15973728398) (lf 15033368672) (lf 15973728398) (lf 15973728398)) (node (lf 9298240007368016167084) (lf 738675560167014408) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731940489) (lf 3244399) (lf 1153055657374416952) (lf 9731940489)) (node (lf 135802102669491) (lf 6715326490739862650896) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 6641584558137745408030) (lf 1777753) (lf 1777753)) (node (lf 68727597867123) (lf 137998641971220) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10551960982613777399822) (lf 11677491246) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 9372080975723843518480) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 9298059825442386935848) (lf 8523603999) (lf 8523603999)) (node (lf 2072827) (lf 1130531062973005892) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483200005) (lf 3375389) (lf 1152999579059339272) (lf 2483200005)) (node (lf 15772016811) (lf 1135014319756378152) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852103) (lf 138550545711156) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129453998121) (lf 9298239976024551850036) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 81000834017446539126980612) (lf 3539277) (lf 9002983966861419020308) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 1135023667417153620) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 86869471903772) (lf 16309199059) (lf 16309199059)) (node (lf 16175194347) (lf 1098963530357309448) (lf 16175194347) (lf 16175194347))) (node (node (lf 29139004465157) (lf 3375485) (lf 1153040265016705092) (lf 29139004465157)) (node (lf 66524279136309) (lf 774698308798349328) (lf 66524279136309) (lf 66524279136309)) (node (lf 123159866687700) (lf 783713204634501150) (lf 123159866687700) (lf 123159866687700)) (node (lf 1135041812513980596) (lf 1130531059885998102) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 417827) (lf 14227767363) (lf 417827) (lf 417827)) (node (lf 8523358271) (lf 17046683676) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 9371954888128416448552) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9335178535360133824700) (lf 127553751547974) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 1153029265873731592) (lf 1543577607)) (node (lf 1062944631225090188) (lf 878307492130979886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 99135754527527676485877828) (lf 123158187999296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992019110461608) (lf 7896161336625625464904) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 87420906365067) (lf 3277145) (lf 9002839860469435924516) (lf 87420906365067)) (node (lf 93091568025198314593337380) (lf 139651063988344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007239381) (lf 963864884028997660) (lf 134705007239381) (lf 134705007239381)) (node (lf 1974385) (lf 137998105100300) (lf 1974385) (lf 1974385))) (node (node (lf 47830836371463) (lf 79169333723152) (lf 1071975465952673872) (lf 47830836371463)) (node (lf 105565532897460) (lf 9297969740255699828752) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810587) (lf 7822194198753371848744) (lf 1810587) (lf 1810587)) (node (lf 140204310421719) (lf 1071946881670430756) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125906229436549) (lf 16913031292) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325151) (lf 94569274638376) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 7822320301741961707564) (lf 1925349) (lf 1925349)) (node (lf 141304359002305) (lf 138004279394384) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9740205152082650513412) (lf 3424567) (lf 738667310071709708) (lf 9740205152082650513412)) (node (lf 16040452239) (lf 900825483422752832) (lf 16040452239) (lf 16040452239)) (node (lf 59928820162629) (lf 16107044940) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478797) (lf 131949449314380) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 6420178585566483398790) (lf 3539297) (lf 9076861023945032040484) (lf 6420178585566483398790)) (node (lf 6936804533563976614036) (lf 131951059927056) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 1080973869248479260) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153054011731837160) (lf 1130484879860072462) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 963870386419851410) (lf 1080971122617221136) (lf 1153055659521900632) (lf 963870386419851410)) (node (lf 2056381) (lf 963849490866470928) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 810740299956912168) (lf 6241820749) (lf 6241820749)) (node (lf 66528440295513) (lf 1130531062167699512) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 126456052383878) (lf 131948912074780) (lf 126456052383878) (lf 126456052383878)) (node (lf 680003) (lf 100067101294636) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 9372080991117006307372) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 140754334449752) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 1130537662458789992) (lf 155653)) (node (lf 7046766629) (lf 138551552344092) (lf 7046766629) (lf 7046766629)) (node (lf 46734412161093) (lf 117659287601196) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 9297978763947629002798) (lf 15906709733) (lf 15906709733))) (node (node (lf 92918464454789) (lf 3506491) (lf 1153029266142167052) (lf 92918464454789)) (node (lf 7583686701) (lf 1080969471201927232) (lf 7583686701) (lf 7583686701)) (node (lf 100344237589254090412032012) (lf 123159530176596) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792429645) (lf 1144030862041350228) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1140973577) (lf 3342691) (lf 972878680488017976) (lf 1140973577)) (node (lf 9002857885867424645268) (lf 774698303697944592) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 138546787221532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1990771) (lf 85221681266702) (lf 1990771) (lf 1990771))) (node (node (lf 1302683) (lf 548892) (lf 9076897092324469669996) (lf 1302683)) (node (lf 1466539) (lf 8855391997673941401616) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 8264961092519480180776) (lf 8389369885) (lf 8389369885)) (node (lf 66528305946681) (lf 1130537659237564472) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1597579) (lf 3162383) (lf 140754334629998) (lf 1597579)) (node (lf 128105521160357) (lf 1080950779504255006) (lf 128105521160357) (lf 128105521160357)) (node (lf 1026937276495052932) (lf 138550143057966) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927751) (lf 900818889574252596) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 3227975) (lf 1044913185855422478) (lf 11476787339)) (node (lf 7583834129) (lf 131954482479180) (lf 7583834129) (lf 7583834129)) (node (lf 62128917192781) (lf 139654083887216) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1130511267736879112) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 3482023) (lf 140750642266180) (lf 5570207763)) (node (lf 135802102669463) (lf 6346436645261274316816) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882121) (lf 9371702681051725103134) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528305913909) (lf 1130533258775068692) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12953313425) (lf 12214255651) (lf 12953313425) (lf 12953313425)) (node (lf 8389107741) (lf 12080021532) (lf 8389107741) (lf 8389107741)) (node (lf 1827031) (lf 1134999473396219944) (lf 1827031) (lf 1827031)) (node (lf 14020088513050675347548) (lf 1130537660042870852) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 8560027915313891016712) (lf 11074084997)) (node (lf 7315234829) (lf 900827139401121836) (lf 7315234829) (lf 7315234829)) (node (lf 57729259986953) (lf 116560447045686) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 1080963973643862070) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 94567664820362) (lf 3375445) (lf 738672807629848598) (lf 94567664820362)) (node (lf 1089971177462849682) (lf 1144031966183538774) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327135158293) (lf 819747494782369820) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114734831) (lf 698136016963354636) (lf 17114734831) (lf 17114734831))) (node (node (lf 117110136283269) (lf 3506557) (lf 1153052359644790852) (lf 117110136283269)) (node (lf 66524816023605) (lf 7084333429808762830864) (lf 66524816023605) (lf 66524816023605)) (node (lf 761939) (lf 900806794946347038) (lf 761939) (lf 761939)) (node (lf 2023543) (lf 882795697320525860) (lf 2023543) (lf 2023543))) (node (node (lf 88255274378863047984037892) (lf 15033172003) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 100066161770526) (lf 8523341871) (lf 8523341871)) (node (lf 15101305049) (lf 783720898263105580) (lf 15101305049) (lf 15101305049)) (node (lf 14093884496544365527102) (lf 138004682096710) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 9597689991) (lf 3178801) (lf 1071931485487415304) (lf 9597689991)) (node (lf 3154468879) (lf 95665565229102) (lf 3154468879) (lf 3154468879)) (node (lf 127557845983428) (lf 13422395464) (lf 127557845983428) (lf 127557845983428)) (node (lf 1925227) (lf 8855446071655795523656) (lf 1925227) (lf 1925227))) (node (node (lf 9731956871) (lf 3440987) (lf 90165322760228) (lf 9731956871)) (node (lf 101716973740181) (lf 92368640737296) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 1144008871808172060) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211025) (lf 1044920335097200652) (lf 7584211025) (lf 7584211025))) (node (node (lf 10256777044238822162438) (lf 878296495001272336) (lf 1071984262045827152) (lf 10256777044238822162438)) (node (lf 499763) (lf 8855256889685120040976) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 6641611585233067819048) (lf 1728715) (lf 1728715)) (node (lf 140204310192311) (lf 1130538757407031332) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12282355881) (lf 107212987154460) (lf 12282355881) (lf 12282355881)) (node (lf 12953575609) (lf 109962437656616) (lf 12953575609) (lf 12953575609)) (node (lf 1892547) (lf 9371846803936382615596) (lf 1892547) (lf 1892547)) (node (lf 141304224686273) (lf 138005084799056) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 1071986464089030764) (lf 155659)) (node (lf 3825541129) (lf 783713201077731358) (lf 3825541129) (lf 3825541129)) (node (lf 97926090784102505085681668) (lf 138550008840236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 963865983540887598) (lf 16443613413) (lf 16443613413))) (node (node (lf 756683911430455428) (lf 3408193) (lf 1062926485121794060) (lf 756683911430455428)) (node (lf 4362461201) (lf 1080973869248479299) (lf 4362461201) (lf 4362461201)) (node (lf 100344827939109294114897932) (lf 139652204838996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 1144031961552978006) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361882121) (lf 3260777) (lf 140749837041720) (lf 44531361882121)) (node (lf 65424767508503) (lf 954842291477118992) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415255) (lf 1144030862041055260) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 1098963530759962638) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164980977407000588) (lf 11274616867) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056363) (lf 963849493148254224) (lf 2056363) (lf 2056363)) (node (lf 138553499295956) (lf 9371810772940340330536) (lf 138553499295956) (lf 138553499295956)) (node (lf 13872496543863466033208) (lf 107762541969476) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 872488965) (lf 3195157) (lf 140754334695542) (lf 872488965)) (node (lf 1400875) (lf 1135014319085289502) (lf 1400875) (lf 1400875)) (node (lf 12027736542807803314182) (lf 109963242962996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908967) (lf 98964100186164) (lf 1908967) (lf 1908967))) (node (node (lf 24740957888523) (lf 3424585) (lf 9076861011850404134926) (lf 24740957888523)) (node (lf 11216124835161132335120) (lf 139646433067075) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 53331750363153) (lf 756691601501437980) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438324271) (lf 137997836746760) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161191059) (lf 3309943) (lf 1071964470836330564) (lf 14161191059)) (node (lf 12819292311) (lf 6420241635954756255760) (lf 12819292311) (lf 12819292311)) (node (lf 66526963769417) (lf 8855211861385427648542) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104664576181) (lf 1130493676490096662) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12886196368) (lf 13087801408) (lf 12886196368) (lf 12886196368)) (node (lf 12685058221) (lf 622620) (lf 12685058221) (lf 12685058221)) (node (lf 1826975) (lf 8855401018067335692328) (lf 1826975) (lf 1826975)) (node (lf 141304224719085) (lf 140750642700356) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221601413) (lf 3490079) (lf 9076626821371245559816) (lf 13221601413)) (node (lf 130303739125925) (lf 1008913530458210348) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745221) (lf 12214796342) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404841) (lf 9371954895824997842998) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 17043571204107) (lf 3539285) (lf 140747555340310) (lf 17043571204107)) (node (lf 64325255864371) (lf 1135039055815114819) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 1008898681950502940) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773485231) (lf 738675560435449868) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087049461892) (lf 3408255) (lf 129749620490310) (lf 954862087049461892)) (node (lf 94300641436780481776877608) (lf 8855220860888101011472) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 778267) (lf 9372026940224896368670) (lf 778267) (lf 778267)) (node (lf 69827109511223) (lf 90170356006948) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 95119098552453) (lf 16107044931) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575583) (lf 116558836432926) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 810742496027377708) (lf 843877) (lf 843877)) (node (lf 9445881521099734106334) (lf 138005219033158) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1171591) (lf 3195187) (lf 1062924286098538504) (lf 1171591)) (node (lf 61026049810447) (lf 1008913530995081268) (lf 61026049810447) (lf 61026049810447)) (node (lf 127557845983368) (lf 131954818023496) (lf 127557845983368) (lf 127557845983368)) (node (lf 15906726091) (lf 1135017065582624840) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911371) (lf 3318163) (lf 1044925280483409956) (lf 96217938911371)) (node (lf 134702322573461) (lf 100065222246416) (lf 134702322573461) (lf 134702322573461)) (node (lf 8117540287063797563540) (lf 1080959575597105180) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584161873) (lf 1071941932861472780) (lf 7584161873) (lf 7584161873))) (node (node (lf 118209782145171) (lf 900827137522073616) (lf 1099008059235991632) (lf 118209782145171)) (node (lf 1007679) (lf 900799095412162576) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 7895990182247599030312) (lf 1663131) (lf 1663131)) (node (lf 1144050111280234678) (lf 1130511270958104632) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 15503646889) (lf 109955995164700) (lf 15503646889) (lf 15503646889)) (node (lf 17248559293) (lf 123156577386536) (lf 17248559293) (lf 17248559293)) (node (lf 1089999768121016514) (lf 1080958476085723180) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1157564759124345024) (lf 17181925456) (lf 1157564759124345024) (lf 1157564759124345024))))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 1108015261108060268) (lf 1106053)) (node (lf 10920940896786378424328) (lf 900806791725080606) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 125908377215173) (lf 105564793733166) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 8855446057362144362542) (lf 16443547813) (lf 16443547813))) (node (node (lf 900812294115631238) (lf 3547567) (lf 1153040261258608652) (lf 900812294115631238)) (node (lf 3020234769) (lf 1135017070347386952) (lf 3020234769) (lf 3020234769)) (node (lf 14899822734) (lf 138552827412566) (lf 14899822734) (lf 14899822734)) (node (lf 139104396091565) (lf 1130480481410842632) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 79724190736521) (lf 3244397) (lf 1153051259327840312) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 1143993478645252112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270019068054) (lf 1135039055815114780) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16309182643) (lf 882790749048438804) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551816850382935736334) (lf 11543273516) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575917) (lf 9372026932528314974224) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 8265042157312772997160) (lf 6510338079) (lf 6510338079)) (node (lf 1040507) (lf 972885282054144068) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1409392645) (lf 3211543) (lf 7969624018563054534664) (lf 1409392645)) (node (lf 11611234443) (lf 810740296400142376) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964805) (lf 123157382692916) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 9371909858729212428340) (lf 1908841) (lf 1908841))) (node (node (lf 42334217707533) (lf 3440973) (lf 1098959680724058132) (lf 42334217707533)) (node (lf 3691421747) (lf 1080980466318344259) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 86866519113756) (lf 5839167571) (lf 5839167571)) (node (lf 13503584177088541573166) (lf 1130533257969762312) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1220629) (lf 3539321) (lf 8560262135479863541828) (lf 1220629)) (node (lf 1515577) (lf 774698305845559312) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 6715398556030482104350) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664330421) (lf 85222218137622) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15033958544) (lf 622627) (lf 15033958544) (lf 15033958544)) (node (lf 4362592311) (lf 16107044892) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 8855446054063609479208) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445872513900345131196) (lf 16844980294) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7231862348606289805445) (lf 3227941) (lf 7969876220142187741192) (lf 7231862348606289805445)) (node (lf 130304812884109) (lf 1135014320024813612) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933703852041) (lf 12885524544) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108474212521) (lf 109959216463944) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961448974183116652550) (lf 3490135) (lf 1153056754604359702) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 138546787582019) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530389) (lf 810742494416699420) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040911023) (lf 882790748511567884) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650327059) (lf 9663963152) (lf 1108015258624950342) (lf 30238650327059)) (node (lf 101717107974313) (lf 6715425569931664982032) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810643) (lf 7084324435803647606824) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 1130531060825522212) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413499013) (lf 1597560) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 10604183582) (lf 17114325175) (lf 17114325175)) (node (lf 843811) (lf 9297978762848117375020) (lf 843811) (lf 843811)) (node (lf 9408965512754617893054) (lf 118757658394704) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9740061023700435124228) (lf 3473717) (lf 9076861008551869251592) (lf 9740061023700435124228)) (node (lf 131403384971407) (lf 100060658950198) (lf 131403384971407) (lf 131403384971407)) (node (lf 1925323) (lf 14227767372) (lf 1925323) (lf 1925323)) (node (lf 9224444023324234301610) (lf 1135023662652096588) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480967) (lf 3473761) (lf 1107975676206120996) (lf 10671480967)) (node (lf 134702591025317) (lf 116557896908816) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834291348) (lf 1135012667535654940) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303419363561) (lf 1107970729880502284) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118209782145159) (lf 963877532305375248) (lf 140753998102608) (lf 118209782145159)) (node (lf 1548467) (lf 9298059812248247402512) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 7379508369780556333096) (lf 6510321741) (lf 6510321741)) (node (lf 66528440393833) (lf 138001057972280) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100067236446342) (lf 116553870237724) (lf 100067236446342) (lf 100067236446342)) (node (lf 565315) (lf 139649252048936) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 9298167914032467279916) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 1130537661385048152) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 140754334613612) (lf 1138823)) (node (lf 12416524425) (lf 954849988058832926) (lf 12416524425) (lf 12416524425)) (node (lf 1026937276696404162) (lf 117659421818926) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449944167) (lf 7896026217641687826484) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885804043) (lf 3293509) (lf 738668409583337486) (lf 2885804043)) (node (lf 7583670289) (lf 116561319460940) (lf 7583670289) (lf 7583670289)) (node (lf 130856783528078) (lf 138553498501216) (lf 130856783528078) (lf 130856783528078)) (node (lf 1080994218402152620) (lf 1130493675550572552) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 79724123619464) (lf 3285391) (lf 107757508804676) (lf 79724123619464)) (node (lf 12819308727) (lf 7822131135164449013776) (lf 12819308727) (lf 12819308727)) (node (lf 53332287348821) (lf 6715371534432717832222) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306159669) (lf 85222083919892) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10671546511) (lf 13087653934) (lf 10671546511) (lf 10671546511)) (node (lf 4094074909) (lf 10603446300) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 9371846801737359360040) (lf 15101321431) (lf 15101321431)) (node (lf 2089211) (lf 1062957274601717828) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 9002677715489687502856) (lf 4630683653)) (node (lf 1053937981860438154) (lf 1144021519011135528) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57729796874311) (lf 139650057355316) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 1144013269855305780) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95117487743115) (lf 3178833) (lf 1153040261795479572) (lf 95117487743115)) (node (lf 16308936883) (lf 1144030866671910996) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 1134993975837704220) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 1130537656016338952) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46731190509573) (lf 3391869) (lf 1153049061109858372) (lf 46731190509573)) (node (lf 35737953558569) (lf 9297933711458680799248) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311374647496) (lf 9297942726354516951070) (lf 119311374647496) (lf 119311374647496)) (node (lf 1135041812513849524) (lf 1130537656955863062) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1351717) (lf 14228676692) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 92369580261406) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457315920) (lf 1144006672785539112) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2089087) (lf 138004279394374) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764803079) (lf 3457321) (lf 74772159971336) (lf 4764803079)) (node (lf 1062952877763674252) (lf 900815587818102830) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906181) (lf 131954281152576) (lf 128107668906181) (lf 128107668906181)) (node (lf 8855486620552901755048) (lf 8855392028460266979400) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 96216999387275) (lf 3293529) (lf 1153022670682914852) (lf 96216999387275)) (node (lf 93091568025198314593337364) (lf 1144052852273938499) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237781) (lf 1008900880973791260) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946281) (lf 85221547048972) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447049751) (lf 107212047613968) (lf 1098997064119550032) (lf 47832447049751)) (node (lf 101717040857256) (lf 9371756716550672252944) (lf 101717040857256) (lf 101717040857256)) (node (lf 1827027) (lf 7895981175048344272936) (lf 1827027) (lf 1827027)) (node (lf 140204310421687) (lf 1130534359360454692) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1026919682631073957) (lf 17046683683) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 9371810785588483047582) (lf 95668786282536) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990885) (lf 8265042159511796252716) (lf 1990885) (lf 1990885)) (node (lf 141304358904033) (lf 129752774836304) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 9740205152083120300038) (lf 3277113) (lf 1153022669072302092) (lf 9740205152083120300038)) (node (lf 1071961176664260750) (lf 105558217089088) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535388872717) (lf 983116) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478765) (lf 1144046255204073548) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1187857) (lf 3162467) (lf 1153051257985663012) (lf 1187857)) (node (lf 9002857885867424759972) (lf 9664659472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 109959216431132) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507124990184) (lf 1130485979371716622) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 963870385950048390) (lf 107212048367632) (lf 1153056759033544792) (lf 963870385950048390)) (node (lf 1564851) (lf 1080943082922934288) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 9297969753449839362088) (lf 8389369941) (lf 8389369941)) (node (lf 66528440295481) (lf 1062950677531951160) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 126456052433030) (lf 131954482479132) (lf 126456052433030) (lf 126456052433030)) (node (lf 1614019) (lf 105564659515436) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 7896017207143898185774) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 1062977065811017832) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 1108013062084804712) (lf 90119)) (node (lf 31338833158153) (lf 139651063988252) (lf 31338833158153) (lf 31338833158153)) (node (lf 55531042086981) (lf 123156845821996) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443580645) (lf 9371765740242601426990) (lf 16443580645) (lf 16443580645))) (node (node (lf 110510650499205) (lf 3522875) (lf 1044912086343794700) (lf 110510650499205)) (node (lf 4362461225) (lf 109956263641123) (lf 4362461225) (lf 4362461225)) (node (lf 100344827885064449117683724) (lf 131955623329876) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792233005) (lf 1080981566367072342) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898505) (lf 3178857) (lf 1044936275599687736) (lf 44531361898505)) (node (lf 1499191) (lf 783705503086903312) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 139646433067036) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913395) (lf 1044920335231418382) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269907) (lf 1597468) (lf 1153055660864077932) (lf 1269907)) (node (lf 1466523) (lf 954842293893496848) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 9297978760649094119464) (lf 15101305045) (lf 15101305045)) (node (lf 66527500640313) (lf 1107986673805738040) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597587) (lf 3211535) (lf 1130538762775740532) (lf 1597587)) (node (lf 128104447385737) (lf 1080971123556745246) (lf 128104447385737) (lf 128104447385737)) (node (lf 56630687899719) (lf 139649654702126) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798663) (lf 9371846808334429126708) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 3260743) (lf 972855590743834638) (lf 13624270987)) (node (lf 11215908652483279650832) (lf 13087211596) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 53331750395921) (lf 16912449656) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574827) (lf 85221278531592) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3422740499) (lf 3391859) (lf 972885277557784644) (lf 3422740499)) (node (lf 12282388631) (lf 7084306408210998558736) (lf 12282388631) (lf 12282388631)) (node (lf 53332287332425) (lf 6420241643651337650206) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329169461) (lf 1130537656821645332) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15100797073) (lf 12214362166) (lf 15100797073) (lf 15100797073)) (node (lf 12953559221) (lf 12214255644) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 1144006672785178664) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675216444) (lf 1107993270875504708) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 828737103596027912) (lf 13221568645)) (node (lf 59926403915789) (lf 94563100811308) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933703852101) (lf 117659958689846) (lf 48933703852101) (lf 48933703852101)) (node (lf 108807751488355205487591464) (lf 8855401025763917086774) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 94567463469188) (lf 3391829) (lf 7969876227838769135638) (lf 94567463469188)) (node (lf 1482805) (lf 123158389522528) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 864783491727163420) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203907735727) (lf 698139315498287116) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 98966046916740) (lf 3539325) (lf 1153055658179723332) (lf 98966046916740)) (node (lf 66524279119913) (lf 7379481334988652527632) (lf 66524279119913) (lf 66524279119913)) (node (lf 761931) (lf 1134993975838081054) (lf 761931) (lf 761931)) (node (lf 69827109511283) (lf 1130511269615927332) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 88255274414891845003001860) (lf 15033172035) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341855) (lf 105563719991326) (lf 8523341855) (lf 8523341855)) (node (lf 17248821469) (lf 8855220876281263800364) (lf 17248821469) (lf 17248821469)) (node (lf 115457101795695841518534718) (lf 134150821412934) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134560903) (lf 3211569) (lf 140746615734280) (lf 10134560903)) (node (lf 7449468971) (lf 1135014320159031342) (lf 7449468971) (lf 7449468971)) (node (lf 118760746287240) (lf 116561655005256) (lf 118760746287240) (lf 118760746287240)) (node (lf 7449976939) (lf 1008916275747618888) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938927759) (lf 3473755) (lf 1044925280483328036) (lf 96217938927759)) (node (lf 134702591025331) (lf 94567664025616) (lf 134702591025331) (lf 134702591025331)) (node (lf 134705007206549) (lf 810743593928343580) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722695761) (lf 1130531059214909452) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10256777044239291965446) (lf 878297594512916496) (lf 1108013059601662032) (lf 10256777044239291965446)) (node (lf 499739) (lf 819734305072136208) (lf 499739) (lf 499739)) (node (lf 2056403) (lf 7084333443002902364200) (lf 2056403) (lf 2056403)) (node (lf 135805189939383) (lf 140748495478820) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11745435783) (lf 107213658325020) (lf 11745435783) (lf 11745435783)) (node (lf 17248559295) (lf 11274911784) (lf 17248559295) (lf 17248559295)) (node (lf 1990891) (lf 954857684640301100) (lf 1990891) (lf 1990891)) (node (lf 141304224555201) (lf 135250333057104) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 1099008061853302892) (lf 286731)) (node (lf 7046897705) (lf 878297595452440606) (lf 7046897705) (lf 7046897705)) (node (lf 97926681079912863791333380) (lf 139649520484396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1080959575597350958) (lf 15906676933) (lf 15906676933))) (node (node (lf 900799099506311300) (lf 3440961) (lf 1071933684510752780) (lf 900799099506311300)) (node (lf 7583834159) (lf 1080973874818842696) (lf 7583834159) (lf 7583834159)) (node (lf 16040681615) (lf 123159664394326) (lf 16040681615) (lf 16040681615)) (node (lf 139104127639725) (lf 1080987063925211232) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5435957261) (lf 3309929) (lf 8560262128882793775160) (lf 5435957261)) (node (lf 65424633258007) (lf 1008885487810871312) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568621101266) (lf 1080981565829988380) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16443662547) (lf 738675560972320788) (lf 16443662547) (lf 16443662547))) (node (node (lf 10478164998020038606868) (lf 11274838056) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9224227824150015983770) (lf 9298167898639304491024) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 900812289551695912) (lf 1826911) (lf 1826911)) (node (lf 13872496543862660726840) (lf 138001863196740) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 5239505895649074839560) (lf 1409359877)) (node (lf 3154485291) (lf 1144021518340046878) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 12080218164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 1135006070465986612) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932939) (lf 3457353) (lf 738671708118220820) (lf 42333143932939)) (node (lf 11216124835161132302352) (lf 139651063988300) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 62128917192721) (lf 783713199668314140) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438291503) (lf 1044920334828765192) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013723795) (lf 3375481) (lf 1098986069003206724) (lf 12013723795)) (node (lf 16577454263) (lf 6641602564839673528336) (lf 16577454263) (lf 16577454263)) (node (lf 12691900403601495457864) (lf 9297933719155262193694) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 134706483601589) (lf 1130504671606538262) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15033680016) (lf 13422362659) (lf 15033680016) (lf 15033680016)) (node (lf 16980091061) (lf 14227767324) (lf 16980091061) (lf 16980091061)) (node (lf 17114587295) (lf 963862687287787560) (lf 17114587295) (lf 17114587295)) (node (lf 141304224719069) (lf 140754334285892) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11074183301) (lf 3522847) (lf 1153022668803866632) (lf 11074183301)) (node (lf 130303739125901) (lf 1080971124496269356) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166948361) (lf 138550679928886) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608430249) (lf 8855337980866691924032) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 25840603766799) (lf 3359063) (lf 8560262110191096102934) (lf 25840603766799)) (node (lf 29140480991253) (lf 1135039060579942512) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 1134999473395925020) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040943791) (lf 1130493675819008012) (lf 16040943791) (lf 16040943791))) (node (node (lf 954862087049461892) (lf 3441023) (lf 17180524614) (lf 954862087049461892)) (node (lf 11511308765289750364200) (lf 783705508053106704) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 680011) (lf 1144001175227400222) (lf 680011) (lf 680011)) (node (lf 66528440148023) (lf 137999715794980) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 125905692598437) (lf 16107724912) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341567) (lf 117658348077086) (lf 17114341567) (lf 17114341567)) (node (lf 942181) (lf 8855247897879028072492) (lf 942181) (lf 942181)) (node (lf 9445881521099734106302) (lf 17181139014) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1237127) (lf 3309875) (lf 140746615816200) (lf 1237127)) (node (lf 11142328850567594852366) (lf 1080962874132160564) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1663051) (lf 13422755912) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1144024264971583560) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480971) (lf 3375457) (lf 1062939679261327396) (lf 10671480971)) (node (lf 103916265447589) (lf 105562780467216) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406036) (lf 95665565057052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510992464) (lf 1130534357749841932) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 100615985488007) (lf 79169938022416) (lf 1108015258624950352) (lf 100615985488007)) (node (lf 417835) (lf 7822320286348798918672) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 783718702192640040) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1112522164304265398) (lf 101165472202808) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15503532167) (lf 109964249595932) (lf 15503532167) (lf 15503532167)) (node (lf 17248559289) (lf 131952670539816) (lf 17248559289) (lf 17248559289)) (node (lf 1876069) (lf 1135001672419475500) (lf 1876069) (lf 1876069)) (node (lf 1157564759124213952) (lf 1130531064315183192) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 1108015258960576620) (lf 1138821)) (node (lf 12416524453) (lf 900827138461597726) (lf 12416524453) (lf 12416524453)) (node (lf 117111478853765) (lf 109962840309806) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 9298167915131978907694) (lf 15369543845) (lf 15369543845))) (node (node (lf 900812294115631236) (lf 3178821) (lf 9076861010750892507148) (lf 900812294115631236)) (node (lf 7583670313) (lf 1144024264971190339) (lf 7583670313) (lf 7583670313)) (node (lf 15973564558) (lf 139652339056726) (lf 15973564558) (lf 15973564558)) (node (lf 139104127590573) (lf 698136016694919176) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731956877) (lf 3309933) (lf 9003083065844430651448) (lf 9731956877)) (node (lf 11437512784544503578646) (lf 6420178585559972954128) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568621101206) (lf 138546787581980) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9224480056519836713138) (lf 1130511268542185492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960965571011592206) (lf 13087637548) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575901) (lf 1134986279257047056) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 8855337967672552390696) (lf 8523604055) (lf 8523604055)) (node (lf 1007731) (lf 1130522266879852612) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2483134469) (lf 3277079) (lf 1152998479547695112) (lf 2483134469)) (node (lf 15772000427) (lf 107213658619944) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 131953475846196) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 8855446060660679245876) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42333143932933) (lf 3457357) (lf 972858889278717972) (lf 42333143932933)) (node (lf 92487031301390908245950482) (lf 1080980471888609364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438002440724053245970) (lf 954849988058529820) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13503584177088541540398) (lf 1071941932593037320) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 29139004465171) (lf 3187075) (lf 8707836088069808390212) (lf 29139004465171)) (node (lf 35737953558581) (lf 7822194185559232315408) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622493385) (lf 7379481342685233922078) (lf 123709622493385) (lf 123709622493385)) (node (lf 134705544077493) (lf 137998776270870) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 303139) (lf 622659) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 983068) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 1008898683561574440) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445872513900345000124) (lf 118757658394694) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1105927) (lf 3260709) (lf 8560172030501967134728) (lf 1105927)) (node (lf 846771849111306380) (lf 1144021519279570988) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57729796874249) (lf 116561118134336) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789159081) (lf 1135017065582264392) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961448981879765196810) (lf 3178841) (lf 828752496758816804) (lf 9961448981879765196810)) (node (lf 64325255864341) (lf 138551552344184) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 819749693805658140) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114718383) (lf 1130511268005314572) (lf 17114718383) (lf 17114718383))) (node (node (lf 47830836371475) (lf 9664225296) (lf 1044953867785797712) (lf 47830836371475)) (node (lf 106115288719529) (lf 7822230214356251344912) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810635) (lf 7379472340983537303592) (lf 1810635) (lf 1810635)) (node (lf 113039213253971786519593046) (lf 1062939682415673380) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 125906229502117) (lf 16912449571) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 138549069316126) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 9371765739143089799212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304359002353) (lf 138003205521488) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 9740205138888510980100) (lf 3359031) (lf 639588118269378572) (lf 9740205138888510980100)) (node (lf 12819226767) (lf 1080963973643788342) (lf 12819226767) (lf 12819226767)) (node (lf 1663115) (lf 14362001484) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 117655797940300) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3490145) (lf 140748494864420) (lf 11745222791)) (node (lf 134702591025301) (lf 117657408552976) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 109956263641116) (lf 1761367) (lf 1761367)) (node (lf 141303419347177) (lf 1130538755796418572) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 819742003734659206) (lf 1008913528579162128) (lf 9076861052532334362712) (lf 819742003734659206)) (node (lf 1548459) (lf 9371846788543219826704) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 810740297004122152) (lf 8389402717) (lf 8389402717)) (node (lf 66528440393817) (lf 1130522266074546232) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 126456052433064) (lf 116561319460892) (lf 126456052433064) (lf 126456052433064)) (node (lf 581699) (lf 95669054717996) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 9372026947921477763116) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 1130538760896692312) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 1099009161364930670) (lf 1204359)) (node (lf 15637881001) (lf 954870333990141982) (lf 15637881001) (lf 15637881001)) (node (lf 954873085387358340) (lf 123156980039726) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986815079) (lf 900818886621462580) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 3342661) (lf 828740402130911246) (lf 9597722763)) (node (lf 4362412049) (lf 117653516156995) (lf 4362412049) (lf 4362412049)) (node (lf 53331750395977) (lf 139653010145376) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135039063399415980) (lf 828747552714588168) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1204243) (lf 3309935) (lf 972885277557702724) (lf 1204243)) (node (lf 135802505339063) (lf 711647914015047696) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882133) (lf 7084306415907579953182) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727597867093) (lf 1130522263658627092) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14966579351) (lf 12080021539) (lf 14966579351) (lf 14966579351)) (node (lf 8389107765) (lf 11274616860) (lf 8389107765) (lf 8389107765)) (node (lf 1843423) (lf 954855485617045544) (lf 1843423) (lf 1843423)) (node (lf 2056435) (lf 1130533261996294212) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3440925) (lf 6789140484234552836104) (lf 4630814725)) (node (lf 1417261) (lf 878297596391964716) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 105565330604086) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205487820872) (lf 8855337975369133785142) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 95117487743109) (lf 3211601) (lf 9003056024455457079316) (lf 95117487743109)) (node (lf 12282388627) (lf 1080981565829988419) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 1144001175226662940) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735783) (lf 1107970729612066824) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801187861) (lf 3416479) (lf 9003074065242245660740) (lf 46732801187861)) (node (lf 66524816023607) (lf 9371720687753653223440) (lf 66524816023607) (lf 66524816023607)) (node (lf 123159866687688) (lf 9371729702649489375262) (lf 123159866687688) (lf 123159866687688)) (node (lf 1103514964915290292) (lf 1107970730551590934) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29140078370853) (lf 14362001443) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309023) (lf 94568603549726) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401323098192) (lf 9372080988917983051816) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14093884496544902529118) (lf 129752774836294) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1543626759) (lf 3391789) (lf 972852292208869384) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 900827139535339566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 12885884992) (lf 119310502109321) (lf 119310502109321)) (node (lf 1049465172316979368) (lf 954873080219074632) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731956875) (lf 3342681) (lf 882795691616272420) (lf 9731956875)) (node (lf 93091568007182266614972436) (lf 1144052856904466556) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134704738771141) (lf 1080958476085461020) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584211053) (lf 137998105182220) (lf 7584211053) (lf 7584211053))) (node (node (lf 10256632915856606773254) (lf 711647910458277904) (lf 1108004263508508752) (lf 10256632915856606773254)) (node (lf 105565532897448) (lf 7379517363785671557136) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827019) (lf 8264916056523206393896) (lf 1827019) (lf 1827019)) (node (lf 135805995245751) (lf 1098968479434702884) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1026915284316102788) (lf 17046683715) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1581121) (lf 98967321215016) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 8855337969871575646252) (lf 1876163) (lf 1876163)) (node (lf 141304358904001) (lf 138004547862608) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 9740205152083120300036) (lf 3309881) (lf 882782497476739084) (lf 9740205152083120300036)) (node (lf 3154485289) (lf 107215269232704) (lf 3154485289) (lf 3154485289)) (node (lf 59928820162573) (lf 16912449612) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 8855401042256591503444) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9346855575561) (lf 3195235) (lf 882806687403638840) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 138548129792016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 116553870311452) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753663541484) (lf 1130493675953225742) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 963870386419851398) (lf 1134986279256612880) (lf 9076861061328427384936) (lf 963870386419851398)) (node (lf 1564843) (lf 79172890886160) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 9371756729744811786280) (lf 6241820701) (lf 6241820701)) (node (lf 66528440164409) (lf 1130533261190987832) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1384489) (lf 8053612572) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 109962706092076) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 819750794793762862) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 1130533264412213352) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p41978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207c44488ab25154c1e16b8140a60b410c875805d04f64274082807d103e2224455930309ee13ec87a876d0f9243da981c3f708554c063b586cd0bd9145e07e8105253a427228ac5150aba145a97fc4b90a254bf638686130bd94bee2648410a5df0fd403184370a024bac9778164a5f3184c26f927491270ff444952f7806601ea97ac04925394bce018802d20f54bc61fb842f02c24bbe96788a6a5db13f463452eb8c4e140421752e9a58a0174973c90f25cb01ec971c8ed10394b860338092a5bf010408a92aea5bb181c32f52db80be026c0095263836e498a96cc739057a1a7a96bc7ad0d314b560be817b003203a40474829925620a2969c019002a05da968c01502f14b3e48e8836a59b08a4965c463012d0c160e8814506030c141ba8300a593060c3ca8593078e1f0c8c88198a3e3169428747438b561b143e6473d87b247c20bfc5590aa60f543e8417b82fe007c0bd46a3868630e41a48c2a828f04a40a3469f8e86177439e45db8d46176c34f4861924a2182963c49b0926029c07d52c58c42191226bc4d70add4b0e386873aa5831c34309873aa57f05a4097830306b50c7e18f831b071d4af605a908ca5772f1c5e1833717894ae60948178a56f17642ed86d89a0702d468152b5911224420e2c1b7006e091c0e252b38e1a4a8a958c09f01f54abe04f80c28ee31e743cd87ee8edb1db42f18770a55b18cc0fe52ab879647da954c953110f0dc444a8886a54f253c43dc93310f54a963a7874b18a14a8e31787c90ed54a8612c8261046a030294fc76b0ed20cc4288529d813e030294dc18901814a6625d8716a52f051c277529585ca051a949c23500514a463e486d8a51f4a2c946d27f00f94a0602e9280a5170fdc216528985720e3a943c6310bd92d6e10e863100d207e25abd28716b61c7c5ab52878e421c945c4528580f2214e42992839272205a485c90b10d324ac434528187ee10b403c927f914224dc40a527d88ae10f4754527b9f0a0b4c7934d798e3e35e293cc4cf1282232649988c8a4ef1b5c07d8494a4eb0ff422f8047084524f622e8658926318a432d4809927a202447885b89017202c49847a58aee1e92939c3f5081d49c61fb8428a4df24dc450526d836e0712935c63715e149a6033808e8f4b1e4c3d2470f8f3e1c3a933c3f50bea11242075265a3da2152387c70f0add498e16985f70076071a930c5f5089a191292fc233014a03ea92ec7350f6d496e0948148819316bc1ed87d2818b031400b80c8a4b31e742d387650fa1495e398872b0bd949563ca874b0f7d494e1d186870f511ee647b88f91121151e3ce83cf0b421f843e8862f075616243dc866b02a112362d09252890f121c2a3848ca4a71e743f09251879e1f4a927c50523ba212a926c1810b72132c0c7524b88ea1e842d586cb0fa60dfc33a41518f361edc3dc870d0c1a17b20a5c14b00320542924c0450c2a0bd411181e0812f025c00a8094a48f019c04a524580a2107a3fdc0130ff61fe2921c5bb0f8a49064a488eea47f0f643ea523d8c12107232ec60b0436197291dc321043e07ea91cc6e30c3a191a91bc5f7038920c61ea87ce9007200c41852358eca1fc2919c62d03f548c61989216a45f0b041c7522d833a48b407d5167a2ce4414883877b2215459e91791570efe459a917c7870efa457a916c02302f148ae094817c8fab1e743ea5229923a21f2913c3fd00a600a2912c4c30a5d488e1198256923324dc48c5221a432242290fc61700a6108290ec8ed1139486e0ce8177004603ea90cc93910a5485e386876e90b7013c17c814c900f201c42d5215831202a28efc0b3016a337a423d1df108d484e0e68028a403480442352118d4a09f2409c847102623bc2dd520f8c221a72906c79d03fa18c431987d4a41718cc0fd5209825e05da903c12902ed481636b920381f209f2900c94b11dd47fe0e68256a3fb0e3c389876ea3f71b5c8fcc0f923ef08cc13e51f583522e728f9d1e10b7547c63ce85ab0dae1f4a8f7c89b23db24ac411482f923a20ba48ac92b122947ae3868738a3d31e6c3dc51e7927222628f2c8ef119f252c46751e3907a23c242fc93f10bd47868cb88f0a3bf252c49d48d591f223528eec80b11a5476e44e88ed10b147661d491c0a3af14bc44c893911b147564398933107d474e11991b88f9f1e743e751d1913224e448451cf8e420e7c3d351cd90e624cc4a051cb8c561962331c5d90ed5198633085d90cc5472612b838f037a0acc16d51c7901e25128e2c0ab0cee4702491c62f0ed520364068922a35b0e848d651c3929224ea8dfc39d237d4706119825ca33f1e4c8cf51bf8f26161439087a6a37b46941f151bb911a20f649f883ca373072c1d6825690e324fc43851b787fe10042b751b58a3e12d426851b3896a14128d8c2e3235146be09a871909dd46b62c286810f5146ae15c91a984660eb41c751a7830216140c751a5a32e22328d1c74f23430ad418a519f8b0a1e9a47ec6070cb1224e30984229023204444947f78fee23f42eb519d87b20f2c3f648639296218a8cdc1290051466625c84eea32f24fc49e51959116464e4a58846a3232544426c8f9109925264a58948a31f02ac12e518d875a0962421c9491296222a407c80f1085423e84686df211d16fe0c08579072e063a2dec5bf0a8616f28c5c4750925) (q (ReplayFast.packedGroup 6 0x149a090eb09fa059441b891d114e10bc312810521e209ec84e536384c6207c4448921020a427413d90f10cce1b7c31286b2a6bf1894945534b8092145a8cec05d07ee03f4082810b213a41ec04f919d21d610ac3298657266e4384019807b102e24e444c8411099242bc992c049018110ae875805d0c5601c421590e108ce00cc32c807b0c0e205c879893911324c3a215d0eb013e0fdc31583fd0c12013432c80292616047c0fe92b1060e0cc40c990c502be13f441c9325085546769a590f70ca6195c99b90e12682467299bc3fd266d4d2e9a0935f0c124d2a9afd3410c5624f49a5d0e121ee46762e4805d07ee01ec40b881f1272222444c88ab082210ac26184f70a751ac687686b1269607fc2f7862d03f6196c32f8307233a43d410690d7247643149af90e10bf64d869a990eea6bf1174875825521c94676316934b03fe46729aec5ff21e54d6e02e928aa6b3017499a432f8e220e3a194c329065e0e3a9a7c5cd25014d2e9a590e48ba31744879534b80ba1734947481b903601f22e8c70d0ba2173440f8889115610bc27b84fd26951ec627b853c8d6343b43d886b084ab189c12a533d8c0a07fc9ab5339902e01da8ced19d03f54c4e304865ea33b0c8c10690d6923f1acc476891e8f63439410690d703fe1ec212ac05d07ee13f412a842e8f6301741fb862d247607ec8628307064643d4975850104ab22844538937123a205441b8077000a059203fc7b126261eb412a824f25b246741c7407d80fa000403f532da1ae087c980c32303f51ca61fa803308211ac6876862d0d621814394935921ad1ca6876862d21ca0174358860500e21ca4875807d103e2224455892903f607f498593530cb124a699a90f507ee4cb2394d0ed0c5a1ac499e90e500ba0fdc302934100f2205c40f881d127222244768899125222ac435935b060e07f49a9893d21c210442618729269d1ec698987ad046646e434f472984c60c1c7a78f4d0f6243cc394933921ed1ca62f387050d3a1a6411f87a3054e0cdc39447b18e1a4c043b7873908020ffc28487b10add4d6e872805d268201e440e88ed10fe4cf49a38c4ca6031c349aa876f0ed64c0428483d90fa54d1e316860506a24d5c0f29346a6630ff4998533da1ca4cf486b86050c5a4d6610f9357a6a6196a99ec05d267a43ac9a08079103a23b4435887f103e22244558817127222641fb86050c5a0d2c183833f03fa098c15382af047e1b6c34e85e70cd643c4312842f21ee1d3c99c90f4869718b49a083f70c0a4d4c49e90e10822130c1a590f50ef243cc87b87ad246b4c4434c434b8c5a4d4c9a0805d07ee0d2c1fb8605127a438420884c3066a43dc99c93550bce1c4c879869d0d321c941d882fd18510d2e9a086050c5a24f48708411098643dc9aa90f30e4a0d2c1ef85c9246a14ea9aac70d0f5a1ce29a9c6f721ed4d2e3b7833121894d2641e8848a66708ec1c75283a5062262946c033261d1ac687790ed21ca4a34876805d268201e4358862d103e222445583f72666431497590f52692189487890f70f921bd49a981e50cb617749a5535387ee1b642f3934b885613dc3b45349a69243b2998c05126614cce02e934100f2207c444892126864d3a982c5d70dea4cca358d34b00ba4d0403c881f1112248445583f700e24c1486292eb0d6243d2982c81d11da21ac40f8889124222ac40b893911324c1486b93518c5a48ea982c3f7066a4d0c87a86270ef210bc87990f709ee1d3c31681fb0c0e4c141ef83450b9205f4094812f188230a432b82fb075e1fca982c62d03fa098c15782a70db61a0c32c9305081e43829a5d34126964d3e87a862725014d3626184e1082243829a5c05d268201e440e88ed10fe207c444892111561ac4183832321ae0d441ef93490c4a43c487b85c90f921bd43f85349a6824a029a3cc6f1846195c9a2c28f19411ac631683f703fa098c87b86b10c4a43c43e4876d09ee10aa358c3f7085e13dc3b687bd0f9243c433386df0d614d0e31683310a1a07f43b682630f7a43dc3e490f10cce1b7c31286b0a68300ac019802f215e438427083fd0c124cc622e8422a51b439402e90eb26624cf486b862d043e07ec191928ca67f1bd487b533d80ba0fdc3bf878500fa43dc87a90f3103e18ac386888911564ce4996c331265a431299cc3f70ede4a8c27b90f10c4a10ba946d0f5251a4cd2998d33121dd4cce33390f0a663439402e90eb00fa207c44488ab266a43d440e88ed10d618b40389331213a4cbc862833103fa098c13d90f126661b7c08b82ab048a41ea998d0e500ba43ac03e881f111222ac99a90f5102e24e444c862d07ee01c40659331218a0cc40fd81fd26164ccc08e933921c200cc20884c9098642bc99dc04924b54ce61fe8609266f0134210533587ee189c27d842ea66718b419881fb03fa4c2c5b95331a1ca0174875807d103e2224455932f87ee4cb627e842aa6574c2403d5329802a007c2708148a64f485c8795325911222aa991c5c921ed4c8631787c925464c7e2f386d8a63b17c4322531ba62a191298cc645262f4a2c98ad26f120d4c4e3d6869b2623179c39c530f87ea17fc2638410a61707940ff846708da4c16821843108ba4394982930b21e14c364508937102a4c32985d0e500ba4c2c986c07b00fa4bce015851725e54c2e312805d2613) (ReplayFast.packedGroup 6 0x137c857830121e60b5c40dc77918710256876862d000a10c428683310ede07ec2ee81ff0442196482184392682438404a87b180ea207c444892126864d8228bd0ed0c5a435c00284310a2e0884989865f03f24b74870860504e243cc87787b100860104857830120f6096c16b8481048a37323d8c0050862024a28bd0c521da18b486b80050862410c21c9341041a43841fe8609127a1b6c04a8075102e207440a893911da24dc416886b10660bc42119331009a41ec28b830703fa098c9a991d70555145e86290af0242001421887b102c90bc626184e109be42bc8798121260d0256085933720f50016002806901290b9628b927521c10256876809500090b7e2cf85ca84ab1c343b442158c12181c9b190e0812b410c03790c5103643ac036909d012a087c31690e500ae041427e8f4f1e9a0b7c10a8003215e09541ae835f03ee0b9417883cb04c60e3c13990f126ae4d7a12ac3070646095487a481b812a4d04036909d00de431410f862d21ca015c08282df87ee3d3c7a68077103e222445592eb26be43d4878832306ba0d7c0fb83a7079609cc1c782e5057a42bc3b784f7042b00bc10a409580d2410c036909d020a4394821809521d601bc86284fd21ae005400f82df006600bc87090af0292130c27490f30f0a14bc46d891d041a206a16fd0e520860254875806f218a13f402b821585be01da04ac06f00da42748628057002a007c04a810526820fdc03b88171272226410a814890bb181433586f10d39085628b934c812b01b484e934100ae02540828076812b18b41fb8057102e207c40a8939111224dc44c87f9115620cc97590f5042a117487082df09ee025426184110eb3173494542df903e22244559302842b42bc090806d213a18b402b89af0152004c96e870d03d6079c3b78c1709ee03440b04095a15e025487985ff099a104204ac6070e1a1cfc39c876f05720ebc17d40118086023a002c011000a410c876809526a2001482190ed0022025407e92cd0429025687280fd21ae0b7c8628221012a02342318461008643ac8708759215d0b7e1fb80fd00c6088404a808d10ba118c230804321d6438485784fd05bd1d661fb862d03f60c1c19890f50c4e13ec3bf875890bb0c1c91942df85be247c2f785fb265a43ba41cc4e30a8113d6021808c89e313c42aa84f48eb3132401e852f11b2237449c88ed113224b420885cf0eb10b7e09084c902ca14bc41c888911bd02a685790d721e60c0416b8c2c802343b4002904301524d44876800520864394054801108c6085687290eb218a13f403190ed000a410c114833507ee18b40fd8307064643d428a92eb17d6324c45382150eee247442e90f3106e24940b28875024e048416f90af05ee30ca008c2290021475e12290ee90470ff421140118cc20fdc316923b03f6197c96e90c5060e0c8c2f7860521e6018c87a90ef0e0e189c28092eb1146229c49c891d11fe20dc0b28011260a43da054c0a90bde0884411846121c217ec8eb90eea6af035441488a4a65b1dfc87b90f50dee4d9a8ebc62d26ad208e316865e8153435c872932d23ae431411080a910454d9e315865a8153118c87590e51e9a18b40fd81f9066243d43bf84fb15fa021c64989d502da00a406e823901524d2e2b2855f0a1d208e411907aa3af43941108063265a41ec86b83f70c5a4c4c0fd81f921c20c1c411846321d613f448f90af00860234872931308c643ac27e862d02a6435c875907b21c200e41e881192696324c4ea85150ebe4d7430390f3098e475c987535d8cb617b411d86bd04f94d2e870907b0f0a43cc87b86070cb61bd437b827d21de08cc24082451801208e98990e1007218b40fc826307ee198432f86db0c0a43bc240840f113a226c476892b10d6208c12282ab01760ab404d8349213a04645b9532da65a07fc9a3c0410236023299fc0410236023a99ed33f21e14c4e316822108c24c4a996c2212617046c572491f807a1324090841102ca225c358c9371065001687680050d6117462b2850e8a2f1384271935d21c10016872800503fe017410682a3020a435c84e862d03f60c8c48f90f488570bc4172838e800b439400285ef00e2042c83d930b0856435c316821f0a2d10ae07e800521ca041484e810b20f64c2c87585ef0b9e173403885d121ea18ac21585178cbe119c02685168ba3017499a84fb0efe22a445088ed126e24b440a875900f60c1c186802f218a42bc0ce9206885718b4875805d0bde10ac32b933721c200cc2ff85d100f54c2e02e85cd26824caa979c6670d11467617b814a9253182432d407382420592002c62d000a07fc0fd8073041a0a8c08290d7213a0c8c87a90e5123f18b40ff81f904f643c43118263267a0d2c87788a90cce247a002d0e5000a43d402e810b20f60d2c4508937102a467443fc05d00f50d2e313928a800b4394979862b265a0174085907b020a427400286050c5601c41a590eb00f6205c40f893911122264455934b125243840fd81fd26164cda1a5c05d00f601741fb862b103e2224455834b03fa09ec878862508590d2e40e88ed10fe207c44488ab102e24e444c830706964d1a8cec02f23394d962d2856ea6c713348794005800a43929a5c03307ea042c83d8411099246769a590ae800b43bc31583f700ba46740fc81fb060e0cc4862936300f6))) (q (ReplayFast.packedGroup 6 0x43cc97c90e104e2431409092ef060e1a9e1f7835e84e3001446d821d00d2248487a877521e63d3c7a6832103ea07ec1ae835f0c620e9c17383cb071e09c410a40cd91b60874034892121ea001431083f70dba4314090850125d6228c45488a7127223b448e88ff121e24b441b8165060e07d40fd863121e21a9c87890f50ea6033464946dd91b60874034892121ea001431083f7064207d40fd863121e21b7427b850b085e48fc45188a9127223b447f890f125a1d4c353d0f30be61c1c31f87570d4e27442eb475391b6001431083f725f227446268ca921c21d4c2fa85d70d4e18fa36ec26311b605ec0be81930032023407e80e7213a4d7c452882901b103362d3923e8133439404c90eb000a435c3c38441215e18841fb88db00d2033487a86330dba431427e842f1152228445388ed126e247448788d7106e14bc03984c9060e43840fd92ad07fa07fc91d46dda15e435c06690f50c66236c03480050f0e110431083f708224c1c0ff815f21c20ff4616923a82bf00f493091d125f5033600287870882236c27d9335114224dc46b852f0986132c26490f321c202a630983fd008e109204cc099215e435c46d800521ca10dc87092f921e60b5c180800521ae236c872843721c24be487987831871026685788db0132431405490e100ce435c87280cd0822057c87a442d8dba43ba208c3312415057e85790d701524384066800521ae1df41078bf0819b00142fa862107ee07fc06690f50efa4cc2066c1ff0a1a0cc431984108153236c97c845f0151026687288db00d20264857812121ae236c002820f17ca117c87085f5007a1fe487a863303f60c1c002820f085a247441b816509ee057c0fc898d07ee236c993909d12222224402801325b60334985907a92230014455891126be4c8c9625327800a188413d90f10dc64bc698b86428133026487249afa62a190a04cc1ff215e048486b80050c42236c04c909d135e117c04590e1007a1fe487a932d0c66104427b853525e2064c0d74411807a00142fa862107ee4c1432289091272226420884cd264d4cb68578121000a18841fb830703da0794216891d106e05940af84f7265a0334067928b13321fec451532da1ae2ba41358afd26474cb487849afa15e0484002862107ee236c4d7933f20f600d496d9323100a2224455853f09ee10ba04cc00503fe42bc09090d70c420fdc46d811926a6117c87085f5007a02643fc90f50c664ab413d90f10dc6190c4848907127224dc44c88a1082210bc26684f7264d1fe618692ee813300142fa81ff0c420fdc18381e5085a247441b815f032603ec04c928b114622a449c88ed0ff2243c009864313320a444aa442d800a18841fb88a708594d4e00290af0242435c46d8f4f011e02a400b804721c217d49a98c41061a43d4319870d255a31bc3b5876f04f609dc19f85a721e21f4c62986e30fbe31b29a9caf103fe0c1c0f28c1701f60a440c9864302be1ac4483534d8aca14629a1c323268318cc0fb48c7927e231a97dc3f50bea4bea919c3f72465139698f876889af139426b52d780a2001432285ef0be643cc27484248ccb00141fa85f5081e175c32186650db619e4877860d25ad4cf61fa8410a66330b4962532d800a1e0c87990f70e1a4c363e4876881ff03fc03c530780de0cc49565305800a1e0c99353018c1a4d5295ac621251548ee002926124764382921c5f30f024b1291dc0052472191487885f30d9e4bf4879523389fa10ba469c5030aa2234c49988e4a3af00143c190f321ee138c2e4853aa1db17d430e86e30c85410e2f98775258938b63109316985b241c49b88a108592486319930091b74394821805d000a111431083f711b610b248fd1d12589246e33592d6922f207c95a864291bf4ad440f48dd8dae48fa46dc005088a084498644d58dd2190a24dc81500e9125e26a856e8843164c92140958a4e3222002c095000a01a48214005812a005401090e5000a10c4876843921c218242104215892e157c24d4095a1ca085404a489d808e024a416c0d5104b24dc41246899256246a10ac3f7000a10c4876882d04521ec404990af008e0104870907b0c5a001421890ed0cc21b6c32f85ef0c0a43bc1228481042a227447689170d12199c99e482da1da18b4416904291b3064c0d6488187fa1082416c0050872438487684310c12087c32f481d87be06c204ac09521c91ec602180928827182444042158c1243842f78215007a104a28bc0470232023a178c047011d0256002843121da18b417890eb012a01740309043213a08840fc80eb012d0bc600290ed088610d4821931321c1025686b8005086243b404a909d05e2145c87a881d0c12181c30290e121e643bc21c8779208608849708043008242bc180907b05ae12047164517a1da18b400284310a1a0cc40fd876f03fe08842ee90430cb24d0408287b085e3431404a90ed0c5a435c002843105e2410c11093130cbe4b74870860521e643bc0498043008242bc180907b05ae120461742f1a13a43b486b8005086210e49a0820d020a438403a83fd102e24e441682f12479025687680050862145c04a90f5103a182487084392086088408c9246903b43b431680050862197c110904308722074870488189c24cc240ec0050862207443ad0f70b921502419c94b11020dc240ed0d709c2) (q (ReplayFast.packedGroup 6 0x23e61fe92fc91ef0fdc97546a387be1a8a476c12b252923ae0db923691d31e4c92945478f364972246c5470919239e2cb925491cb182449e48e3a3ea2ea20c7c181031d06560c181948337060c0cd47ab8f261eaa0e1c1b7038507260db81c8838306dc0e041c7836e071a0c8c1810321062e0c0818a831b06040c6440b87ea102a206c3f5081906660c18198832f060c0cb442f87ee10ba3e0c7950f811f1e3ca87c68f871e543e147bf8f2a1efa470c793235922563c991ce8f4f1e4c3d347a98f261ea23e2c7950f891fe622687f8909f22544274845912a2112441c8f9110522e647c88f6911323e445c48059112201240fc889103d20064768800915323b445448b7924a22da457c925115d20ae492882a915b24cc4564873926621ca385c93f0e1521be49f886e90db24fc43648b3927e22ca334c94b0cd122164a5888490ef252c43b48c1925623023ffc9390ffd12de49b84b68feb24dc3fa470b924e1c2a334c9130cd1175e48285d691bb240c2eb48d79202175a2a8c8eb0aa1230e47285509133239c2a8488591c21542441c8e90aa121be4718550896f230c25b4371910a0dc2436c88306e10ade43782b68fff21b415b40138ffe004a3fec7fd00251fd63fa8012900320040094805900a004a43ec06126bd20de22193588fa71e7c94c41c58bfa07123a1c79d0e851f4610492628f9b0ff492247bb8f3a49423dbc3fd24791976316865c8267061c09947178f3e1c5a3dac79d0f991ece3ce87d08d4f1e743e9441f87fa107a212c3fd084919d63d086748a2f1e6c3db44298f361ed2211c79b0f65068e0c281a2883b1e6c3dd4411874a467a207c3fd08390d46037841084c316ac46e40cd80de4d42064c3d524b101fe3ce80c880170ff490f4005906e002c0ff8005041e43dc86b83210d4d01ce01485e503f1002e872807300c2427446d883700ce09841a8800b011a037c07581f903ea17940b680288017001403f843121ca0fdc310826109ee10a445488ed121e01cc46d883700ce0d4420890f5208643cc4518939113223fc000800b0c6a011c02090e108ca41ec2fa840f0a661204066435180fe10c487283f7000a188413084f7085222a4476890f106e236c10e90d706a2229c323931d247217bc2f986db21de43c4879891b21ed0986872807300c2427446d883700ce098408c819d10fa0232130c07f21ca01cc030909d11b620dc033808b04c10d36183834c84c3067491681e502f501fe872807300c2427446d883700ce01fc1a890d7043a0c84923809301d24b4a03fc2610b4a13dc872807300c2427446d883700ce001421190eb00fe229c21b851721c1229e31083f7263610a2211c4f711b620dc872807300c24274002862107ee146c2208429115223b448792c524c248e42f790e121e20ff4023827b08464c1c450c4b90a1d0986872807300c2427446d883700ce0984923809301d221f600c817884c320dc872807311b6019c030909d25aa079408c88db106e43940398061213a019c916415f889a057a12dc25b06ee098243ac557093120de862807300c643923fcc03d25f50d46002878706a243aa3abc04708c91d4e30793368e0b0f448d546dd82320852332c21d00d22d6c318827304f21992297c1290a5d09c6163814c80ff236c00285f30bea43cc97c90e080e7236c002807f00e643ac3c3877b21ae0fac87a407380e643940028271086210dc87084e110e90fae034821d12410b963e4876c84e3236c039807f00864394002806904e2431417290d7043a24843d890f508be1dd487090f309c60bdc1ae814d060e047c97742e580e60b9403f800521ca18843c1877d21e643d487b84e307d622a4476890f260243bc26ac20f09a90fae002862107ee10bc27b91d684e301fc002827121ae0d463be90f50c661434198930480ff001487283eb21d6110446d8073008601a403f90d7043a248487a84fb266a324c4508515126e496c46b922480ff0fac002863521ca43ac2208c6f08ca2754039862107ee01fc86284fd085e22a4476890f041e4b5a03fc3eb000a18d487290eb088231bc232807302521b7445488ed121e00142208c6f0c42236c7a78f4d041e0d445f89243263a191c2f7808b21e643bc36d8afd09d243dc148807f18451b7646d8069000a110431083f7085e4cd427b90f50a5f0cc40be43eb91b601cc87283eb0862001421b90e109c249d4307854121de001431a86e91942172438143eb85ca236c002862107ee01a429790d7043a248436e90f5218a4bac45488ed121e18fc46d821d17e201a40028f4f1e9a0a2c37182a1184643c487b8c5f0c6209e413983eb0ccb07ec18cc319071d0d460348c6f0c420fdc1078bf10c8a022c483890d15fa24dc48e88a110fa10bc27b817d060e07941a8828d184514be17280050c420fdc107933085cb236c00285ef0bea0b92216c62f2619033687b90ef0cca18343d687050e710266023845f25c101ce04c90af000a439446d8069043a248487a80cd21d6110427d877b266a22844538937123a235c41b852f0986132c26490f321c2184c2168307064201cc862442d91b60874034800503f6178c31890f121ee1ce41af87e50f5a10b465040cd91b6026410e806921ca00140668431086e024c02390e0819b236c04c821d00d2248487a90af000a4394066877521ee) (ReplayFast.packedGroup 6 0x406480a80692626088423091410f624b7487d90c106020b4c6ba843322a94b6e01b824124d948de01e82d3038d19060a6806925fa45fc10786410862117c8aa916f22821884376891f0bea425c9778041246e018485690f9a4ce4b6c0464641a5f6086487d864105a643040a682d5230a4be48a0806900224bf48bf820f25ae45bc22486471212479c49990f88c834bf48bf92fb043243ec2fb864125d64302320d2fb043243ec97e917f041e17dc3e89219121245bc3768641260b18848aa52fba5f601a43d890c1260a0b5c169918521f60114985c61503c14c1603492fd22fe083c0498047008a450498290faa5fb4bec034814d20324054231822108c218b43d890fb25ba4304100918505b235ea97dc14d25fa4bec8bf8463044218b496e52fb829a4bf497c9141058e01a410785f5260a43ec022821925f54c162fa803f038e486496b89090c8e11248b752fd858e0cd48c292fd21f60c0430092eba2aa01a487d8201260a08848bf92eb087a45ba975c621258a2424483921924de4baa910c03f086e071c91092c4a60b053402187b1011a118c8aa92ef22fd4bf68c2806920324054022821908c245fc10785f325f74554046809325df18840a6843108be4b148b79141120e247c9379097022a42b4030928aa57f0aac48586469abb0eb48e0414d9aba43ec10c814d1aba43ec929c0450ccb01a40494461844e011403492d4829b4554230814d011602046ae90fb008a406480a92d508c911860a6808b0862357487d804501fa406480a861708c207840ef917f22de0eb4376862125de42b4030928b1152243c08d92bf212e083c04d911324a619948c152ef8232053295fcd5d21f645dc47f8647230a1e1c9249112a533486448486429abb357486990f3037a05348bb811b212e096c120929901162f6a94cd097048206f412d9298a3df12e49b24d5d829a046c0de9177212e096c1209299212e09040de825b02a647bc0a6917708c2022c8aa851522fe13f41028d5ca53345bc5ff843b22a947be8a0803f0c06053407e91770232046c856916f212e111c120847d013647ba87cc11b212d41ee01f860325d20b4c178c89f100e071a0a6d17705e2455494c92bf21f605340158047008601048a090c1212e10d4264824121f105368bb82f122aa4afc0a6907b22fd4ba6264933ca0f7019c110808c829b43ec94c8621088217dc83d92e922261e1c3228909120e479c90c926f0fa24304094827122824bac16382d5029a13a48c252eb838e0004945507b8056011c02180412282430484b84c9048241ea974c21d23554afe1788045043246aa94cc1ff21e643ec02291aaa1e70814100917f019a444a83dc205089a43e2178d15505e245dc28a916f21a642b408490f285e30bc484b804100ca0234869917703fe086487d907b08620874110911322fe1e1c2fb915500c613f4310842f262a4b1283dc2f1212e01945bdc041011d2cae314907a85e345dc95f90ad165601945bd82f122812dee04b806501562dec94c824125b7086487d5299811e2ffc022825aa1f3180c93691db26792dee223916e965745548bb90d3257e42b494c92db0862018c27e851516562dec8bf862121f24c542174b7b88c245048b7847d16f543e6032820f040a444c87d891d2492460c8c286e30f0243e294cd29925b7043c8b752d78dda45ba94cc0ab04324a6296ac62d0c1607ec0fc81e10e0a077a95fc10121a645dc8aa851521e54a7e30b81e0a53343ec12d824115cd4a561408ae6a4eb01140465267807e17dc3218909243249b411f92de84e300fc99e81c7098609c248fc5f5123e24ca857c621087a4a2c9378907215d498e13d894b8c6207f248ec27b123913764a58932892f137424b523380c648ca5adc47d16b624ca92ec24f0cde028292ac3c907e122fe01c847d0eb122f62dc886f11e11d6625888bf117a479c9378758a4a7018443e826b26ad494615c82faa49b18cc0fc524785821f4a922c6f30429490e11d85ec81b315742b2849881af036400380d6a47f1bd432d523d8ac615b424a523b89d2109291bc6210bea4c62916c5ad0345489633980a1814208f290fc7f923a218fa90dcca10a4632428f7c0bb23de49ca905c19323eb16c40d851d78c521814378865a8c93192425851cf87aa0e3a8d6c5b1035d46ae033808ca33f244c16f50f98be618fa87bc60f084943d6442883aa1e713f457b50f18a462bda4d7d28b0dc226ba877c66b11f143ae0a18132a1cb17cc3c18644926700e449950e38e1a10b22ffc5ff267942be8578642a1c316b41e981a2a1bf48a400947fd8ffa035286bc6c90429431615c82fca15f17bc440509da5164c54323507b8dea1962821c62b04a91ff641487fc8c93230444d46478c9217343234f4f81361fea449c4e911253d362d781a2985b3d247a5856e8eb31d649394b5b9136230437684b0931b36546c784a51b2d252e8e88936925b24b4873844921bd24fe49b85f5007a24248f3933c927b148c634493988ee126249bc5f50c8524ce23e9266925b10f421990e29257183c44049278dda1bac87c49258aba159424a491d8c6207e2489c553122520be41780129227155c24a491182524afa486c57924992416319929e9207111497444d58be21352272c62f09c9227622e889c920301ac90d452f80de14ba47fc4412485)))) (q (q (ReplayFast.packedGroup 6 0x439406b4917813241d48bf84450c424c2448b491d80da498a48bc5d3013201ec83a4825813241d48bf9155088a188402e8031104923b6018810b250a1ffa434c00304e60032412c5d326551ade314923e8bff13342ff45d3801a000c1f4c1ff04e701b448e40d7a30a0be4274814a801b026483a90ad00b2000c08286b7104a45fc2e9911301ae087c8099185001a430413990fb0c1624c2139c2030c020b64434400d904a45fc2e99113013241d400690fb040609ca006c04f001909ce412917f0ba6444c10f80d70d6e026483a90ad020a0164139885925c601e4218866084e7000c35b882522fe174c8899013230a180406b926d25b6425c024882522fe174c889821f0d6e000c80c901517de0a1414d8bdd17c609e413983e911da0e3a2e9c82522fe1adc04c9075215a0414001863100b2083487990fb00624b2c40b91e72432003c8c2891721a6405c2e99141058e0b4c30190c1135e052a48bc82522fe026483a820d21e643ec01890ad00b2041496588172432003c8c2860723ce1adc00186310ba60b1c16990c1025219642188917212e096c120811d15cd245e48b8049228209c63018270a1e720948bf86b70006182c10d8930a02f026483a820d0c12041402c80310ba60b4c96582d5218220548c2841309d201449379177104610c49979154a027181c10f8930935f026483a80330986138c879933c92331c441624917809213a40a745d3813241d41068031020a016403a88172432003c8c2881524de071c2e688fd013241d402c84310ba523fe0fc870503f52096412809920ea084435b92d717dd224e037832103f521a60e3885925c601d242fc04f0c2a0be40f04825904a4552416c04d083d209604c9075088a18848568059020a4c240ff809900fa41d23ffc5f725b51b8630b805308491ade85680030d6e45fc37a91888d6f026483a81050422026483a805922aa1114310928e8d6b22341f1449b8c42111401885f70b9d0c2611e838e829b19cc11e410d8bee1874371929925b503fe016805901fd000e24d8309212e460c001917f0c3a053404c907522de04348aa4665821601f22e9d28b22a9173e48b80788937000c8bf8099093641d2184c00322fe026483a83090937115c8b742f180924cec0a384c3058e0bc499e43098612455222fc90f25c601f2184d183000645fc30e814d013241d402e845f01fa4a040158031006600bc87d91412182185c8b786e1061242bc2f9846d230a138c212445f813241d402e9183000645fc30e814d08be01348a085f525e2000c8bf86e32305117e94e821487c313a48bb88ff23090c2630e89ae8007026483a8003022245ba001d15508be0c248a0918322aa189404c90750006053480c901500da0f8487d803125010f86029809c872b01444494309a3064554312809920ea0534019928085931224157c8b71131027610d92d48007460c856800324de02748aa40038006444c06b809920ea041402c814d0935035e04c9075005600c401790fb21820036112860b05e60782001c09920ea04140a69183001a000c019802f22824304209917701ae205403e845522dd035e04c9075020a09ac02c882c813b117c43e400f85aa49fa006d183202e404c0a6826b013241d4082866500b24b2c40b881512322064434882501ae0354007800d013a0abc372916e855f486415582af0ba60e541f0859b0f8625344a8885f10da213412482c90332071c18485cf0ffd174e35a85d30d6d199604c9075020a460c1358059029a00b404d86652597026403a9074a4ff18040e350f988724a2a5adc625021b00b408692808c830ae4904446185720cca0a6d183013241d40a6864122fe43e45ad90970096118287cc43103fe026483a820321f618b4305865ea1e7113c8bb4b5b8c8245fc015809920ea0834101810b222643ec066805321a6450402d8077103223048b7809920ea042c372847d0961199641688148c8302641089074829b026483a814d08c3080c87d445f813241d421f916e829b117c0a6911288bf02641069074829b460c8b781ff013241d480c9015022208448bf860b25aa078402b806d05e6455485690c1087e00bc43e927f00ed026604c814d03fe01a49a3414da2aa0264020814d08c2444c22f862122fe118c114866488bf02640a684612226117c8bf811b2599117e034809900821184889845f043a024a22fc14d08be45bc87c91408133190404c47598dda10f43214099a2de053404c804708be199204cd097021e0264869914107ea00e423e875916b642b404d805f00d2026486990970f62024c8608045024243ec0db824110431fd441080ba96b7046404b4759829a10c4231915522fe018c37687588133425c0a6864101324504879843108c645bc8bf810f16b543ce84b814d0c8202648a092e1008a43ec12d90f3048245bc23e8d588c83118410e911288c34bec96592fb0c82046c2304641a6261902230d09708c245bc8a0847d17cd4bee110864088c3190480c90150402118487d52cb829a4b2c320d17f0c8245ba975c6b110a1474693991d10c8519060a686410f06461497c9141041e4bac8aa90f988921bb426e9097008224dc483926f00d24a2c03090ad022a43e2977c115011d4bae975930522fd4bae30d814d08c645bc97581ff0402197c30590faa5d70534231861b066a) (q (ReplayFast.packedGroup 6 0x37160298f491f76080c695c7ff10b24b8c3324075800e042c122807127ce4f6c1bc838b04ba061403a8cd91a562cd408e80cb23da1bac21f8ded1bb21c0c234841708da17246f3851b1bd615fc2ca93ad07860f1c6e286c71be147b602e8071030e06247ec86e90422126c22280051bb2489c234407580ba042c23f93dd1fb2014c374821109360012003c10b27b600ac9f985fd04064b6c42c92e327fe080c2fe92db10b24b8c42a91ed021609140158075000e02eca00c47f1f614ffe02e8074a7e74f9c1228379071609740c3818927e6489c9fed3dd18014fce1228379071609749f980050dd637b437a8f6683bb0e1c2b48ecd1dca3b44305862d124217b40ee8716a7f7486443353f98222042c76e53f786424b4a9faced50bf64f7493953f388fe00129f8c59527594fbe23f8c0091bf237c03c53ed8c5a07e29f5c8df0cc94fa622b8f90a7cf15b42b18492a7b34f9c9ec8ee8a7cf09041228f56a7cb022c32b8468a7c70ee41f153dda7ba11fc23d8ed4a7bb3b742408f90a7b70de41c5825d030e062401483fd0bbe4f6c7748f9d1f7e00e49ee8f5703be07fc10c821b1d663ff4085845127c3188494053dd87fa3e741208a4908fa3f729edd3dd27b54f7e102929911d54f761fe824314924f7476a847b1db94f761fe93dca7b7177c1fe93db048a29249eec48108fe3e429edced51db23b342fd81df03fe086410d8e931dca00cc228805d0dd218849738642a7b3090c76645478b160ebc2a341dd85ea07729ebc0b903214f56293852916e54f4e2008510a7a3183c30684eaa79f15dc8de87a8a79b03e486b53cb876a0c441f1887b111d19c63d086710add4f260b5817100514f1e2c98795030215e443753c58a2a146425c8540a78712e429984eca78308e413e53bf8d221a2c2f653bd8e5a1ccc2f653bb8b2642b492085b8a773178c2ec873ea76f15e49d250ad878242b29dac579274a4ece8f185b8a76315e49d291e30b754ebe2b2855f0a254eb60cd93aba40216e29d4c94923260f1c9c5819b0d4a032c24e53a78b4a4d3424e52c98972169429991f10a221d140a992c8a74b0e840588190a74744a4835843922954e860728214a6ab1e4c9aa539fa5b20bea9cec5a509394b2e07586c904f923a62ba92cb11d14e6e3ee93998d8e4e5a9aad3550f514e5e1ec86a69cc31c843928e60a70716249c153958aee22529c9c4c102654e461d591e8a71f01b40fa538d8d564e2e1e3859b0f894e2631c8790a70f169c3dd42e1873606fc1a382e0a70b11dc90a52f1826a4bc29c1c7e723d14c7e2f1931ea70316043d4537f85ee1cea954c7950e9a0ad495487c2a6fb032c908537b8b561eea738c7950f2639c23e0c6ab0f8142b62c990aca6f3160447453778d9203ac24c5375896a147c28253738cee10729b8c47701be48529b7c6930d1a17b298dc59726354db61dd87c2a6d7251c8a05369873e1c9c3d3532f8b120ec42d087d907aa47a43d986a70d1e4cba98ec3b126394d7e05f935ea6cb08cc07586d726c94d9e119936587b209f29b1c1cb05f54d8635587c4a6bf02f4014535988de22129abc2b905fd4d564418944a6a7166c86048899112120a953d2a70f854d4631c878ea67721ec425531d8b124c7299bc1f70da2085299ac63103ed4cc636383d900da09f287dc74d0f8643ec3c5532f8c5e0542996c9490f894cae15f9327897a04ca991c845119924d64088934a63b1f8c96a531b8e961f0a98cc257262b18440f0530d874a161433b87a8a613072c97e93058f5a096297ec1cb05f94bee25c8510a5e31c6417f52d780da00a296ac69523d14b2e4a288b90b694a3e07592aa9a6f0f141e38d36a4ff148c2de523f878e1f0c8c4d191033546163a687551d0d460e4a69197112945fe1c28258a2ef0dfc12c516f8afa1c7c3d351558a9612228a0c71f0821444e8e187a6a1f7202c4a744b3896621ba879c8c9099d134e269856ea1a71d543e150c1878242b63a687c2855f0abc2415097890a22dc42048d591aa2542444c889128941d64058790a033250c45b8488a02f095c11b8698a02713ac4d7c0511255245e306873b0bce1a62434c4e30d3d208e0a9874506651ade30192da8ba7182c02281de89af080496d43e18c0e1ada06bd23710a601f204cc03f001e476c987400d80d6466a001c9af01ae0034001809920ea406480a8491091e0f840158031006600bc87d91412182182c26b882287c321a48aa809920ea45bc21f83e10ba6405a434c00d22aa026483a916f087e0f8406b88690ba6205c40a921924de4a2c2e6821b043e43ec88992db006249b40e39097047e0b4c04f8916935f0f8406b88690ba6003404c9075086226bc1fe845d22aa45dc8098817102a4864937928b2606173427e806d0436087c86990fb22264b6c01881c7212e0b4c04f804d2336430280bc11100f1404e8b784310ba6026483a811100f926be04c9075228200cc06b886908620f842e9800d22de455408880792502205c2e691e7243249cc23e821b043e425c87d9113013e49b491b823f122f430402480c6904b4b6c085928487c302641f0907481af026483a80d707c301748aa40d7a2aa45fc310809920ea111448b8033228200bc860928b104a43ec04c907522fe111431088a9121e035c179814b0ba613841f040d7904a43ec8bf85d32226) (ReplayFast.packedGroup 6 0x2b60c381891dca3abc7ec8fbb005a4fe421f83f700ba23b446f82411ea6489c2348f9919ee2a1c54480ad0052013c790933923ce1fec09c840c91bf3b947578fd91f764fe4476805d087e00b40c3818911be3d4c91384691f3233dc6ec8a890052013c0ea8f211c3e04fc03b92830819237e02e843f005a237a476c05d087e00b40c3818908fa3e649138f5311bf080c9a78824917f095c2ed485b8b3648fa3fcc20d1ef119269fb8f388be3189494040bba4ca02ea07fc0ff0be23aac21e8ea68be317c407f463f8c7e11449f4463f9d56112475145f188ae11147d8453981722cb207fc63f04224fe407f8edd0dda192207fc63f27f2084407f8635030e062401685f1244e1fe423486ed1faa3ec47c88feb0c4201742fa85c900f2205c40a91e724de4cf421784c309ee14e22f8c63f27f217c410886350ada158c2ad8569185a23b4086805900b63f0c7818f3304e6498c190822a8fff3e3424d8f448ff300b49fc8211030e062491387f927c23e323fcc02d0ffe3ec4310805d0ff11ffe45f89328c93061c0c48ed90c92188402e92271daa00cc3fcc8df126d17c601685f08c933b3476c849b80ba126a31fc7f91d6e1b8c31f8ea31d26192475547f9800e3b04379863f1d463a4c31a8eab0dda11f42348e528c9324cc23e810f0c911e0610287fe8c7f3a4c003838b030e0de40c4922704ae3a6c102810d1d6e19ac2e786f31d81173e307869c81ff001c1c5818706f2062407f85cf1d263a8c307922704ae3a6c10287ff021a486475b89090cd618fc3c08ebb1d821eb4379869a8c7f06240c392271d36081494645cf842218fc2e78ed50ff2191c3768f908ff308449f545cf8422001c1c5818706f2062491382570ff2216c48792e30b9d21fe028814690b7191c3768edc8ff3183c3fc8189030e489c108866525c6243c32386ed00091fe610887ff11da043490c805d1212191c36d869d0cd63f0a31fc2110a36001c1c5818706f206243c387810ef618fc913825710b61fe47788f831ebe23b40868059203e3c34191926290b7084477a8f6311da01747e547f98312061c91382110ff23be46958f668ff306240c3922704221eb42ed86db0de61fe42e7861d0ada158c2ad856925c6243c32185f71d9a00145ad8c2c8ff308447768d2b1eb518fe2ad85691ed63e8c7d587f91f4d03fe28d8007080603fc3c387810ef6216c108863e90b7156c2b48e9f1d763b0475f87f98c1a4c0438687ad26fe13b231fc00701fe1dec3c087870a3600cc31f87f923ce2424876887f10b63f1a48dc6310c66408242dc5630ad23f0c7e58fcf0f921c34482463f80661dec3c085f5102e479c99e84c30a3e18fc31091ec8c7f00cc2fa881723ce4cf4261881524de47b4217c05d085d03fe31f821101fe205c97191e7121e191c48d926081ff18fc108885b0bea1fe48f389090c8e43b47f892c50dda3dcc76c8fc31f9603fc191891d1e051fe610880330bea1fe499e930f09863a6476889331ee53a663328ec7233a3bc242fc187009e052231fc85b0bea3a4c74f80391ffa07fc1028e9b0c7e1fe49878e9910be3aea31fc9211d7e187c8f38909204618fa7fecffd0c36187430f8eb71d7e0c8c49081fd123a085c1318e971d36040412087ff257e216490e891a9ffb00e42fa81870c8a057c4848e9923ce486499e930f0d6e130c75d8e9b05ee013c0a7485b8bea061c1078ffd0c8a057c484890f23ce486497185cf1d263a6401c86b7267a4c3c74d84c310b63aea7fec20f1ffa205c48485cf251b191c811c6ed1d553ff6310820f23ce246c323890f25c63a9c2e7c07d0cca173a48dc61f0c3a17d431a86db0dda3ff47558033251a4cf42618fe30c1a408c810891b2055408e306870d2602408c9aec66b250d47b67e58fcf26023f1a7fec51b15220ff42354ff18c3e1dec3224f9d83aa095a6f8c05d1bdb081c03d4de78bc21a8245fc89f103e19921f4c8070bad077622e865e800f001c9ed83e91d6601141bc838b04ba07747ce8ee927b23f7423e8c0087d3001c1bc838b04ba4f6c0ee8f9d1dd200ac08583e91ffa3efc22885f184224f821f4cf9d07d23e742f88f570c16042c6f38fbf043618b432d86db117e3f726f3c05d1f7d17c610186b710b24b8c33283e988963f720eecee90056014c02393d91eae3acc101810b03ba0fa401593ff1f7d0fa61018817243249b42f78601201e17c47f883e91f7d17c626f840e87d3110c5ff41dd808e3acc08580531eae080c0158419082e077440b8815243249bc93681c10ffe18041638ffd201e11747df8ff1106e1cfc386901483bb10c403e4007a7b60de41c5825d000e0fa41bc838b04ba4f6c00385f103b9371604d8101017517c61228379071609749f78eaa87d30774023824527f907767498047008a4f649fe4007800e3b6400393e727b600ac1f48ec5020a01d4772862903ba17c421f8edc8be300ac082805d00f2205c8f392191b8a3b342fe85f09b8b00ac0c38189244e4fd20eecee527b6006c1bc838b04ba0e040ff8203041a3b340ee81f90c16179c9ae43e98056173c03a8ee51dba10fc1f4805d00f24a0440b85cd243209cc10d85f1a7b249b476645cf82223b7203ac05d0dd217c410884450c42173a003c075280201d400393db06f20e2c12e8fb1048a01c46f38dd91b8a11a26f3c4571f75))) (q (ReplayFast.packedGroup 6 0xda41b38898914b00c42fb890284e3479c90c82709147014491d489d80d2088444e40d5830e062406a48198c1a48d2041c61f0eea191202bd23d00ae20649f3405780ae020c08b88ec810734ac041487d90fa3edc7d884471f1921f643e8f9508763e4243ec43508663f52041ceab01061ffe94d800681071ffc755802d01062b9494d814e8fff3aac711808e8bab00fc301926c80af175402b87fe903306240c2827b00da03ea3ffd29b0ada158c31f47fb804217b231fc11709290bce31f92e510b1015e9f380570c5a0b942b6856305e6192613d849485e7006c30283790ab619ac37885ed0db20bcc34c463f8c0648da300caeb027e2b822ffc89f103e01f206bc1170931015e03882e50baa015c21887530c7e015c2ea82e508621d4c7cc844b1fb10356025802880af1ffc2ea82e503123eec02b8f5304a6012c063405780ba015c7cc860100923c8406a860300ba00cc01682e5030a01e406b8817102a3de48f3921924de4cf42ff81c70986400c163860d0e7e1c3480388f70c91180602b8f99005a062406a87fb1d4503560888fd880af00b4172818703120ff402680c7253608fc12980fd1ea600c40148fbb00ae01b403780791e0e3ce440b8815243249bc936887d11ee18048009007123603523ffc5d500e20b949f387ff005600cc018802f103120a698b90e49033062406382531e8a3c3c3078753084a138423647ff83121ffc40c80fd0181206641488191f6120a63ff802d0222228c40b807900ae017402c8829022e3c0a451c111005a0b942b685630ab615a40c49219018e08fc12988eb103230b23ffc2e50cd61ffc025801500e200b42b685630ab615a411f80bf114648644758c2d1032044446d48a39052205c451807902224ad47d848298312061402e80591e0609ec07d47ff80960124026802d030a031407e87ff102e01e402e805b1f1a3c647a48f330bea035c9fb8f6e8fff00b4172921910523c543ff8f450db617dc0e3869d05b218347d14829a432479c01682e50bea4cf426188191e323d242ff81c71f8e0b1c306807d0e7e1a74971870d0db6243c7e5861f126d209e22f90ec903300b49f047fb847e031a2eac00700da48f2179c5d505e605422eac56307020e1c2b487170f5a1eca179c66b0f921bcc36c40d5a1de400a03bd1f30f5100b617281ff11be01dc06a8eb3000e01b401640d58422080c7a9402d80ee15b42b1802d093901de46f8e9703fe23b47578eb3040a3a6a016c66b11be07fc1c385690c621fe4449821104063eec7838f391ea60fdc02e81050c223acc0038ee500420054016809b250e078417982f51e421c5c090934304c6035441388290ff6229440c85d521f201dc7cc843100151fe610887f89d67012c308825303bd3a5e74b8eab802a01040034e979c4607fc046811b000d388e2b685631ab3019424a42e585ca3f72313c51125d9135e1c5837903120304062804b04b10b9617284d71dd235641c5837904b2046c06242e59d2e3c2c7598059020e35647ab80310406388c03c82e5102e20547be921924de003c8078fbf250221f49818627201a13dc80a90e320350b967df8d591eae00c41018e971e16041c02c8079102a49bc940887d2606189c80684f7202a406c19182e49d47180c01f8e99a50a49b274bcd5909ae3ba41c5837904b2045c0624e9380da1252740c21300f935662b68563092a135c774804b022e4a6a26bc0ab09ae3c2c0368006960735645814e23887e3efa6accd59016233225adc59b03352cbe2c283a50f512ca60ae87551e7d2a1e8ca83e285571e049fd82aa926710fc5ad48ed800e135c0368e96905f20bc0a044d7819648f2266c185035d053e0a784cd27f23a4a266c14f021e042c755414f800e01940a78ec5021e3c120a7c10102123b72056c6e3151d00e601f86031d461ada003c0ad000e4f9c01c814f1fb208848eb414f815a387c01c8f9127ce18c400381870ac6156c2b48189029e135c308804503c200a47d88991041e3dcc490889324920bcc7f38f350a323f8c78e84f30a021dd42668e8089af00e476e93e7029e09cc7828101015a387c7c880070cd6156c1c583790ad2095c74c8005040a2a1c6ac80431652355c47684050d3a356c30684f2829f02b470f80391f2217d476e800727ce19ac1c5818706f206240ff821d04323dcc12b8e99000a135c90c8909029e00a42ef8fb10d3a10dc31086db126d053e0028f7306f20e1c02180851e3a0bec60082d319aa02cc5974039815a387c0a78e2303fe088410c89331f323d4c7dd847d00720904301926d08663a8e8ed9272926715b42b1855b0ad21bb47518eb71266137444f8621100e1e046164eb79f1a3d1431087810bee4a62751c43d08923e32711ce2327cd053e9f3814f1c4709cc91e414f815a387c76a93e7000e0de41c08387030a07fc110821d04323b947688ecd0dda11240a78043010a022476382fb05a6388c0d686f307e1053e01f85f50892061c76c86210eb224248f39219267a071c3e884c3058e053c7634e999dba09040024e1f830e06241fe804700512ca6044808716072c0c59480b9164934ae2b6856319ef046424a4a87830e0624518802891db1bcc7f540ff85aa354a056c00701fe02b42b6838b06f2158c249849510ba095c10d827291bf07fc2b6856323ae124a206c62d0cb5) (q (ReplayFast.packedGroup 6 0x4e0e9c19472a8eb3a841078eb0a8e703f40d748758aa621d2a26c6f50429512e4248198a707512c15c944d075a512c15c818500de06740cf816903f2178c2f285d90c6251c49c1838f252607540a2873905f951c62b5849ca7c3072c1d683a527c224f417d8719026a10448e391a6a7c316141d283851d9a46e433b93e0a8df19342f6546d85223262a35c62b0fa951a68cb8410a8cf497c958825ca8cb307ca31c28917d951862d28492a68f0eb427a9347011a075417d838504ad50162d29404a8bf16a43b6545d8c6601b40fc545b80ca51540465459826a0beaa2bc62b0ed54dae1d291a7108a4daaa2ac01701f5514e2cc83c71e6605749f5542187865082a28c3c52635513e2378488a89b0ccc31981f900da48b2a25c1f5271e01bc916544980ce05f2a23c62f263e1daaa22d28d18b5510e0208256a8831d143e3543f80d6497aa1ec1d71d8950ee99a93410f9d50e603391ab286f00640be543580d207eaa19c23324061faaa18c79f246d46468c88ee49e1f3dcc3468f0ea85f08ac956c069255950b6034894aa85703e495542f1807e0bc2a10c6ab236646449c5528d87be50849465429898e4402a13c5971dc950961199202a8470f5c8d44f738d263dcaa10c0fd283e08cc0d9920387ae480aa0fc28d183d5076032922ca83716941ea8765281150662c0847f0f51505e03793a6a82b00540fa5413924a1442a08c0fd036948d68d38411026a48d294cc5af07b64a62a07c2bb02520beaa06c3990f4d502e3b287d4a8131b143ea454d8a9a1f0a901c6c924054dce2ad937300ad1f063a687c084bf0eb412f82faa80f072c12d5405a4421442a01c4750d9619d2a00c7af236e4ef29ffd1b702a11b4e369863320194afe0558190a5334afc94c900ca7fb1eb418053818d8a4e029fcc3971c454fde2d593f58d8a124a9f9cfe312a54fbe0658214890f128c20284869e1b0df41c28f0ca7d746440cc48239e72208c0cc53e98d8e01fa9e7c3bb279d4df69c5937d16b54f9e24090fea7c302ac75952438dae490a9edc37d05f54f663d08237071d46ce2cd91b2a7af1a9437e53cf9276251c78e8fe2a7070eb41c782fb03aa4a4a9c0c5ab0d4d4dfe38c893ca5af03d496b53698b0a1ea21b7c36f06254d861e1819aa69f465c3d45339830e0aec8d440f38b0a0e94725818e81db03cc07653378eca0cca980c0cf07863f6297ed38f266d392e8e384109b0b392c6c28db69c970d2419e8e4aa5eb075494e52f180de07e2976c73905fd4ba664d833f1891361619f8d84a5cb0eb41c282e904ad4b5e0778028a57f4c1c906806d12354a6648e920d00de068a946c2a519314a161c28377071647b2940cc8f02ba2f42931c38506ee0bf2076c0ed0051498629782fea49f0bf417f804f03bd293652685eca4870f648fc523f88ea19d291dc2bb005148de8d482bd0bd93aae1d185851d563e6291ac719060540063b19000a443159424951f3a3b609f28f6d243071d476e03681faa3af0af41c751b3819e066a8d8c4150e6e18628cec25f0605215648a8854a32b0e3c11b85eca1f70ffc249500f875a403a87cc06f241943be0eb825aa1a746dc9495023809a1092810c02302f9407e032891aa03701a40fa501584660eb402b91b104ad403e12c82e385c60e3a806c5af07b61f52801c6d30bd940063ae85ec9ffb027412d4fe7876a46f27f1c81107c53f7620881350e3213c27ecc59903353f1e41e8e229f870f4c1c74fbf83963b3417d4fbb82ba16640cc4fb7875a072c76683029f6319fc9c04fa783a608aa7ccc58527493e564708585238e4e9212fc38504bd3e0e337838e9efb1aec36085ec9ef3072c1154f73875a075c361c23304b11af635e86c30bd9209610188249edf0f0487d44218f2a1082217c437085d3dae1cc93ce9be3110c6f84f678c06488248fc43d123d1d66310875889bb112426e4ee5878a4d822f9c5911dc9020e2f9808283bb18240ee493d875a4bf2086c2050219126e105849a8f3300f497447978a5a24f2334c7990cd112de1fd84b6856f06ec15b470b8f2e1c2a7a9c3a11ea53ce62cd8f389e670f047994ebb874a3aea7b1c57d26d123de03188f69e3316b478c49038c22240a451c61311453d7e1d593828ba7089c2e94f5b878e464c4a4859b1e7206643a281530a253d5e2ba84a50b753d4e2c193d69e9b160c1f191bb27ad3d26005875304ad3d162cd893b232625240cd8f3f84d64e2a79cc3c70f853cd61d28585107a465c0c792f108213cce2cb90d29e4316841ea87b29e3b166c8c9894903320c343e14e238b06388a78cc3d701f2068a78ac5930b713c3e0f485ed0f3e0af48d44f0d85763b1a785c7df0f753c1e07482149e0b1fcc39e4ee38b2215e42dc4ee19dc63b842b74f0382e6438277ad24f033120be04d8035105d3bc62ca87950b76108447786a523264aac065819a9ddb16e4774d2410f853b9628e91b29db316bc1ed87b29da31b1403f4ecd870a0dd40e582589d8f09f404f92d69d8b0eb48bf82fc9d830e648b74ebb8b0a064275bc72105b53ace0c88eab908a251c3d44e9b80da4ab274bc8130335388e05981909a5719dc37f492187b21b1c3e7491b87b63d32481c04b04a6078a476c2171241237e306935c885f00cc2fa862100f6240c40b881523ce49bc99e851f085d236e08b92f49133) (ReplayFast.packedGroup 6 0x208c1c2937ca9d708cc8e2894d10924df2a74c60b04b5539e4238894a9cb326ca71c845128e46faa70c39d0afe04fc0c754df911a53761da83e2a38b0e942c2883d232e47124fcc3cb13f14df61e3937c93f308cc4fc54dba51a471c7d84fbb877e3eeaa6cc7211c95535e49d8894a38b3aec8e287a8a30716148c19352a9ab08cc51cc3d71471534e41e818ea53f014c94f51a7907a465c8d3933b85ae104218ac15d0b320c5499d8198a9a3181c39d51d587960fc216ed1d505b951ee2c283a528f63aea985c25d04b2012c985504b840a080c82554cb8096012417d54a98fae4fa2902d4a91115400e1eb92048d9b1b348015437a99650dc061449d8cda1272096c12d2821533e00a8148a9630ebca58841ca99b496c6dd414f875e006c9de804f85fe013c17e412d825a053aa65c01d002a030aa64c7db0e793c761e08f1d1075527e2cd83c703314cce1d787350b1610725adc3c716b504b6a4f83cb025a1f941d7933307e1531e3258468a98b36ec02282faa983208c4454c6b993632142958c6aa5d34ba462d5413a3ae17b2908c22d242136166c28c5a8da71694a09412d8da604b4999c3592665526e2f385e10edd52663438eaaa72f183434d41db83b60c023e7d3970f9e169c319876e8da71b4c603829918b54fce9f987c4a8bf08e49c253c188ea47ba8c4d38b078e166c8c453338da647b6603829517d936ee17d94b703bd36e632686fc9b571d543e34da98f424cca6afc6cf0daa17b266ec949247e1e541df8183232625245ad814d019620cc116827c999b05bc0b48028947303e478c830f80de340a096c0fd036a527c369812d061e07946af430f825a527ca4c8295061e07946dc430f874e527c1e583f10fbe0ae407e81af1b520bfc17e804f061e47b435281e5057236ec51c8ccd1b6e337479a8143129a03b4473949b1b5547b60f28a3919ba050c07693c11bd707c4014430f861e527a6d4c719061f07946f5412d825a053ea3e9498829b0f042cd8f39061e0662096d49f0d92526414a814d074e527c1e583f10fbe53040a780fd035e03e41e583a704fa4f041c2838d24c60bfc0278bed03ce07a40e989c9005247b4094812d0346517c38b4cdd9b521c7c6db414d8e32053464e87191c962eca0a6c6d3029a3372a60c0fd0da60312a3ec29d1931475e3cf91d69be70124025830099bb37d4a3e8cdc9bd753046dc4d5f9bd6357c14e8db49bd70a541518df29a0709f431881fa829b340c66e80b31bd50296052814c9a0702c468154c38cae1c02a60ce4b1999198e38686630e714cde1ed8173266d52fe25c84f309de14cc3a954bd91aa140a387c2ff296e1c3c39c54bb954200a2a5cc9250a31208e2cd83c72326252441154b785f6185417f54b58e8a1462a59c5ad042a124c0d080a69f870ae47e154b185fa184492754af845601a40fe54ad8e9a033c42d54ab87e20f340d754a992923ce20bbc06b02ed529e0a192d686df0ef443b836f106552962d481a2a947469420854a18fb6525aa4fc6d3293b307c1418c06a93716a40b981a2a9331b4c6035497879e4e02a4ac6330ed5524e40789509c97392c7cc5491879e1f7c1f8547b908a51eaa47c3cf291d029e2b580a708ea0c22a47c7df270152362d791b6a8d718a4a35548ba3760f8aa44c049254150c63a78ef5896a166477a53ff8d9650c29c1d2b1002a4a72992c4c10a3145de2348540a1a7067c0b7816921a51b4e369941085d70e14175825891ff1e6c76c807f0b5e18bc9ff46d38da60eb407e88ff06b2072c8bb83cb04660fc498491b904b20af434b87ad0602236c992827d004a4d728bbc6d3075a23fc1ac81cb22ee32641488c1ea2ef1f9434a8e15a2ee0fc247fd38311fe3852a0ec79b075a403c12c855b05ea107247fc0fd035e0f2c1a988fe9c2b38545f647c1877a1f0270ad4891c2946ae8d5941d011952269c183530da60eb407e87e50d2a10a417a94152541511621286e1009a095a9c1c6d30f3603f4a2284cd0e0a4e0aa42c31502a63c629c1c6d3075a51141e582330f3603f4a4282bd28e6522413d863103f60084037938303464d742a9948b04b152261d683cb07e21e6c99c8233255647cc2f29488a9170af41d681d705d64d7420e548981da075412b825911b64ff2a43c3ad03aa510aa42c233075a03f41c7948380ae053c26bc67709ad520600d8027029151165f686d3075a51cc1e69444a8ff18c436c544587e21f9470a54338b561a9c3d986cb200150c636893bca8570eb4399869708514fae00e81f4a7c302cc0c64e1585120a8c70a528d874a388a91fc6a5271547ee1d291a68da71b4ca224f0f8c5a08aa369c6d3079a51ca757d36f247e17b274fc3c70b364fac9c546d3a88a51cc94686d306b20d4c07e88ff91fe18c4a1548ff830a08cc44991db03f647cc0d18021270623fc2b0866b201d1b4e36994728ff31fe4757820f1d3d27e636b82610c6647ca47fd431250d1b4e1d6928d07e208cc64e81850da6072c9f0825913f23c3c8fd87ea8da70eb494683f1286606143ce86d30e0a23fc8ed806f1235519621b905ca707005400e83ad03ae030412b534780ca4d1a946d28d2706316a80fc067203d48d61d29234a7074e0c1ac94649d670e942c28eb2a8fb392c75d547b928e1eaaa3cc041011951de96b922ca70732749c193e11765))))) (q (q (q (ReplayFast.packedGroup 6 0x16ac03290fb0051555e62b852918bd5556605852318094eb6149828117b91e5e2ca83b9275914863cb8c930a4231baaa9c2ff0e1a4bb2993c19d25ae0aec99352eda96e4bb2aa7d54f15d255461438ae4aa9f0a3414f8bdcaa9722e42de4b25aa5e2c9457455438aae124aa97c28d05322fda59dcb9716fe4de459d550d895a129c63255058b22140a810c01d20412c96140828716492cc6144827f16614df65fe8c1505062bba9b4c949232608cc1e8937ca49717ac2ef873e9c2f162c2d5924b084647a492b83730da21a9a3e0ce1719321f0439e936917d953e60c295430345385e70b8c9ea39b01bc2884e179766385c1d494f9193247346fa81a50f8254143cd802d26d20f2c0758233071e340c00f89191226145aa82d369193a53ac5e854f98f822fb28e6cc35079247343cd83ab07e2385c3e08c9917da00b4aa593698516307a016c55b2a0a00b28e6cc991bea385c5d981a517a2327c8e68c1f29d632728e6c59b1dca25348cb94f89c2f32643e08bed052e301a675c58b24ae145a3e0cceb0e7a1f041e7833507e20ea470b8c988f831f0461a51c3874a20f48cb8ebb26d202aca9747c19bea069467585ab079e1ecc3dd86d10d961cf48e187c107562ecc62482b51392326c0a8858b2a9a32123e0cc9d19321f041d48e168f83326460f8bd117661d14624954f056a0c544e48c8f19361d6ca7191cd0bda1f0411681cf2a19553e1428c06a3870f3c64c83572a020eac1d48c9d1392326c60391c32865553639282dca3871c84340911b0c1a4452675cceb1869386677291c31f6133ae64f8ceb1bea3864a9d949d193554ee0d28bd09c330d5c6244ceb99d637d470c8c35193e0eac1f883cb0766069464c8bd10b36307c772894f10f6312415a8c9b0e9a0cec1894e19993230d40d28e1906e60ddc1d48e17193e32745e88dab12762ecc4708c069c330fc41e58c9f193a2f442cd8e191dca307a70cc39f129a465c7d88c789c2f301c1428c1e9beb058c57c4ceb82c654041e4837507560ea457c81a503ca32646fa8bd1180e0a1470c8ceb104654ea6face17050a37d2117c2b5045d552e1198318a5031c8461a4e39a5023122366ce390d99552630a873a85e700cc179485380f6214c936554786ae0d64162545580ca51540475543aa860e3a0bbd54702ed550e19595428e231c4439f55478046007c07d5545858a0e3aaa1c12f2a831c4c162553f856a0c561df8314aa7b162c8f4553b92762382a9cc06f2411058e64c82a302c5059e1e08166a3670f148d952ff8b524bfaa76c3d129d954de15a82dc8013002442855358b4a3d6a2a6c1731e310dbe4a487950a9a0dbaa99c3990f5139361df83c71c9908be117839b10d9544e2ec8611295d1b3638886cca8fb0ec41c7546f8ca651ba16ec39d05ba5382a08c3d50b5654c436587d4a3931a3c34b900091ff061447f91e882c75044a39947d2392490c0b151c981fa06bc8e4816328fa2fb43ed83a92a024a6247fc68f11fd47265f6816328fa544c5d991c928e554be33b825aa39304b48e48c34aa5b04d427951c9aa5e472464e54f58e221cea8e4cc1f0f3a0ea41e7818529ea472411691cd8f260e740c08c49077a0ad4443952ca3930e7464d872129f247348e4552f815654bc3e055318b5617b480086d10fa9536e1d294daaa5f2114a96c94729f353e464e552b8e2a1304162416382c6327aa94c33729b953ae1e583a929d5058e0b18becaa4f1d349025525856a0b6a9f9c3bb27e54f2e15a93caaa47543c3e25521aa3a043c0889036aa3f42a4082906eaa3b4244085906eaa071c84a3d53cb866e4f2a0b1c16328210b0e3cf82c3071d38e62f58027058938de0118019018138a601180c082c7058ca394daba32625249be4311897613ba0b1cbb3025a30d41ce950328fa058c6d583a9030a0f2c119879b071e0794159883b29ea31241e083109b5708cc0968dab1c7238a41d2928d108a251c7d88e369b5736ac41d81e529ea546e62483c1056a0c426d5c39d2a051f0675d8c9c8d630e4ca8541678b2e36aa0b1c7c128e5002635881670012058aa8cc83d29c1545e1cf8fb0aa2b53848e38f62aa1f0e944a689531fc709d47f147c18f825042a36c3cd06ba0fc23e0cbed025a30d45d9947d2a26543ca7a8c9f183e51b41f783a90f821a549c884290b161c641ce8c4918f2321415a8e2305bb04fc16e47c1873a32646248c9b18f21f04a498e22a8db307c1e683a928da0fc2a89d47d2a1e307c1d4950128db1f94a36550f825a30d4a878bb2aa230104060550f993a0e7464d91bf128a203ca81550d8156095aa85c3bb068a0f8aa84c88b12924c6aa4ec74d293951f6a3e8c06a9cb195c381547da8fa5042a4ec3c106760ad479c894f10f60c4aa3ed4e5293a1f94a3e55078e1a1daaa4ed4e5293a51f41d591d517da1b2410f8700aa0b19dc9c855039c4631e2a05c3d5281554061e4835707e11c8e4a68f388e3b1c7439185d6a9ff1f5c76854fd827e3212a7dc7db07560fc28d3c70d27721daa13ac3a5234d029613a80a4a9cb32745d98c07025a30d4a728f98a9f346fc64d431190ee3c640a98310900b04dc09d8804a9ef1a943a287bea9eb326c19d8c48a7d31f7c76852038fbe4fa271bd2031c6d53ce15f838ea6cf1b5c9b354f1904624ec8df54ef8fbe1cf2a76d1931292) (q (ReplayFast.packedGroup 6 0x56a2a09cb0d034239442d89412ab5315942ab84eea82716b40c295a9074e0f3410a86f50d921b0435d849508d20ffc23b8415047a504aad4c7ef2b4349149994b0d834249145864b45968a2542774cee90b755636343908cab174cb4477556d8b264db2870c35121c24d02a00c37d06e60bf297ad33503f20f4c0b7922ca5db0af47be4b0dab4a16b40d08e510b622c3438786f50d921b0435d822b03a238241d387e5079a48b4037925b03fa0ae497685eb199a45fe23b84949c1316b40c28b258fde1dc44898b249677164c6554b25875e3822586d5a50b5a06140d085b10e1e1bd436486bb164a0e9c3f283cd245a2c342a0853b092a11a40b8816b07fe11dc11e802923ae10647be4b0d8d9211b40628b03161a5684ab64b0396062cec5724b25964a1c3a704d40108391c3e10a81a183421c3c37a95a51ef209ca5bac3ad04b24bd412e470f8e1e56940d086c90dea1bcc72893330b621fbc1f391ad074e4ccc0528491030a03bc07a819d23ae0314270827322fe247420082b91f860ccc482851b1c1225c44b28b7512b938267048ead02163b7a270c46d08d2138426f83fd082e48ec17f4b258d922c92387c5b1035e37043f283a707ce06140d080a523ae5694248848f0dea16c42c682730456074c48e8f7d05725204387557f8dc211a2a53c3bb08414c9e2b0856b092547ce2d290fa96bf0e1415c91f2834316c40d081ae8f6f006415d81431b7506860d0819d2b4a03d407c87b716be16b487d8b7322ff529c1154b5f8b6239443db86f726661fbc1d385ad21f603bcad28b5f22fe096c0ea9326a2ff03040ea917f29952d7e2d88e510f6e1bdc99987ef074e03d407c957f0c9a2d7c0fe54a783a24c9ea53932696bf03e40c28b5eaaff06740d080f501f256945b950ebab162bc225ec4bd21d5556e15e957e9f8706147e14f4d87423d32a59c695266551d64b8849f12d94f56a3a820d04223dea9cfc8db05f54b6620085eb0bca1dac28747b7a35a1edc6e087e507de0f9c07c80ef01ea06741d692d9273e3de45b9539f8dee501c5b952d9a5b20302927c5930b75488605591eb872e0642824d049226a10e48a8510f886e417a824c44508a2447a5bccb83093e2dda5bacf53107a211447889470b7a4de424f8b7496e74e3c9268460966f15d42b98b78961b2cdcaad93d5128a2c345bc880f1ea52dbe91085188f9b002c20787cd0c260c0259dcb3b041a083c8384b3ba092084488747b7ab4a16c426681b5035e0e9c3f283e70f6e067407a80f916de19343298b3b03f92dbe07a80f90dfa379c0fe8b5f857252ca59dc2b90666086c8f582fc8f6f56942d881b5074e1f940d780f501f24e7c72887b696072dbc834810b21111edeac687b72ada568459d47b78f6e379c0fc47b78b62150437e87b7249e0ae45af910520d2449c8449159041a2c0a5afce750b6215045b78b7316be2c0424f93bb16c1569e32681fca623183498886a0ab1b4b64957524fa06a197c92785e30e7140d6303860b05f92dbe088810f20692d7e5af8b6f16da2ddc2bd93ba96e756345b94e09894e382425682831bb156961f78dc0ab47164c47455a185120a545fb52a780a20c0218bd2a7062d55ae8f087a6a73f4e7c32b84691b820d64370822a99ff15e42ba857319fd014e029956aa73f4e7cad0846921ee1bf2ad0c64b0b6206bc07c80f503f10bae1d682eaa73f39449cf83ad03aa5684234804d00a2095c1c282fb0b621bf434a959cab434e7c0ea83ad0b623944aa186f70c96096c12c8049070a08dc17d959b2b3b0fbc3f7539f8b625674234841900a2014c0da83a70fca4e7aacec5b11ca21bdc32586512b3a567e07c81aeab3b006caa18017030a16b4249918b0bda0af4acd87ef074e0f34053559b803656661d793bd0839550e2a99542960712045814eed8b263bb29cfc3ef273e0c02751c2031d45565e1e383bf18a15656983850eab270f0c644559180160c02ac7c5951026065aac6c49f16fd562e2968afcab13532c06350eb857643aaac3c5770af2333a6f3c5d91bcd4eae2ca93ab032d43c600590f0ab0b532c06055838e6e0bf2ac0c5770af215d4682557f8e5e1f4a97ec06d25f955f62bb8575170143c627682f909d503ee0a18028802f005c00a80fa9caf43c457e44d389b6134a5bacb75094e395aabdc3ad05fd46561d69194aaf3231c26753e7a7ce4422728c6c51ca2085268bc3970732344c2918d16aaef03a40d85575907a3d4a97ec5ab25fa49341ea87d4a7bb4f74172557391460bf22e8c5d1092555c61d6824d03aa3552ab7c60f081d408e30790229ca3394407485b10fbe06c2900d201033132262ca93ab03310bbe64485230a52320a171c2ef05c5473e3ce82b9239d55b65f2852d17e155ae1d6804d00a2467212fc35f04bd3226649851d1911043608680049ca31f7c6e0c5b103692c9e2bb940c964b2c945934d678aee15d47284d55a4760e3a5a2c8b90b752cee9ea8b870a5a2dba59bcb3b0a522de459b937917112cc6082810920d12c9e5a28b31164e35525a2cdc11ace0a545a252d9a99637cc96c860d0c0e1bf2ab4c5e30bb21ce2ab3cbd50a522f32ab2c28717e5558e7608399237955861408bc0aabf16541dc8e96aabb0f0c9f84e09895a129c7044b2784fe0a0c593555ba7aa2cda73ac5770aea15cc73a55598d8a) (ReplayFast.packedGroup 6 0x2df65c08b930d0e2df25c0c6830d022e02adfc43308f617ec945800124e54d561dd857726a956ee3558420ab670e8c3408076921b243420855b1867e5372973c21928f1214e121820310a5084e01982130c424b9c49b559b80ce1ec288dd11b2b3544ee16982d52185446e88d843b2275566e8929153088e44ee8998435229d446e89d843322c142c616c90b0839300fc0e45111a2364442a14c33d17dd446ea14911a968b164c5a2936cab23161c275558b826a13c2abbc5950b76490479c545fa8be2dc424f8b7ca8bf12b42538e52a30f517c8c35401874e50041f8557398f6302405c8bb4aae3321c64c852718d9533e1e08ee98b263ba2a45c4ab095e2db200fc01f299d38561d48e14a8bf45e42639142a87b0eac214540f8fce145a8ccc5870a6246628cec3ad039646729f0c5850b6a478420853a9a3f64d240cc535587323c5477688f111f6465c4089329a81a1de41f14f0d857a357c7865309aa962242954d2410b7948962bc8ae0a3f30f1c98d51f38fb60322878c5910a4616e2871c39d031d438603693ec9f4f51748704f83878a3bb2778c58327c122961eb91f8885f0174217420b841622926f8c0311be13b16078945e9c130e2c02b867706f20972703c3c71de12dce1cc9354964b169424a47fb8b364ea20fcc3c1255106861d6930880ef15dc03b4073834216c40fc8b73022e16c40fc8e51036201cc37986c10d763822039c5b11ca207e403995bb0fdd0b0e20b84bd005101ce0d082c301d201cc3fd83d3064248b23fdc5b103f239443f781a1058603a42d68b7300e60d7c3fd86f50dee193424c88752b8a11d4acd47fb83420b0c074924503f216c472887ef03420b0c0748b730dfa1b0435d8b248e1f0e5ca4542c38b6206c40fcc3ef00e5029e0c382c280e701cc37981a1014e16c438787e529662dcc05f81f90042007c0a495be83f3029c03986f51ef21b0436481f88e1f39442d887ef014e068403986f50d821b242d88e07017e3e0c07283e7003e1bd47bc86c10d921bcc1d692f1266a244c49284610e1e1b4c23695b321c605248788ec48e1f0ae435d86c1075a55cc38787fb03ae1cdc762470f80421cbc3af870f0a7e4ca42344f839ef207e2703cf7904e60472039c1a1014e01cc2d887e52b76045c5b940739ca216c403987ee96e755dc08e40738342029c10a80730dee2dcc08b940696e7068403995c7042901ce0d08215022e068405386fd0cee015c7bc80df01ca03ac1f38e07075a07e40398b73264e1794ab8940e9c0f029c7bc83ad03aa095c1c2926305f60514ab481f88923181ca1e40a789221f940d085b12aee12443f280a70d761b0437981a10b620474592c9132b363e0a248c0a70dea381c7d38b25014a068407485b10362247415c84910342039407480cb0d761b2437a86a51ca20e9c1e48117000e0e3c8eb8567250e0ff4ac0846914d2146c290910f920a143a534d10f14d25574517510fa0860f1c1e28a0e9e8b0edc7a24b25814e068408e8e070dea08ac0e88fa71ca216c43f786c9244a0e9c1f380c7004a062459250438b26562c2dc4f83836216b4ae184949c0f029c13980a70d92068408e86c12b7a07e2320c3bb076e0ed470340a78342085407491f50342029c37b821501ca03ac3f283a707ce4c9c6f3867700ae07e40fe8fa705723e0c35040fb97aa148c5e740958a5a0252053c1a1042a045c0d0821501ca03ac0d283a701f6001c1f390430b4a50142498641014d410e0d0932707ce0e9c10a80e5000e1bf407581a51ca24fb4326821b03fa0ae41c782fd05f6410cad844e187461e9a182c023029103ee2d881a1042a0c148f995770dee3e9c06f80e5074e1f9488784e10a7e169425c8de701f547ce8f981a1042a03a48fa51f3860a1bdc0d0821501be03942d883a70fca443c270959123e614fa887c541221e11a2ac8d5430f6e138429f85a50972462c35080290e6e0514ac8430583421bf410a80df01ca16c4ae4864d0cae194c2a0853f0b4a12e407dd0fb2a86462c2f6872f2b220c1407d55c98dfa08540d095c781d603949f655c5836216b424c95c388ee031aadfc6bb0d8256faae0c5930b2a3492adfd3bd0e1d4d3e1cc934eab7b007400a80c6a917522c0c855bba89a1a5437e55b9822e0852adbc9f7140a1c7c5004d4b8b2616542c88d4aab6b158424a55738a8211a4370957305f506860d091ac9647164c2ca8b22ab670ae419990e305fd471e8e39378ab630dfc23095af80de4ae2ad6c83d1d7602ac1d6825d070a3cd28c7cf351d760e148c755ab84d62d6a9b0c0cf26c151c66fd928d19c940ce0828101021240caa09c56128e14c4647885baa5db1694288502f8222043c81752a7a40216ea887c60f0dc2109498892a6964b475c7be4b0d995214b4639470f875a3b1417f81d725d9068638786f5164a068436486c1161a3de497a4b258e1e1bcc35d86c10b5a06140d08e510b620fbc592507180a6107a757c5ed046e3aba598cb31214d404e8249055221e41c2586c1a11ca216c4586941320261c3c37993330d761b242d681850fde0e9c1e683ef245a14fc24a83ff08ee4f2411e814523ae56ac39b8f7cab5715942ab9591ab2213ca809c1a10b5a2c34a0990131ca216c43f783ef0e1e1bd436486c112262494878822b25e9404e99987350b161bcc24c85652026))) (q (ReplayFast.packedGroup 6 0x3b542e1928a832f065c4e45265832e27243d185e90bbe1a644e783a524ca21144a38fb11371499675d80ab137243942cf926494db25dc0968a6ca4cb0ff49ee928b08fe450c7cf9264a5170ff48428ed724c94a0e2e192658b8e46da0cbd265032e23c47ee89b8a4cb0ff4233858f0b2a164c4ba926524e6009c00d83ff004a556424a5273a7a64b640b98a2ea4cb163c4ba859507fa119423385e50bbe4994939927d8116196a939d3d307fe25840ce8494a4cb12bc4e749758b2616442ca858f07fe28845628493092a1b140748ac1095e25d20cbc1970b0a16e48dec9d50a46270a486c3ff154e12942d593f51595065e2c285b9121a065c4de852913a93f761d2883d232e506475d419787fa3f7442483fd08ce26e41ff84010b4a4bb424a81530196065c1ff85a5092a129c2528027003600944ac80e913c255645e9490d87fa24344de91bd1fbb20f48cb8fdd23f548e632b808c921b46f41d2883d232e24328dec94d2379487e4b084a7143546f61ff840123e253dca3050e588fa11ec759502787fa10042c3902709da427638c813501e5409e1fe84012b213fde3ce85a1236d3e161fe8401107a465c8fd8411026a1c642794f81898e1324079445587fa1154221911c90a717f4429410788ae17d401992732506041a3bdc61f089a17d43bd921e863b0c7418c4f018cd619bc13e4e998bb2178434e4e8f80d21ec2083c059020e115c03c4ded80b637b2733c05d00623a62732c5f70c8537b60188dec9b8b0e8c34085770f5136de120803708fe07149328dc4807311f401c4db58402441a31ec5f7040a1d6231dc63d1b6e3a3c31d8e668c7b18f46da86371b2918f631c863d1cc93bde01f933c9da71624a074e7b8efe1e1c7f4862b1fb538b67c5878720152ffe9198f2e9207571caea8ff691830e948de8b2e91571724af948a98c62124a44dc4a71cf520a63189326903f14cc3704115822a51e240ac3c50aee3bb2030c06125691ca637a9326805f15842b584930ac215ac01782730929199631685ec8c2f1e7c3ce863306461daa2ffcf7b0e8a15841c183890ace3cec28c83330a020c346c145cda0161dd481444b19f52000c2408ef688bf577c75484371d490d2e93e95f51d59084e03295b480fb3ef47cd84331fb501ee03d807d1f7210cc7eb407d888e10d47da407b9f1e3e4c21d8f96805f01ec017821b04323aa47de84571f6901ee03d802f1f6901ee03d802f042e086c0ff8f711f7a0444376807d1f1e57143198fcd0efa117c323407d80fa185401782131f82086c7de807b022207fc3d0879b069611f435082531db50d2e2fa803305f317fc9394213843600bc03e86151f7a1bb410c87a10f3e19dc10984691f1e11ec5448e53250e1bf2109c07b005e044410d8fbd042e3dc40ff95c50c36117c26a41d198e231943438bfe80fb01f403d802f042e07fc1098f711f92044422f90e480fb00bc10d8fbd03fe086c10b802f00f6186cae2821900fa0be43d0879f0c3a04440e886110bda11a47e28a8f0de63f4a0e8cf7f03a2404217cc6ed042700bc10d8fbc80fb1bac0ff807d1eda3e6c7d2811103a31e0c323890f25c63a0203ec5cd006611ec939889b11820444258407b805e0864754402f843200bc03d8ea51d5a086c10c802f1d6217d431081ff0dda1d6426e8909120e3a548f3926f2b7e01f43088eb480fb18843d0879b2b7e3ad412986a080f71e842b5879f0ac20ff430b9287092500be10d802f2be2086c01781ff00f622ac40f95ed00f901ee03d95c50c364d6a03dc21b005e01747cd803303a207fc03d41d180ba205493781d1069640220e8c05d2bee13dc981402f83fe1e843cf8621088a00bc1fe86172b8a4a1c31981d11c5a439491c87870efa3fdcaf2902683a300bcae286330f421e7c30b83fd250e1114310805d042e07fc7c08f890dc655a484e402f888a188402e821703fe20a40178f6d1f0a17d421782f903a2072c10989370eb21b6caf38f8a842700cc48792e300f203f408581051da64abc780402f905207fc0178665085e111402e82130db61bb4af390288ccb01740ff879f0f36185497b881723ce1ce4261872885f31e7c3cd9548805f20a47d284450c4201740ff928b115622a440f890f00f6199426a802f1dae3e7c78b82f912051dce3cf879d0c660cc43b94829888a188402e821703fe4c5c4148f6ca62f07fc10b84450c42017421793172bc557de3cf879d2bed578e310893721ca1b6caf155f78c661da2394c5f508a21ca2afac4451f6957ce1f78770ab6b15acada55efabde3e6aaf8c43f1fb557be2258fdaabdb04447ed55eb8e9640b2af4cc6f18820cfc62955e7abb63f5a716c44500ba38b2af2c6170f3e1e6caf055698f361dd4ae38f8509be55a2af1cf772bb63e2aaf0c4df0e714bde22892f6abbf11142288f8eabbb3ebc21c8ec2abb71e6c3ce85c90fd5515e3cf879d28ad57662718738abaf3e2c3be902cabab1dec3c38f88aba7574c21e84491f1d574e7da84371f255746ae8843708823e5aae8cfb9089a3e3aae7d5cf088210f47eb55cf9f72114c7da55cd8ad6158467bccf7011d572e0458c52ab93046448055c78efa1dec7bb55c58f421e7c1fe86170bd948e632392390dda3f82ae1cfbd1f3610e4758540f8756503a048c069043a02429fdd3fb05612e06252867f00ed) (q (ReplayFast.packedGroup 6 0x167c87d442d885a027403dc62507fe100403d89bd0b9217042e284331f9e3f4c2b7407b87fa01ec43e866680f70ff403d466787fa4a0c88d462587fe0ff420085092236171c2e1807b10fa15ba284c3fd0b9217042e28faf1f5646da0e2c5090f9502761fe9097013a07142168455088e02ec22982212241115605d83fd223a1134110914a844717942ef8658838b10b405d83fd087610d42208221225102ee22a83fd227d027684b81ff085a10c42f285df038a088c22590e50866112405d906720c2196459586db0dee419483185fb013a410401f824324da2154979409d8896112421990611d523a9c010801b013902ee10c8433089210c47c2811901fa008499f81ff0c4a00fc30182210175189687391c721d102ee85290870136090405d92da8447071411189c887e71144a3242238b7a23c451489b8838b10b421885e50bbe008400d83fd164a44748998f931f2207147c29053088a44a432c86f72256088c2de88f1107a3aec055810b048a3ff44b242238f46177c2f583fd12ee29b4563812d0e421cec89741c587fa2c94899911d085a10c42f285df0042071499f811720a6111482d9128838b0ff45928f911f2644cc88e909703fe10b421885e90bca177c1f98021003617ac840822320a61114894865916561bdc896912b0c4a199c122809d000a096c0db85fd038a293452988510b7a1fdc478871b28d1088e1fe8b25226604644c8924507fa2c948409097225609144e485bd11e2265c12d94070446268c13a90fe93232c944e48991139d2c96216843107fa40c488f8f8d2242115c59290509f1b0ff48189125085a10c42c285e50bbe471c32c8b2b20a21bdc0888f8d01563aec41e88f120fe41644bb507fa0620ff421691250bbe10c42f286590dee3e3408b91309f1b0ff48918f8d1f1e008400d907f08fe09147fe8a48a26340c41fe91250bbe10b421885e520b7513432c5031a12e10b41fe843f087a40c482d8221227940c62169097226210f421f843107fa40c482b8b259f0a0464216843107fe2c9429f5031885a10fc21885850bca177c32c8b2b0dee471c81880ab1d7620f442288f1128e41645638215112a045c53650598b72163c87d503187fa4164013802100360094818810f08fe25c4a5d811d24cb25d407580cb1436557453151c78bbe10c42f28659233f3e1408c944ca26310f421f83fd20aa088489a5097885a10c4010801b012610b48989096a27f4174828843b20a54176223843520b9425e21885e50bbe0ff489f905320ba10dc84b513f886217942ef913f0866112432f9060a27f10c42f285df07fa414421e865f20ad44c621684310bca177c1fe89c9226223c422a85bd089610fc22b865f224111562278454a26326e421684310bca177c1fe8fdd1452447422290978cbe4e8a813c2b9075a4d8a7ebd1c71ea53e8e4be928c9f0b008400d808e9f0323c42de4ab3837206ec4364991932226e250fc58511122cba216ca1f1392065e0cb842d137b17242e085c51fd63fb48db442d832e3e047c28ab3137a10b27c0cab3085a065c7d189bd9f0226f27d1c5c722c13e167eb8fd50b3e46da56dc02100360ff4562c46724721192559c9b3156614dc8134abd8232119a559c9c9143f26e42168a1f11e228a641e91971d7612045974a1f832e26cc2c285e50bbe0ff42de85bb0a36163c2ca85910b2628a454e8a1f08ce49f42324a9d87fe4fd2514d2731589287e4e794db12b125f6059909692e71314442442d832e25cc2c289c9085a3aec420883d116e23c42dd854b090a26e2216c42d154e10b40cb83fd226625cc4e489b30b0a1e8c2ef801b016602e44c8897d14a62b2c5388975145216542dd88f1232e470c59781e10cee3944ace95ac885b065c1fe913312e627244d9858507fe26e405980b9132210b42088945117216f42dd851b0b1e119c23284950926046437a897a885b065c4b989c9137226441fe8f911f2644cc3d185e50bd61c7c216858d156e46dc72885a50ed22af4559874b226110b60cb89731392161421690fb2a86163c7c29310885b065c1fe9133136617942ef842d0a361e14233846521fe1bd4114865a885b1c840cb83fd226625cc4e489b30bd616f489388f10a66287c21686f522621dd48944a7187fa4f9250fd197165e19dc3d187f3149e29c41f795ac93230e942c28b811f6219fc2a5888892e70ff48998f931f224a0a3e5c5e50bd61f2c3b4490d8b9244ca0cbc9b3132226e47ee8973137a065c4868537139125d61ff85ad1f4525ce0cb890d12e61e8c2ef85eb09861ce44ea88f1032e0ff438f91470b922a724b9c535139124360cb851b0b0a1e8c2ef83ff0bd626e425284a71fba23c42dc89750b1e16542c985330e72243456d8a1f12e63e8e074849495b70ff438f9147139e39444f0490d921a2b6a54ec1970a3616144e4897592ea16e20cbc197132343944dc4197832e0ff42338a9d132204648cf499187fa119493281970bd61e8c2ef90270e72195c37b87dd0fd227544c889bc9dab0eec1f149918b0a0ff438f913f137226444f089ad08fe0eec1a4870e953b17ac3d185df204e1ce41fe8a9d1daa25f44b8871f21ca451c7d28fa325053b568138a9d0036009406083a51daa2a9c8b78945101e043c75d4ed587fa3b5254ec01b004a03041fe8973153a3b5605990e5210a) (ReplayFast.packedGroup 6 0x119c1e6924907e12b3ea3a84a7095a2a224c0c981094e2aaa54ed5d905f529ae3ff909913c129a61d3905494cf15d4a534a5f8782108252dc6c90ffd28c68528aab15be281452a859314610236010801b07fa02341f98469136527ae0738d028fff1ffc88889eb14d627242d5879d004225ec1ff8495022e001c8db851b14d22a7252cc117000d28ee2209170946f27f434189f2946343a42da444188822b3c52a86831555284e5188a3711d228ea4f5c9eb12ea1ffc36b87ff14ce27244f589cf14d6146c35285e50bbe0ffc2d584950196284c32c811907e627bc52f8a170af25572509c9c90b56284c28d85bd0b560ffc24a8a590232448252cc8f5101a23bc8c980cb0bca177c1fe86350cb61bbc52c8a1b145a1f6c08b8f9094b30f3c2ca819b07860efc88e8a5906ae53ea509c3ff092a032c4e4851b0b7a23bc8c98a130b2a066c1dc8a5a94cf27ac3ff8a6b0b4200841ff8ff7092927ae53589bd036a25643ff89cf0dae27ac216801b004a448c53387db0182298c0599090a2470a444e749eb93d60a444ae51118ffe29ac88885c5210144462d083ff092a00848888ff7822e17140038ff68fff17942f486d907fe1ffc2cf86489f0b00bc12c47ff8ffe272485285e50bd21b648918a6b0a361a945168ac71f030f1c8214aa19f023e123ffc5e90bca1ffc2cf89c90b1e1b64535851b0d4a425c2dc88ef1292448c5505131826a4126055818c8fff17942f486d907fe1254075879b0ffe46dc2c49123035d10061ff83fd0802125c269904888bf117cae14ac7958e2b7a897c5930b2a28ba896c02f071a0dec12c4a6b94d6448c4ba80bb07fa44b42338a8f12da0a4452f512d94d625d4010801b07fa023c046822108c929ae0cb85e50bbe0ff4535846708ca196c04581aea2470ffc2d680f909293f1e010801b01192a864c5938b13c1258684b8593084216ec1b183c711e225844f28fc7143525ee550897b094e2a92890c3fd08d14476531867f14cd2a862528aa0a237039c0da4a5b8786296a509ca27141e0a3c509511593d610b453351118b5600841ff802524ee124a829d45f094a522a1f9c3fd07e64e8c21b844520a50fce1fe911d07e6452a832c43120c9417e1ec905ea1fb1ee41f150fb9ca24e02874d57511e1439e1d8907f0d2a54f49255081830a4202500ca01085a2b5a6dac2051b6928b651689e4a14b15dc2ba8aaa945b10b451647f786a61fda84cc3ff27ed425e2bc857513e5421e36c8214a10b4f6c1f850818f3a523283fc3b10d2a10a2834c3b125a9419e31a879089a3538499184d0a0cb150405d50638b1641863f286952721417e363827ca0b71a5436150598fca151a82bd1a527c540c61dd9030a0ab0d4c92a4f8d874e3e32824c58b09e5410636286fea0630e4ca84950a862b0ad419d874f06293ff619d8f6e9f9f3b3449e4faba376063a7c8d133090242427c6c2b906a60bfa7c2c9f3140a17a42ef801b07fa009406386a113d24de434389452286426445c847d0b793e062168aab0bd2177c00d83fd004a031c3508a5501723d4c8429099107a11ec7c04adb93de2a2405c8a44954312bc4b84a9d8ae22a84932891294d3129c252857107fe25644e789132a8625d49bb8a9d01961a945344abb878a410a536c987085a276a514c3bb1dd927de7d784331fd9279e0a987450a29114e25385ba844f49042da419788a6065c0d589ac832f065c56d822688a7065c22985a11539114e1ef822707fa065c53686570bbe17ac4f38a070776114c2ac855b0b12161c2e38739290227dc2168ad714762aec555834922223d341af8a550e0a0d824fbc5eb0bbe1ce41fe95b713ee451c8bd84c92185281e5038a3d085a2b7c98e829314ad279e4f3858908a5279e0cb8a6d044e195c51489e7050e27aa514c19714da089c32b842d14760a1c5334227844e114e0cb8a6d0b3e189437a85ca844f02ec51441e1844e07820cbcf850b3e29b42f485df0042006c2f583fd004a3e3423381970b9616242c3869901820234a408229044e1ce412d8453159e260414e8a5488a70c042294ac7885a281a0cbc6250b3e0ffc24a8f850bd2179456386d901f2065c3f381ac832f18942cf83ff092a17942f48ac70db203e435280cb0176276c0cb8a07231227927c6c22314d93e1653685e50bbe0ff432c865b0116119a22ac5890f360ffc20084548fff008400d87fe964b16242d087d90b952b1e3ce8a6d0bca177c1fe87e12506196432d818508ce022c0d64a9589524232536c3fd08ca29ae05d89b29453162454a842d13dd11560c28b2488a711041fe918721fa445489d8a6a888311045528687149d110633f8681149102ee22a8a29086217942ef84410cb2115421880bb08a628a48cf844088ab28a405d84310042006c21a844708aa024a229c3fd223511061fe84412242114c88e4441888210ec8944a2981760ff45368ac7044228a2753c59d0b952c962d1856e958f02ec1fe911f14da08848a88449229129b605d8431149b008400d8092945328a4893843722ad28a621e84332269268eaa5894488b341242218459089e44824c8c5a70add25de21a844120ad1fde1d39490817702ec3fb487d885a27ca42ac9e9016629223fbc3fd0fee415482f843320d11fde1fe87f7087e112c88f47f787fa449c21c91488ccf16541df92a68c4b)))) (q (q (ReplayFast.packedGroup 6 0x9e1f7822a804303ac10a401b80f62724010801b159e425c1ff8007042a032c24985a50b5603ac4ba80270a7e02ea013ca991a6e285c5458a910a464fc200dc0210bca177c056865f07fa009c00d912b0186001401f8603229a02b4010822120da10e402e8825013a256484640c3843602b200dc07b0bd2177c34e86a1015a1bdc010801b0176009c02b85c120ca14fc2d28400804b550c28b401b803600940638adb212102b62f485df015a1efc34e40ad804e008400383fd229a45ac8959163086e1efc056409d9512291400d802501864af44b640278446027401080070cee077c0f181c507e6009c0bc82190009088e04e8021000e19dc0ef81e3038a29341f941e38fca1be20efc09d0f7e110204ec67700f6001c0ef86ff0fca078c52a809d13d1078e03d81df0cee001c37f87e503c62aac04e89f283c7077c33b80070dfe1f9434389da83bf0084111402780421efc003916507fa009c89441c5948a2a243418a8e804f110433b85df00361b7c5528a8f149e10141218ab7000a4ccc0f140218bbe006c1fe86f10ba611a401080050432077a010c5e90bbe10b434e86f1048e00841fe85d3085a1bc4003801b004a1f6c01381c5225245941218a4f14ae29243558481147e422c10a80eb01850716013842d02f3090c3748a4e804f174c2f485df085a1a74378800722d6458c01386e31595009e1fe85e90bbe10b434e86f10ba6458c172802108d211942e088e922da1ebc8db83ef22121df40e2800280430ff42e984650a3611a42f485df085a1a7437884310b8201ec4e4802700420ffc2f5844112ba0b948a6912b22c6180c3f5885511d245b439c84c309b614cc2698ef721021f2c44b8179000649bc47b90ca91d31e0c3ba910907d6000a42ac00707fe2b5c5538a5311d2163c24945d3885a1bc442a83fd08ce174c00285e90bbe1a7400385e50036009432d808b0186273c4c0908e848f006c1fe802522e2031c7c88247212125762f485df0d3a28ea42ac8550a36006c01280c30de201ec4e485bd11e220f44b3897112ca3d4c4ae49678bd2177c216869d0de201ec4e48967276e261c05a89f2930f28dc84649678bd2177c216869d0de2001c5278a49211e02cc4f448e78b264ed242ac8550bd2177c216869d0de228ec2f485df0d3a26b242ac4630a3610b4378807b1392239c0d280cb0b7a23bc4789193107a21543ed896690ab425c2208a2d0b2a4fc41b1807713b510b637887bf10aa1f9437b801b004a031c4c389b9132e10b44ed485590aa1bc400d85df14e2077c0028025018e42444c0c241132d21563df89810fca006c37885df0cae077c002801b004a031c848824110aa25924d6c0072a864e424c0c9810f7e195c7e349818de201ec4e483fd08ce11a428d86571542006c2ef81df000a01ec4e490991302080c1f78201208d26065098593147925ee50d84a5144d1bc6003821501960ffc24985ad0b56163c378851b00f6272484b85b911de23c48c9883d12cf27845ad8a1b13ca3d4c5054961800e0ffc24985ad00f606ba4acc11711cf006c012887d818e04723dfc0070bd2177c38086fd0fca1a82378c3fd08ce119403d89c90042006c378923912f51bc6003821507fa2af22e0c007264d14260178f511e8e131c7b0445590121ea2123c2471491065e0178243000902361c68f8480f71894003c509000e21f4555400788aa142403d808d1392065c2f485df00360ff401285c50b8206ac06080070d424f748db86f1017202cc4b246f187fa1bc4775847b1dad1156284807b011a27240cb801b004a17142e081ab018225740038a050bd2177c1fe86a113d24f7434380b51dd646da03dc07b08aa27cc2c285091555115603d85810b061424502407b935a1efc4ac807b08a9001e0108007236e0dec1c687ff805e095a284c08d1392065c2e085c50ffe008400d80250f364c748db80c7000d01ee04689c9034e1ffc0cb86a500f61424473853514e2281c1dd8961129a20f44b3847d1371259e8f5898692c34e2c3e285971441239e54c8a8913de285c23e83972716524c0c8445591ce256422a8ac692b31b143ff4455811a272422a81ac91cf1efc4ac808d1392261c1cb81970d4a26e42518e23136620ec29a89491386239c4ea47bf811a27244de81968de3065c76e8edf0b8a17048db408d811a2602216c0b92b19023652d86f112ce10b453586a5212e2584210808d078a4452378c967085a29ac2c987ff21321a9437a86f30fca0fbc85284210b760d8c1e288ef11e225248cb87bf0e8a445485285b1003600940608a0123b2459c28d8a31013a1ea44f9868713d102361e681850b5a259c21685b10ffe17a401385eb004a1e6c1d591b70b16299c3788695295608f41c795470119299e1d5879b12ce16c43ff801b287a299c95094ab05ea439a533c9670b6217a4012823d071e52ac173924a9317039c7814981935a10b453586a514ce26e2216c42d12cf25d44c58a6b0b261a941ff938b078e2544426819b019612542d291bd212e410a216c6a514d610b43ff89710d92259c1e2857520862b3c010801b07fa146c562442d8ffe129c3648a63085a0a3453f442d8d4a29ac2c984a70ffe1b2453183c50f8a2544426894d107a2b3c00d83fd004a425c06089f3085a4edc4c09043236629241d587e50a36487c34a825b20fe) (q (ReplayFast.packedGroup 6 0xfa60178f470dda0fa475284338222126c7c743e9871a0dec01783e90267095c00380410712159c10e8e8f00d20244970813326bd0fa60178f47040a1bb41f48ea5086608746ab43e9805e3d1c22b80311bbe23ac37992191f42242430e8e64807b024c03c802f071a0dec3cd879d04b200f47a38f9b1f3e06dc2fe8243040a10ec6f18de51bb2290c6ab8de10cf60874752861700623ea4475861f0e8e0fa221dcf9b086722acae8403d812600bc21d803d0c32111c21985cd000a574c33145cd800e10cc374802f0f421e7c23d84491ca6198c37e8f610bda18bc7b287751ca910ce017838d06f609647aa8fdb048611ec6ec84331f79111e00387a10f3e173201ec093087600bc1c6837b04b2111c01e861f2ba6190c23d8dd90486185c7b246438c2e3fa2223c079005e0e341bd825901263d547ed824308f63764205c44711563fba01ec02f071a0dec12c95d30dd217ec0178663000a11ec6ec82451d9e00f410882951d3a046c5b6403d805e1e6c32191d1121200f48f38f1108160bdc261869e8cc71ba42fd803f04864f7a21dc02f0f363f7c7ac8fff0dda00fc3018205089210ec33189371212479c90c8ef7038e130c163869e8cc7187c30b80028877001c7ff802f0f421e7c30c90110876173630d85ec887700bc7ac8603007e1e6c49b890923ce48642718ef7038e10e63928e6c840f0914767409380f21e6c3ce93270dea024a066c7290cc1024e1f787ec80f3081c7e980792016024c3318ffb0de23cac0178f6908763ebc30184350f32225c93787271d8613242b3855909da03342e683eb1e8210e472d4727906e185c816466380f2402c103843b01261bc40ff85590ace18b42e692dd09e614f221dc00700f2402c30481dd8f421e7c332409380f2402c103821f1fa601e4805809308763fec31681dd13ed189e3cf879d0c561da2049c0792016081c3ce809309ee087cafb8d9d2bd63662049c09300f2402c10385cd8ac2159c06686170a31138e01f91e724323bdc39381c6812701e48058207043e364a03cc2070c2e024c761902d09c601e221bcde50e9a374a03ccfd3000e1114310802f1ed217dc31a879f00f24b1473285cd0dc61ba481288df203901e6222802f1ed20174018890f25c601e40888fec8127138c103838d0706024c033821d0642025c970901b13d64b4a049d02d1fa615842b38f410a3214047e98207043a01a46c98093086e011c7d744e3805e08147b4420b8d3e130c77b42078cc6402c10384e30c4e3b0c0178f6904163f4a331c20709c63e2c0178f690c4e3b0c1bd83890cc63fec3cb902905fa0b5471284431fa51e5e00387a10f3e181c3324663800e3e2c3df820709c6189c01787a10f3e0dec1c487b905fa389431685ed1fa61824aee44e39f16138ca2b902d0ef21dfc81487b91ff5138e7c5802f0f3e0dec3cd879d0712402c71687832bae3fec814876b0cc6176427142079fa6001c3138f8b005e3da43d0838d0f3e0dec1c48207201618b42f686070c12181481a90292bba407412c82d50486372a103cf8b005e3da43138ec3040e00c43cf856107061e741c48567088a17dc3cb8f41066637b440b9219120a1ebc0e34797805e3da43138ec30662575c105462780d23e2c31387970f7e00bc7b4820106f615643cd83890ace1ee481482fd113a08843d88d7d1af613cc6bc47b9805e1e7c1bd879b07121ee23dfc02f1ed21e7c3cd82c705aa534481447b98c0e2a74a6847979f16189c3d7879689c74b0c27182fa8f5f00bc7b4879b058e0b54169902910d23caa3cbd00b0c4e3f4c310802f1ed217dc7c582010f361e5c97c8faf007e10dc0e38859243248744848ef70c86135426186db103240723cbd00b1fa63e2c017837b071240a417e87831c4a10f47f646278f3e15843ce8567221e3fec7e9843b0c4e3e2c3b9902d0efe13ec73146279fa63fec2b085670c4e3d0221dc43b1fd91bc60ff802f1ed2080c7478ec28c4b12e429884ea8bd7001c12e8259013e484a0c4c00707a20ae4382933903123824a658dea8bd30e141bb82fa8557081412082aa8bcb24b400245df97c62fc41a28bde8ba7001c308935c8b83006496844e189c21704844847b2105170623f8481224d13868ac909308fa44da26dc36507c5134e1cb95b088a71d2c9b6407b919222d2003c00700f6272200dc5791e2a1ee40e240078b62006c00381b48883039c1eb91f6887314048164007800e189400d8975036110b63cb826b20850ffe2d087b4838b0e5c76a401b87fe110403d89c9085a10e489785bb11de25240e289610036001c2298a2f1dca4a3c507445387fe110403d89c9085a10e489785bb11de25240e28453133a3b944f0445387fe110403d89c90872006c70389e0888301ec84b89c8887310e43ed8a6c8873001c9bd41c5838a273a1ffc42d038a01ec4e4800707fe124c10a85ab0b4a032c21c8a2715a627f45608b5b0af2464c47790f1159510e603d89c9094a2584003821501d6032c1ff84930b56163c21681c512f62abc531919116b510b60d28960880316bc0bc4317856a0c5a061c3c901850ff62c98ee487e712bc172c3c52b75091e1e794fa844714a49dd41c5838a29b20f1c59308a5077e11390ac838b006c00386950fca1bfa0bcc7db0f75030e1a984608177169428c40ad8e3e138204ec74b2aed) (ReplayFast.packedGroup 6 0x3b2c76481b78252010c1384197a5be3bf41788efa813f001c017856b0ac215642b38f431e8e30b43c385f50c4200141078759123e057c4838ecf1e2249bc024923300c23cb477f809f0019047e7928f290c3e198a083d5cf006103fe34f92c109d903367bb82d51fe9020e7e482d51ee1017602e80831b9a19fc6e740838d0e1a04715405d9c5e37443418e3a806300c40008079005e1e841c6879f06f61e6c02e808329a20334aed86f704b204cc08f80ff020e01f42098197000a3dd416a8fe4832f065c0db844b03833db416a8fa4836f1e6c6cc8d9b1aae1c841219010832f00bc7a38f59089611ec6c74107805e0e341bd82591aea354c083843f1f82090c7a54133800e51ba07fc11f005e3a8474e813301fe3af208fc02f023e3a841008e9c823f00bc101820d1e8503363cd879f00f2000404194d1005e0e341bd85590f3a159c08f86090c0a13ac12c80cd0ca61fb43f581ab0296031403e809117f1047e00381dc8107001c3d0879f06f60e2481a866480fb00bc03e8f431ec20b5c788407da4f60b5416c8f1280bb00c403c838d07060174316822125e2025c08c827d0dea198202ec079000215642b3805d0b921ee42a0931309e601a411087b080bb15842b3805d0a22189a02ec00107060e24199862d044250d201cc02f1eca0b4c7944031800200bc1bd8389006201a401c805d05f64cfc0178f55071a0dec773825704822fe202ec039006200bc0348f551ef608040038043005e3d540db838d0ad6023c08c811b1e1248547738fdb1b6e026c014803704823ffc08f812903823cec428805f0fea0fd44d78f9a807300c401780691eaa3dec10082d300ba3c8c7cd8075008600bc7aa808f02363b9c01c8fda80bb00bc7aa82d505a640141ca8f22806300bc7aa8f7b04020dec1c48eb1045600c417e900505aa35d4af7802f1eaa020c6a982430482065a018c02f1eaa3ac4018822b1ef608047de807d00ba084c7cd860305e620947918ee705ee402417885fe85ef001c0178f5500621e843cf86330bda18344298ffe80fb3ac47de845f088601f47f74213805e1e7c1bd879b0712081e1ca861305f61cea0cbcee70ea63ffa049d26f24e101f63cf879b0c26578203ad5d300f900f67738edf087a3b6a000c0010ad615846ac803d0002011cae64001807a020c0498079005e065c1038001000a249c7aa8f591d3a3d2c088821100ba01d401590ae80031e74109834b040a379417b8909120e486493788eb000200c495a8ea885ef081417b8fdf1f6a1ba43108e6485ef0814376863d0c8e39943a486171f99084e7ed8fff1d623ef408885fd040610fc733420781061e843cd860f0d361bcc9934197810600bc3d0879b032e183c3a9869b0db61bcc10380051eaa3a747a58ecf1eba0844499420784823b9c76f8e951db6044424d4197805e041c0998111032e3d647ff8fc10dda126a0cbc1330122013401782430dd63d547a5821100ba42ba099c02f1d3a090c75a4107832e3f7a06bc5c90a2502460178091040e3d62048c24304823baa041c02f071a0dec12b8753011900f6049802f01063d547ed8f9b0c0600f411f80911d62112c08882031cce3ef2048c38d06f600bc099403d8126020c7cd8fdb00f2102c0498083007a01e406b88ab005e3d541018eb103fe3a3c79180691f360e341c185590ace3fbc27684c91bb60a5c120827f01223b9c70586f3020e09f206bc09301063e6c01e80790f421e6c45586a101263fbc0178f550c0600fc2ac879b0ace18349e89005261e131c44f8807038e398472f40919fde1e842ac879b0ace1a6c9cb93d1200a131c72e4083807a01e401787a10f3602440028f93007e180c10280831fc2035cae990ed1212479c90c86a11dee071c30684c31fca39842718e6c81af00bc00282051f2600fc11f88eb24322424ae990ec81073e4c3cd86f301ae3ab4041823f0bb5020e22886f3005e001401f87a10f3623ac90c8699121218347f280830c85035e109802f071a0dec3cd88be812300f403c802f071a0dec3cd83e901ae024437988bf0427084cada810780824bba048c449005e041c7ae8205012210ca083c6ed005e041c17b81ff1d1e0fac7888f650ef622ac7a842f78c3a112437685590ace0bdc455850909d608746c842f7805e1e7c3cd860d0e721cec26182f7127e3c42083c61d08921bb43d0879b040a00e473289092432175411f86a10c1a041c9339412820f17d401f843881af01e401e83e9089217d4376802f0f420e341bd879b01ae095c35085db0c1a1bcc0838033042210cc30e90ed09ba242476784399de6486421c81c6886700bc7ae80391ddd041e0838eb881af01e401e83e908921e842b585610f3a035c0838eb90de61924a3f4107805e3a74102803f0bea1e843cd90ed1212479c90c8ef70baa071c11f86a10c1a10cc75e40d780f200f41f484490dda00bc2b585610ab2159c01981110422035c08386f31eba17c4616410788922dc408b84490f3639a40178eff020e439467d40d78422044403c84490dda19dc19a87a10f361e7421d8d9716e239a473580d728fe079471f83ef0782393c4608cfa81af15ac2b080d688771bb4088849b0422112437988271f8910e68f38ef70f3610ce271843887d300bc7a383e904823b5c2198ea50123010408d8090886700bc7a386ed0865))) (q (ReplayFast.packedGroup 6 0x222a2f6c6d3042a054c3528e9e8ba710ec3d945cd8b2210e2284c7610eb6018227ec0ab237113ee2ca936089db164c2b988091ec5137611984dc89c708cc8fb84dda382174c12b44d18b421f841e787b2899319dca2744c7872e3eac0e244b189de21fc275449b897247c2246c5a70f69117e41e919723f646bc3d344578fb20ebc28b44558b4216243d9843b0d4d11462bf813f09a1112e36886cb00c1111e190901a84a30934128838e888718ac3898060887f24948f842f98bf6112c17c443d8e6a52fc999443b8c5e47a43358074887315cc2dc4437929a254441e884d033610ce8fd882f1d7510be2ca92010b6d104e2d584750d961262205c76f239e1da2006c04d20461094309841c800f001c00643eb800e3c32161c00705850fa600391948707001c757434b800e566219cc00724750c5e0038d5485ef001c67542f3800e385a178c00723910b660038ccc85a7001ca9842ab800e5042138c0071abd084e00393fe8417001c7be4209800e51da103c0072865081600392d681db001c0764203800e48da0f0c00725090776003900083a3001c76340d5800e03520e3c00726b906de00388de832f001c9b7415f800e1af20a8c0072791047e00393be820f001c9de40ff800e4d7a066c007265d027e00392928133001c9434083800e495a03cc007091901d6003815080c3001c2f64029800e00a201bc3a7210900c602281e0802315dc2c98eed0b720d8cab5400f8aee164c22a4001806218d4000802f001e08ac008803710524bc201bc0310c6a0004017800f045600442b5856107060e247498038801f4c9c034933f005e0e341bd80790f3a1e84008947f0de609643528037001e146c3cd80911b8637646f18de50b020f1482185c91bb900fe08c819d28a900de018803700d218d42b5856100ea011c67b4037869600c2008c03100220d2c0038079000200c40078635005e004411593d50a361e843cf837b0f361e741c48d991b3636742e48d950aee164c9dd85b91b0223c40f991970bda22546ba95830a81004603c8031001e00dc03495db0a3600bc1c6837b07061e6c3ce85c9267e1dc42a08257002204640d2827d0d4a1bcc0488ddd1bc6379469485771f010046003838d06f600bc12b80690f421e7c2ac879d0ace004404b808f03d2079402385ed0ed613cc30680911bc210dc2588dd8807b06bc01dc19d0a3100de03495db0db6098c31a802f0ad615842ac856700ea011c99f808f007a03f41558c2d087a0012007c0310002018401f8001005e1e7c1bd879b0712081c003803f0002041c017838906f60bf4712807d00a200dc007806f2335003e083802f07120dec00082fd1c4a1e74737800f0ac20e0c2b3803b0a260ccc7318e410eaa0ce47c4403b8ac21e743cf8567120900de003803f0002041c017838906f60bf4712807d00a204d43cd8e6d0f3a39bc00780310ac20e0c2b38023006e51dc6a2803b2bee3d6c41d91fb19f900ee1c181070ac21e7473780010712159c28983331cc6514c7204039a49a0ccc0fa403783fe18d4acd93d4801f003c01b85670ad600bc2b08559185a00e4000803100c2041c01d87450a1e398a01dc007001e00dc2b3856b005e15842ac8c2d007200c40008061020e1e843cf8f650c6617b42f788a6807300bc27b84fb09fa3d943b98f2c806f001c000803100c200fc083802f0f421e7c1bd85610f3a0e242b385f7006e184c1ca85ed05f6186c31986450a1e242490c80391aea389c71081c703da00ec70d87551e5100e600380310bee000403081070f3e1e8401f80370c2617b41ca8633001e00e404184fb114d020e7b882d31e3500e601c8f88806f001c01885f700020184007803f020e00bc3d0879f06f615843ce83890ace0bf401b860f0bda186c31986450a1e241c7318d991cde3894937859703da020c9198e4109f60f0418b4037805e0e241bd800105fa00c40308107006e3dfc80882d51c4900de017838906f6000417e80310bee0184007803f020e00dc041807d0c424b14028890724de48cc04c81471e5d026616a81471e7900de017838906f6000417e8107048602346e5400f807e041c0188001005e15ac2b085590ace3d447bb85f704123ee403092c5121248643e88f1f072a3fd4066800f038600dc7708753013100fe0838031000200fc7cb802f1ea23ddc10485f70f3e1e6c7dc80611ece4b1416380cd1212479c90c8ef70baa130c3a0860d0133090c7f9403f820e00c4000809f0bee018401f8f6d1f1e082431092c51212241c487921924de4b8c3e892331be23c5c7988ea5008601bc047878102363b5a01fc061007e3dc410286210bee10bc962815f1d4224244838f13036e49bc5ff40618f3e15843ce8567120a240a01fc5f70f3e15843ce85670f0e082404c806101fe10bc7e4811f007e17dc3cf879b23ce486477b85d5038e130c16387410c1a090c7e040ff8bee1e6c7548ebd1ece4b14163890923ce082a030c2090bee1e7c2b0879d0ace018407f811f92123fc44828fcc81ff02647e4803f0f3e1e6c8f392191dee17540e384c3047e0b1c3a0860d03a23f02030c20920f602643c385f70f3e15643cd85670c423d9c96282c71212241c8f3926f1dee48cc2618061032e3c9c07f87410c1a047a0cbc1b71e6d01862fb92c5121248642ea823f120e49bc48f8061032e) (q (ReplayFast.packedGroup 6 0xdd415f82c101fe138a3e7c3d1046607c43cd83b10f9e03fc0c394f28f9f0ec43cd83d10466382491784e281830eb406047cb868a1ce23d8c13f098d09460178250887b162c21e45e1877e17820e0c1c10f61114e2c984528f7f0614a1147b98c6648c23b9c06925cd1896139877288b3161c22c43398fae0ce2305c3a923a907ee1ec81fa8c07161c31241478092051a0e4c603039107861bf81e08063182c01847b1805e3d1a3d7c02f1d391e660178f548f2f00bc7a14787805e3da218cc3d106310e2e1c590d28f030f643e7477ba04250da3bad56f20e11dce31892f48707082c1c1477187264f2a169c3d505a51dae30295128923181424842e3805e0b8a3acc3b111fd081e1ea820683c30e340f047498b4e14243d947478b4e05e61d583cf02f11d0625c873b8a664bb20bcc7db0ba605e239cd0fd0b7111563ec84548e531e6ca3e4727a69e2232378c3d9071d1bae08b82568d7b1604a99469b9e7e2d6a1b7c74d06dd19ee05586758b061c3a332c3b120b5198e039812c8c930e7471146478a6a1452322c3970b06063a2afc7190abd190e84e82fa8c7f1f74768463d8b424e6a31dc74523e1189e1cc8fe70f4d187e1cc834520ae225230ed1e121e1185e2918c888bcb528c1f145e182ba185a2e3c83b1ea510e6294843887c314c41f045698aee16e22afc1352331155e2c987c489d31f8c16f44d587c624d43c7448d8b2a0e8c5c04267929220cc13387c488b314dc16f43eba386537a1f0c5871d4d0e263b28260870f0cdca9f43398d160ce435385530abe47a41bb867486730dcc1bf91e90aae19d2182c1dd10610bae3b0848c85530cdca9b41fb8d8e1f520e8d033205e40e40859076838702d40598ce481ab01ac489409196fa2cd459c867f167902360e185630ada382431f826307be08fc0e18e09011a0f2c99c8233074e0e1ca6581d107e2024417f82fb03960f8406a806903124acc15487f9296e0c1436b92b30d4a158c2b4818503f60bac6c48db30e9e36f2182c5630ad2143c2e484cc85d74acc0c282eb1a3a1d3469042a98ff2015c75f90071f963e1c222862109aa1ba448582a885d71a942b185691d3e53ac0a98519060a2ca41758d86860b36c4175c72d04e107ee6688cad198a3a7ca2981530a32332a0e1c08d079608cc8d481c306720f2c1d380910386094c180823323ae18340fd82e901f2045c8d642e9838e09f20fdc1c301220f2c1d383f103f60ba412993fc85d30f2c1d383f103f61f9c17481c3011a1c148d4823323ae4ce48c68ecd05d64ccc20e81d70096103421285550aa6074418292a3034a046c07f806f08d2146431d8c6b0a8238e486741fb83860f2c04691a9046607ec19cd18d03ae012c1f54305a53a007468141fb8122070c12983010c1a1c6433b82e901560f2c04691a90e0a08cc1d391d726720fc41ef86990bc219ac7808b5f03a2032c08b9487009a3de447e873903f604b40d485c70fc24f0c182947b11c62e9c5dd885b28a61d34688430597ae313c655885b28a61d3474541fb860a06a42e387e127862b84a3d8b9b16d207ec5904305971e51ec58742e9838602ac1e58233074e475c046933907e21f943f48f7302be04b495581d1022e37cc5ba8b8f161e1c6433b947a8387023438283cb235208cc1d391b904ae07540e1833901e2340a0fdc85b28a61d345c641c3874e08cc12b83cb1aba18448eb827100da4aaa048c233011a0e9c1e5809125ca38241c74091879608cc048918d074e0234174838f11b648f2048c049011a0f2c99c823303a20e9c33b866b00ae475c048860f01310246046867700ae1c1412980910bb218140e181fb286a11ac0948be504231164809905d12ee41420fdc0910c0a070c7bc811b03ce0124232808e838708cc1e583a70122181434b85d90bde023433b80570e0a012499c81d107e21bcc129823f058e098c2e4814903863de408d9511035e028c3f585af092d070e2e483df03f650d400e846901fa04a415388672432070c2f2898d000904a60948211041e0834822421182524364108903e8253080482540918796023433b8057235201241f5408d874e0e243cd879f005e0bf4048808d0c1a1ce41d38389005e0bec1e5838d0122095ca6582fd011a18343d0879f0286189a048c61d074e0e2401782fb026a0bf438c87a1071a1e7c3cd879d07960fc409481a90b921fa49cb83050e72051427481430c4e024430f8cdf160a338466c80610952138473d8f748c3f03cc6fd8b3d1a5e37bc6d5883b1de10c163d08389074e00bc17e879b07960fc409487e9272e0bec09a87190e6e0c14048861e8253187406283a70f361e741e583f10fd60e9c1c4802f05f604d417e879f0f3604a402181450e7240d430693d50456190a094c3cb074e18741c4802f05f60bf43cf85610f3618f40a18129035e1ce40d190350c1a09ec37e463d879618741c68645035e18f4076827c8c8b0e9c1c4802f05f60bf439b81488c8702446b08d631ab64dac660463d8f421e7c04c46278132074230ec3cb074e0fc40d5861c8c3f2e840798c0c8c3b15ac2b0879b0f3a4ddc3f54305ab12532c18240c1857206243cf802f011a06dc17e401d803a0054060461982ba0cec3a783bf2341185e28f94308bff2a1c0cc45fd8b0602cc38745fb8f2615f443745f58d4a10822f8d50b1eb6) (ReplayFast.packedGroup 6 0x16142be89f493030eec1cc84c70abe17924bec58507ea0fec267871f13a525ee4d581a912ef115c4c4496987ea0fe4254890892cf168c2e585551226067428849378302259a2c7c96900f2260a22bc58f08ae2c9449b497587ea0fe49fc858312f924de4ef8937136d25b64cd8705134d171e2cd879503060fec1fc8985139a160c98e88850b8e265249bc457126e166c1e3879503060fec1fc89850b0621bc4a6896c92e30fd41fc86df0dca120a4b6c9d3263627024b3c3fb07f2160c05982c892cb3d4c525495d83060fec1fc8551109e066249bc59b124f0f1c2f680cb1187066c42d884d0e8a254491f86bda69651822fdc39927c5163e46189d90b1e0f7c2fd89bb0d7a16644e0892708b11af64ec88c30b1e274c48789368bf71e4c0c183fb07f215f42fd888512763b044e945fb8772166c2cc89df1382274cab1833f134e0e24a0d899b051e27322c7c45712ba26ac0d58957130a17ec2c7859b0b32277c4e0896105be1cf406485550d7917ee1d2857d0f26060c1fd83f90bf62214424883b12764d848fd93a51d76266c265899501561eac33b91d892bb25744dd49618fc2277a4aec459135625663f481ab130a273449fc95729b626da28fc9c10a3e26ea49bc3990f26060c1fd83f9110a222c49d93e30f0a503249ac4bf0895040e0c183fb07f2154442788450336040c0c8491f8b36247a499c67f165d230e22b83f71186454a484c67f143d230e48489c113b2274c46189ab125a249c4dd492d87ea0fec38f857d24f23b02493c9ab0b3a115c25c892d13be1f744e68927053626541479365133524b64ec89ab0732274c3de8f5b0fda222c9f195b10d620cd41a489a71342263c32b81e513360a341408957132a022c7bc48c38b3a274c22b81830fc21fa44ef89cd0b36230c4dd84b91eb620ec0d58957130a50847cc899b29d62652493c2a512ad247e3c983fb07f2220c5b989510dbe1f12484c9d313b22424487c5851309242e15289cc8a87150c46a91f89213060c2cc879307f60fdc1fc886f1106223446889450a061d143a589df09a226ac483c39907724ca222bc1830a3614d429b89c113a626ec2cc85e1134e115c4ec88c38afa230a22bc59903060fec1fb89070a06234422b857f1309241e3a2874b13be1f6479049058e3e15f426748c387ea0fec1fc87930e3e43cc461445787f20fec2fd89d90b12231c1fa8545099e1e5438c872513be115c4d049038b524bea47fc3a7251123de2d5940891d7073c329822a91d31cbc03040ed81da068a46fc2d9245922fe25e82088d4708cc1ba82bf04b2470402580288bbf1a8c2ef4187830e32c234dd19312921a6a455c869114f478c324489f839650ba0f1c58103c515161fc83fb10dd150e2a285430e96140a03bc3a500ed227619f833b1855225e61c833718bd21fe2c4841c8093012471481488eff0eec1cc93550aee0f8c3bf8785222655b2435c5bd0b76164c2ca8d4f0a523522434c57503c5219e1f7808c8cbf181432f4859857255ea42ac4af27611276335849c90a70864929432f865e145a120c6b704824fea41bcc3f17f60a0460948318cee4f5a417c0e903691a9e7288ed087030e042b186a6905319fc460482787be3702412c5870a6e172a40cc6a52659205e25795b290130eb48e74807a22647e23fec15329691fe6856884309a5144e25c85310a251f461eb87288f6b073c36147afa66a4d043da432d865a0c9c1c7409b80be026c3fe4799857e4e4a3cbc555279a1af648989010a2111262d085870cbe196c29b87dd0b950d3e00c801502f90a9e090830d02c9061e65e8f63196d03060c380ff1c1101f61e8823303e201f48fb80c10fa21a943e781e5054e38241c783a9069e069c2248bf5173e2fcc5f18bdf17da183e1dd85932a451126921834f87a208cc0f887d100fa0a9c704838f075207945f184490f9e07942718bf326ca07945cf83d123ee03040f887d10d4a07942b083b9060e3a7c9c5882312a2543c41d888b109a28cc51a8ebb23f607145ad809b024200d41a7805f21bd15860f28bf489c707945de444987a208cc0f887d100fa0a9c704838f072247dc06087cf03ca11242718d23195a346c39083450bca0eec9b28d2489c70f4411981f10fa201f41538e09071e0e448fb80c10d4a1f3c0f283b926ca138c2b08d7f146628d4661859b0f8a3a7c411858512a220ec49d818f109a3b040908b5b00be10da2b0c3b90e420d149f185e5111653b466844e39afa36fca6086b088930f4411981f10fa201f41538e09071e0ea48fb80c10f9e079468f8d8b1ae6331ca7893651b190a9e1e891f70d9202ac3e781e5054d0dee25294a6854f2fcc1538bef0cfe2f9a153ceb3173d062e6da800480fb44b43d083d123ee1e7c04c860506f6138c03e811b27a901f61e8837b0f3e138c8fb912d036e19dc06087cf03ca062c03e41c185b23c6203ec0ab0ac20a9c03e81470346348c7598cac83170dec1e8879f09c602ac89687a123ee02643078605036e19dc3ce80c103e21f4435287cf03ca0704153839300fa04d40a383330e8a062c6df8eb319a1062e1dc859b0f8e253441e91970316332435e8cce854f35f47598cc283831e7411f8263038235fc6be8cc329d635ca0e0c02f01fa070408d82a710ce21ac90c92e30baa1e5c3cc87af000a112474047d187a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40e3ca83fb07ee0fe42cb874b11a501ee03d895703560aba03dc9b7020614c403d89ba85930fd41fc80b30b06121203dc4a30206146c03d857b0a56232c164897d06190b2650182c913fd14ae25183f507f222dc24280b3130901ee2bd82af0206146c1fa83fb07f23d7c76986770e3201ea251c4571362128c4db430d8afe0abc081851b07ea0fec26787191da62762164c3f507f62412081c103055f0bcc4d54103936e167408181ab055e17c42e389850be206ac2c182c91162255a164c583030206ac0d483fb07f20c344c1897f12f2257c3ca8f5f263a166c33b82c912c50c362c181a907ea0fec1fc80b3090a22ec45b88451c4622644878a2b0b362b72157c1ab0352040c4db8457130a06042c18909055e0c345498a1500f23d7c54b86770f2a166c49b42af87ea0fec1fc897f0b1e257c7af87950b3619dc157430d8b060fd41fd83f90166121445a88bb116e22b44228e230c9222640d489890b360c3456a807915b10c361fa83f70c6e116c295896113b2151c4d04103835626dc2ce8457123e0c342c1895709462a343f4948f0b9606a42c484a3142a2a4c54b8e710b360f1c1d28102861b0c344f6490f8b12172a2e3c4570b8e243ca4b8978921f128ca4b8a8c8b8f01e42e39497159a25e44fd88b187ea0fe47d14725a3f6161487a45f18fce25644ec458f85e6115c4b7895b0b1e247c484897e8b8f243c50185831551168e8cb883d23f6157c208452b8a5626ea2d0d5b105360f8c19a8345051e27644d389951342266c1d8818889ff13fc79c42f385e626da245c58513010bce39289cd09160bcc274c7dd0b421b14aa185ca89170bcc392848b0b0e22c42d184e915a1168e458848b05e61c9422b83bb0b46171c5468a2512ba2b244968abf0972259c9998a6f0b3a0e4c2f849678f5a180c4d7919892bb171c458848b0e4a0f842a38abf14de40c456445c79162122c2c382f309d1168e458848b0b0e0bcc2d185cb0fc6171a164c0b9059124b62928966916322c44ef89d9125a166c4c4492d8b0226243ca83fb07f2060c441886f12a221249c58b5b12171a949f748c58a4a274a2e3c4570e4a2a340d389fb12d225e2245c8b1091626ec22b89b10a56274a245c9bb13a624b44ef87251312171c4ec430d8946256a179c30d13be2614485895d263a172446284570a7a26542c183f507f202e47a98841116e122c33b82f292bb1724462851b08ae0fec1fb89b1138227644c289690f2616040c08957034e26242cc895d0a8a3c8446887450a0525761dc895c92d3128c4ba495d934e16640ae895c92171c944e648c58e4a273429889bb0b3a0c3428d89d3125a277c4ec87dd27324c744cd8281132922c60d388b08a3f2b2455a892d15990c36186851f1163255c4588975130922c622b84a313610c36458830d0b0615ec4fa430d9162166c0c183bb0f2a146c1fd83f9110a15144ae883b111623144a68f3912160fd41fd89ff157219147a981c529c2133c09a8a51066a0c345398719075a4d5c53c490b8a360fd41fd89bb130a133c3bc81c49163146c4b4472592d622c42bd896d1216064c392496d8a3626ec4b4c53112d2274a458c96b0f2a0fe41fd890b0b36060c44288b10a8a25344b8938a80f7120c03d84ce8afb0fd41fc857c92d7115c4d884a113be26141fb890913b21f648a7490b9216261248fc4a1095225aa485c98912da242a484c3f507f22422485c1a712ad1c9639289b7130a115c4ec8b25123e242c3ca8a9709420fdc7d9491f8b36277a485c58303060fec1fc8883110a254445889712716277a444c3d908a91c9622b8725121e0e6422b83f507f2242c4f689f11f6219fc250888892170ee40c18457121619fc4bd891f155925ee147829b08ae242c33f8a4714c24d94152896e92170a6c0c183fb07f22dcc2cd82a5051e242c4bd896f155a263e5309365148d25ee1fa83f90942287a485ca5d12d62a5c9b28a428e4b0fd41fc8a151432278c25089088a3f069c4c4445788ae26240d3851e8afb0e642c0857c8a3f1c9428f84571216257c515858905be25ec22b87e3054a2892485c90b12ad261e20b93c29217168c39289870b12172c3f1890a930f147c4ec497782e61d9497f496d895225d2481c3f507ee11dc481911f082e0542392c51f12f6146c29a8537130a274c39289698776259c4e0472588ae0fec4ec89df137626241ed8455075e2684228c72508a1259e1fd83f70b2e1d2ca5e931a8a3f147c29b851b12f626ec49689d29217242c4bd457d8cfe22247d8451f930a255c4b4851f07c215f44b3496992f6255c2be84571312274c4ef81850f3a26ec760871f2a2a251c72589a1132a204414684d312d9147e4bb898512f625a44e9851f125a26ea4b4c9570b4615f42c385cb12cf277c4db87dd12d227322bec97b0afa26144e08585130d15f622b89890f7a25ec1ef87a30afa0f843f684b9130a274c2c28981067e269c4c6833123e115f64c2857d12f60eec3de8457130e274c4c789671381263e1dd8a1d2ac60d2419f828d141228440f28a0c92cf1e8c4bd83df12ce1fb44c681731376269c19f9562931b4bb4a0286d3097e130437a846504161064102498787760a640c083990f260fec1fc8597110a21bc41d888b127625348fd8ebb07c60a343d39533263602ac16b8a650cee29446ae8a728afb) (q (ReplayFast.packedGroup 6 0x20c482144d5a2de478421c44a3825e0c9c0bec06f02f9121683f869528561cb410583830c961be21fdc0d1107a465c1fa43f9911623bc49d83e30ad21e1459343f78fc21cf21fac07b074a16148fd81911f62048401a8820829b0f1c3ca8183232625240a6883286db0e9c15c8f3501c10da6132886c86cf0e6486088432b610bce11983d10e0a475c89681f3032d0b268748f56855f160c1e386751e3a47aa109c07b0e42017c8df80f3128a048409d880f02ca3aec7a7883481c321244a68f39293e1d140a980c280f701ec4e988b505e603844b3807b0a3625dc25c852b13a614b416489851356269c4d889b7067e0ed48f885fd0eb6255c07482150f92128a070c52b115a01ee4e982f312ce0f6c29590fb0a560abc2c882c906ce2a0c109896705e601ec1fb87f301c2234a1b3c52b055e16444e089850a5601ec4b3821305920bcc1ed854306ce1d941b485bd11f620442698a750a4a15ea1b4c52b12ce0bcc1ed90fb0a560da424f83670a4a01ec4b3821305920bcc1ed85430eb61fcc28f8a8d094601fa1b4c07b12ce084c16482f307b6150c3b289850a561d141b3839714ea0cfc1da90fb1ed613543738aa286cf084c4ec42af84262614295857903020fec1fc87251179084e4b382f329fe27342be896704260a942c7896e84270da415789850a5615e41fa83f9094a16f4478883d11663d4c2418677137615f410989850a5615e42c59333083a0ec44968a410b220d141b34369855e12144dd857f13610abe2be852b130a0abc4db84a50b7a23ec40884d31039084e4c2852b0af20fec10985b907f2060445e836911f620441b687a312ce1e7417994ff105e16844e6482f92ce0bcca7f8719130a14ac2bc83fb07ea084c2dc88f1118e133c47788cf05920fdc5408a850e621cac242844b14f640342bf87452a0a2a0a109c71912ce0bcc16489850a5615e41fa83fb0b22084c54194ff150a121453d857f1502133c46388f10b7a129453e457f92ce1e7417981850b1615fa109c2130a561644417881d903a2702417c985072e1c644b382f30a5656c419f888f1122202c45c878d0b7a1d1476c900d0fae259c29586d10d96020c54d84a5156920764d382f3059201ec2a2c82f1e05084e4c2852b0e320bcc4b385af0af20fd41fd84c3121e133c46688c7102223c426985451342269c109940a8c3b20ec477893b1d7650642dd457d859226aa2a2c52b130a187477189c0890b14ac1fa83f70c6e12ac242845a89470fd41fb844b082a4492179c4a313110b2616489d9094615f44c288991312069449f42c992ce1514251852b130a0bcc2de89b713120694478895711660b22179c4a3103a0bcc50c481d8a56207425384a529fe256a40ec52b034a4fa44b784af154515162be89df12ca128c0bc85af1311128e4c2852b0af220742a28725094515162a289648e4b1e4c4ec45458a8a1e4c4af4545930a06041fc83fb0a5615e42ca8883128a1c942a287190822257e40e89d88e4b14ac2ca881d026a1c944ec4545930a20744af89850a5615e42ca83f907f6060428d95a90a8a23c4441894512c220744b18b2f15523d5c9fb8acc92c7261429585790b2a0fe41fd81810aa221140c8854511e216ec23f89b692c3207429585950afa26142bc818107f60fe456e8793074a15444418545108a251447881910b765064556481d903a25844b1858b12ce1d1c4d549678afa277a4b1c967032615f403d896292cf14ac4c2857907ee25947e884a2903b064c03d881c92cb22b429545ab8b5605e24b0c9d3130a14ac2bc89610c3a128c0c9857d00f614ec7fc896383621f6c4ef4961832615f44c2852b0af201ec45a84a3036225844ef48b5916a14aa4b0c58b07ea1f6c4848fad09be3fe245dc51b1175257e1d289d88afb2614295857907f60fe49e388f1129a274c87890ad1382269c4af83c7078a26242be8f191335257e4c2852b0af20fec1fc87950302164c45e89d3278e23c487889c10a3625764a686bc92b706944bc495987560bda49bc6912879108e2c58083084524b64c28965153d247e25c95348e4b26140c083fb07f21c92487c98507f61142484c3ab0fb6145a2ffc39702ba16642ff49058b0602e41dc870e92070ad419d954c86731ae419c48d3905e246a468c4b90b5e14623bbc7770f4d150e2d585429197252435e48c58b5205440d148bba75e4e7235ec7c50f861a943a286bc916b148c4e048b182a64bea456c9bb0a52274a44cc9df291e273230ec61d158614a4558461d8a46147455c45f18e323e322e3c53323e116763b285188b1f0a3c14d898e8aff47bc29989028afb05cc4c4457ba1f629da2a1c7b30faa1b143f9452b80f6271a292c4a50af9128e1fd83f90306165445e44858b7a22b4479436b873256c2070ced90a1a454a06dc0e101b600a2157c59107ea0fec2b98439055e0d9c47887792af10d9e1fd83f90b720dac477836906ce221222bc5770c3a22521b5c3fb07f21ce41b5836d117905e62c58178861b16ac0bc42f380f6288c252948f14490abe1fd83f72a0a47942e6407b85e601ec4d541038fb21cf203dc10313be06a44c4807913b201ec4e08793030613443a2845707f60fdc2cc89b1130a16142a288d1118a140a081c98513a60abc242845703520c344c483f70302150c081448580f62702186c5251361) (ReplayFast.packedGroup 6 0xcb24f4c4af094e36824f2c39f073a33d2154cc51191a0aa45dd49e380fe3b643ad844a93c3129417249df88ca011c23649db8b4e4e624ecc2ff009e496a4e9c3ad03960d54a03948913a527560eb865123611d5e0398757136d274e1d68fbe939f18ac2364775881e184c3ba49cd87760ed46a145498a9210e24e4c52918e9124e1058492938f271c293852d1a15271e67c852919f9268e8a085291345270e71e8e8529c234624e0c7650a291be61d88555097e145c37c91e88fa308cc3e849bd8ca61bf24ddc04b253926e66408c3d0c922eea4d8c9b1171526de2d2898d02a203bc8bf49b3810610724d8cb1516ba54545cd49af97162e141728b4a935b2d1c5bb82e516e118063008af48de31e7411986f084bf0754a03825e9357165474b459d8b4e167244dc4af094e31ea37dc6fb1355225e257889a8df7225c4d642eb8d8a1d0c175875b032e0e0c32986fa935b31341a28c289357225c61f49a7852231724d0c74d15f9267619b8aea93372c747b18b18932f2c742948b1e931f263c57a4995972e2d642768b86912f227444b498f8a522bf24c4c5770ae62e224c2c109020242424c1c20b0429260615c876707d125fe0b88151013e48524becc51066e30f24bbc977040925ee25684a71cb101560e6805492f30a9465240ed87ae03b24bbc4c125d925d614682a51841237649288dc92e34c9410249618416256e326870091cf12fc38b48dda5da146428d87451451235e28d86d28edf03649764711872654a237cc6970e7d1af66548529191916de29986bc844739d46458c4f0446329a2bfc29f17790bd65bf84a51721093e28d88ca825746b4359881d049e41842c5855b0e4a41fc34a83ab0f360f341f8812b04661994a0e838f0c2a1c42095caf70e4a207412786b302560eac17a95010afe29a45f582891c2637f44558e0c8aff33a41448cca85eb093c09585b10d662074830858b0e4a259c1d583cd07e241fc34a893f15ee2ec42bf85b7063e0bd412d801d03e916de25389610b6e164c7468e831c92240c71a457f8df239e2127d1ad0e4a1acc40e83ab0f3606142bf82330c160c6440e8725049e1acc2d883ab15ee1db44ad8547063e14ec4b388dd22f915fe57b824f0afd0c7e1ac94aa849f20741e681850e4a1acc1d5879b1db201fc317824f04660c7c305424f849e1c9440e8af70d660eaca8088d6849f16c435987250eb2162c4b3853b15ee20744738ed900fe18bc1e6818507561e6c3b7870d0e2650f41c7824f295625c47438e471cfe240c718835911ad25c61488e0d01664252473cd0f052233a2392c81d0d661f9c6478af7103a1acc3ed87e50e4a2ec46028971095e3a2490d88e692e34ec44b7c593192d15fe5d8857f12dd1c9640e83ef0e4a023435987db0fce2bdc6478bb1192e30cc4558c7692b72ec464b895b11de25844a48e77215a390a4b7c57912de325a392caf7103a1acc3f2872492df30741728c9092c323bc4788949107a19244b08e3492db17a4982830092d7072c8dc825b0f5a498a095d48f1039008e011812b061125a68448101214d259e1778c8e92cb082c447c64b0e01207662c86b3111e06d498e881c92c7324c1a28c328baf20142eb49619c6642b470e481d903a2bda4afc5730aea39ca4adc86918ed05960b28013a59e004a447caf7111e31624abc0f905d124fe2bc85751a0124b634b868f00c1245611a9384921f481426948dd921e0a8c46e490f9d12461472348dd9b0636bc3a68db291af235c6b682a31c21235e14882891b59234e1cc827527c5026e2fc809a83c74a348f181e2919b0e740c8478587761e1204dc09b25e5220e3ef93989003200444148bd87b243ea45ac5770b7647849bc48ad907a463a1a3c639068e1e42409c3a309a902c605880b50166336a058cde90162340227dc595102613ea359c6b3192920d61ac81cb006d0c7636486ff063a1c02359caf70be220d43598c76911f0a946484707980a0a6c64846b38d662f3c1468c1d054a324431e8c970b360a7c5f581e5188e0d9c64946898e0e1a22359c299180a0a3460e8bb129b6509464846898d661a2444748998f3e48ba448c1cb2319026e48a888e80f701ec04d443780f610da219c07b08651c7603d871c900b01ec402401380f6004a3fac07b0fe9223e03d88d6910701ec46e45d780f6175a400c07b100120d641a8c590be231dc441863d1762325c0d48bcf29d63f5c602488398ee2bdc64894db176120d662c85f111062bdc60e8bb118ee20d4946883b2326523c8d98c9691072bdc392c725183920d60d48bce863b19dc02b86050752182c11992ab0d1a087c31691db00c21e7c18e431f863e47f2418c3ad1f6e072c0a292a0821f043c83c482f87aa20863ee93808be317c40d78af718b20a94648828d183a509440ec29918091e161db8e128be3323c0d78af7192a1e142f88bb1240632447ca924318091e163c285f08817475c205478595ee3074a478725852232422f8cc97192a2bdc5d88593192615dc2f881e318ed17c647788f1129220f48cb90c123f622542088c47026a17c461946f99cee4eec72146e7873e2e02089c26b02251a8e2bc8d128b430ae479a436d86a60db22c7d48f192d15fe2578c908afb56bc061457b832e1a8a2b4c62b0e0114ae44684d28a4b072c8e1412f825e05f228fc577001e))) (q (ReplayFast.packedGroup 6 0x169444f827300da4b1a44fc5a50b62067437bd45d278917ae015832b04e64bf2260cf03282a2312111d5c12b0e088c2dd88f1232e13049ca8d7109f6348a260cd6509f6346a195c02b0b6206bc78181f4844735bc27d8d2080cf0734a21402b8b6206bc2d88067005637041f385a9033a17ac1118041041302246e085a90752082426085190ebe1d9c10c819725410106032808f039a010412d86930655088e6e085eb0fca1f7c033819d0b5216c4015806507ce569437b8657011216a4104898d0982146c29985191cea1d1444f82230b263bb47c183630782380470184d51c09088e73a8c81094e088a37bc08f039a010412d86f7285e4f122f5c067033a37042d884cd005601941f395a5075217ac4688799811e23442d4820909820afc3cc92ed0a324cdcaed853306521fac0a58a0f12d523460e6804104ae096c1c293370fd607b434b8a2c8bd700ac2d88dc12b4a019c2d4819d03a202241f3820909824bb428c851b0a66118c3a29321285e462c67f81cb039e14242f5873b895e129c44b8e45277639f22f5ccff044716f4478883d13723bb47c183c11825074695693c482ef169447584cd0002088c195402b8b6206bc2d88dc12b4a019c0158177033a0744299898c88d72eec6558c3d237e32a20e8c067033a37042d495a50b6200ac0bb88eb03a20cae9e2875f0ece0e0a0e8c0670b6206742d4802e82ef133425c83e70752141c2d281d10a6605dc28792ed0eca0caca1f87290fd507462d284cd09720744508846b0a31141e25c819d0e7606742d484cd07ce0ea4000802f11a211ac28385ea88d700043b2846b0fd523460ce83e70752009c0e681cf03da4a74516889904ba0ca449685eb91a21faa017ce9b278900ae01580671b820f9cad283a90b62133450088eb0cae01b4013802f12ee088c0f68a2d11320e3c0cb82bf0bd528062d8802b00ce3704ad28977035e260626681730b520f9c07a81c7041213043cc92ed0a32052caed875f1ef212444c041c782e616a41f383a900320734013864f0caa28b42f58899125a071ca0587ea92ef16c40d78dc10056019c48086718b5224541f382090bdf1304249ce9b0a3107462d2806d03fa18c4963402b8002019cad28dc1075216c42668541005623ac0e882230b4a4bb42b284bf09250cb637b864d145a0972111c06b033a497c19641d19b8200ac2d88541099a019c1f383a9120228dc4bb81d0840b17a48dc41d18cc64bb44f9806d24bd00ae2d8854100ce56946e084f720a607441838a11044600240d7929d13821fac4b5814b0f320812004c1ff047e00ac0e68017004e00140c9862d0cb217bc004926c844716c42a08a03219107464808e9b0a29019e0338f032359019e6e085b11416088c2d88dc103a219c4500853300ce49a499f81cd248a096a517ca2f19dd28061f384b9140206ba495c92b072a1072520c06725f507462d88a1503a111ae2c5875f0ece24b420e8329046e020a0e8c2231b8207442998a3f0cae11aa51fc533144d28f669e8d33272a34ea125cd41272a353a0e8cdc10b62282c6e081d12b4a19c451b929b11d6220411185b1049528ee5d18ebb1849092e0e888eb0002198c48981470fca12e41f383a909e653d4a26838f0496009a51bc015039a569c0134671844637041f385b10a4e133425c8a330fd6162c2d282150ce251fa51ac015039a07f431680269467169c87c4a31a5324b4a48ac015039a2452517ccf1112a339a516c385046e0ccc3af806088d711ac0134915804e193c0fe465d839625b2283c3330c5a19741c282c1125a0962212d3bb1f0637fa111c2230b62150428386571b82271c51484248a1750b410a45078b6228542938425145216c46e08223099a10940d785070a1615041d486d30fb624524e3d57f004d24564898215001a1b6431484688da74a643f5459d8b4a244c10a89250a3216743b386d88a4f169410a892526421462212c2230b6215046e081d10112245450442238b62285411142d785ae4412111c5271b82289c3f287df2b4a1b4c111804100ce023c32b843f285e1b8423242238156109473a950d16621af42c982230b7623c441e8ebb138d149e0e885270112289c2d889b7035d149e6e08a270fca39d43ef950d12d21af429383c5084228ae3528214884b119c236804d0caa1092513c5a5042a12549a58475144d28a62d2849508ee5442513c62f252105de0bb92ec944b169c8e6920c937747644dd8258944726148544a218c1a281a023c46508da011c8d54a1d990e328c61b95151769286e2a694d4943316a407c917f1411042e148810a942f08cc1d4931923b110660268419140d285678181ae88d7169423586e1142712e497d930723e128460ce81ae941f0e1411a9584941b28348b186e322d5283636f86e922c9282e0d783e7294928260d783e71189281e80b825a940b072c93191b8940716c429382912ae128062d481a30b5256520fad38f266a07d49a09416821735ac6b88f631ac90406080903b021641e2082d073020a42aa080c105020240da293cc1b0a4e305a36cc6710db127fe5e082e517a527f65ee84fb177927ee12e861104ad27de6528cab187a1b9c64049f58b262f624f8cbd90b2627c24f9c5672a560e3a4f8cbd317ae2f2c3738bc28ad715aca3049efa7b201824f6c4af094e383a4f5c16d013e) (q (ReplayFast.packedGroup 6 0x1b642d883ef15ca1cec300814b002215048598463041a40f2049c09323590826821938b078a2c5a008c98f13122c0434f8afd0c02052c5ab90b3217e1df47c1801116a1024e6e080090fca16c411085410cae10c42d481ff0db6005c1ef823f09ee024c0398089041250b49568215120225c2104cdc1079a00240b9820881271a7c57e860102962d5c85a90bf056218840498864844337043f2801707de1cec0e5807300d208843ab808f0087010c2f494868e77263c34f8afd0c02052c5ab90ba8db33704a4780088da708dc4d946718b4e03243d745ef87e207d42d2934306421462004c01700122ba41458afa8bab511c28c457b85ea15ec9dd85d5094a2d82260c1f50b4a502c31892f10655124e98688ac883f15d44f0431f9e064fac2604009802e00245724229878a2d0a012c6ab157500262d2841f1b820ea40049501004a12e44808492804b08a42d88dc10012005c0e8841f0296180418f86f90b4a0ea4a8089010a32511c8d380248bab2d945ca93bb172108a62d88dc1001208a2283c14b0c020c7a20fcdc1075200242d894ab07ca37042d88009035e0ea426694ab045208542d281a302d60ea498f954727b251fa18fc69f15fa0c6e5ab90c284530ea4a809299035d08663d093c083a30ea418f4015a47a0052004c0092359071e0058f4904b100be4e3853308d900562d282151226249436c40099b820ea42d88185079a08a4017835702e6002400a80650f31005600480171b8200bc912817306ae08a42d885071302263c2a0841f20a6449c4e089ad135e10145794009805e05cc6e08357060e08a41e68185002e0ea427b85b1002a23440e3850721d6414c2a08009219100be1148dc10b520ea42d8819d03a24a74017831b0432095a2bdcb95094a2e0a18dc0650bde027a017c5b11b8216a4114819d0ce200ba0e8c31b0112074218dc915005d08a66e085b1045216a478183ef0af628241e681a302d606141d4831b0fb61ca40948477273a15b498f80490cba0b122bdc3a900ce28d218dc3cd0b52068c7818a330fd508a66e085b1046e08a43ed947f042908a678186d2802f005c2bd80f9235903be35c864a80b7146c82140178b62005c0d7404b8e021bfc30280ef2789005e025857b002e1cec02d8161a1c21c02025c05b002e37041d483cd07e21cec02582290e01012e00b805b0e76530c00b81ff0af606740c9823f09ee543402540f5822a1962077c75f0ece0c6a02dc0171b820ea41e683f10b5215ec0ce80f501de016ca888dc1002e1cec9c3821d24ea025c21894610e8250142b28cff0a36118c28c8745021a12bc25389ed1f0639f2086d173212204348b4405b8af6067400b873b047e13dc40f819d032607fc44d804baa3a4334837929d11b6012c026805b000a44cc0b092eb0ba9207e2d28fa716dd1cee2bd873b04e51d2630683028e7715ec6e083a9002e540448e4161a172433409081608cb744b41d4900f07e1192e1e787488af715ec00b8a2902110c8e19193c48bd70f2444c41118b624f1428781530a3610ba084d51f0222042481d457b802e043e4c2810f144515ae8f484290b164ee2212cc37176a312c4818c8685ab0b54858432b8b4e1f2428c40f784660ea44dd40f180d64822013c6c9004e03c495540178b62005c0d740278b4a0f2c11983a90d925184955856b0aca03dc1c7832b2412009c389851886570b040f9857a804f4824a4a8518802f005c6e083ef011a16c4266832b0b4a0f2c11983a9284a286c07c854d1e3222943f589f302d61a943cd872929f224642f591f10a3614cc67f873b0b4a0ea44898495083a11dc33b88c5039a022401386350b7a23c447a883d101a1bbc21245eb802e3c640b5854d1b820fbc04683cb046616c4266832b284a1fac39482c50bba0ea44528a1b165628640e68067004d0cae00b82330b62400c0d742238656088a2b6c79b0ad90c6e18d89ee8adb162c8f74527973e2f9c5f794db17e513b63ce8990884b2ed463d89b9115630da1f3cca918460b94650432b8a52559c27d8c1a8447559c27d8c2283172e7c5f9914117d104a6916816b118a11dc4bf41158c0a53a2085c5a7281501b6315934a805748f40854017805637041d485b100da0cac032947924ea005c1c68256802f01941f383ef0752133408a9275002e095c1c2803882171674293406d9b820f9c1f7806d005616c4195810b0bd6088c3f286630316129c09486f50ca2192c1c194610ada15942b585a51b82005c3a094050a3239d46408c7d0a361d143af8424802f067400b412987de11a494f81288447042c1958dc107de01b4015889b03174384234846d103e062a085c32b1b8201b401585b10216196c3f286630446129c6d28d771ad2369c6d19395073e164c1e2893b09aa25242db8d9e844716c433187e5044606743a0898d0a362fcc5fa8be909da2f7a32dc10b065601b401589e9235a067447589290cb6119a494c45d0c1224c4a0248eb88da196e28d88ea8217370401587df13d200ac6e087db2b0e042c4fe44198b4a11b4233946b1251042e6e087db0fbe0cac1f383ef00da169401583a9033a1d045f7841908ce11a428d946b0cb616f424888f1232e042a20cc6e1083243dc9504017802e0ea4480943f00d623fca3392b1263123ae2de88ef1292227e5f78bdd07fa2fd2036c02b0656) (ReplayFast.packedGroup 6 0x8a60bb850b07d608a42928c248c43072c1af452581d23c0c6138c130b260d9c611422988361b64074891b07b63c0c114852487d718841f580e902ee142cac086f68c430fac0bb841b0bbb0a3c37a45c7850230321f5c6210a1656040bb80e90b62171c37980e91e0631441cc87ef19522eec19f81f507d6085c88645c781d21bcc6554543851e328a0bbc1771829076645a93790d0e152c80c41778bba142c6b380e91e0607640bb8c6283b3142c2d8841b18aa31845d48c5f03b2268c62b441b8d8a3c1a0ecc0e918c22ea47eb8bfd07b608a409483a51236150c28687f318ba278c7d881d90836251412d880f0c1a562c8fd450b8a161a642e38641002f005c574464181d23c0c3208c270df32e8c6118c130af21d34774450b8a1600242e3801725291bde37984288deb0a04604450b81d23c0c34c85c70a162eec5db8bad174e1d342ba8b448a170edc2bc86f318a232a419f870f0156142c08e46f39456529a36ccbf70536308234ccdc10c4303a478192988bdf16fc41e828f111a312c13d8ca08b8f171c60a45dd802e2bba2e3c57b1b8203a47818c5518c615d40bbc3c502ed15ee2bd8c148a0f08a41ed80e902520754283457ba9fe31742bd85a9850a2ff22bdc3db1b8208a4074891b1e06149651881288a230a2c5f145078762095c12d83850d2e0c0c3d689e289df164c45a44d78a4a23c2266cbf709272e8c7eb8c2488c72e8c6128933184110f6a978ae888572fdc7a98ba288530a046074389851e329218fc28f18f509ee269820c84530f6c05f80bd022e2312110c3af0e6610a2106c28f1769082607f825c83bf03a44db944d13bd06762c981de82ef3ba40a3cc3f0e9a317a00bc1470012005a0b0cc0b215a2fea0a3c0092a5d024e19f8c12811f3d4c596404195fe2c0457395a315e5009e365885d0695005e5fe8283182900460fe86c1042900266e08009002216c400b89db099a50940134017801216c400b854d035d005e00485b12b3e0044004873d0b4a37042d884cd07520f2c1f88233002e4aac36a808f03a2196c8eb8a391126248c49693c52afa1d040208b00811f16c40d78dc10752002400883cb07e24aac36a835d042e488c36180170e7a1b3c78c9225028e023c4ac8161131e010a047ce371b82002400885b1099a0ea41e58233002e141c48b8699297e17742ac95448023004400485b1284a06ba033c5a704f6502a020c009002e370495586a50082146c2f6899680833e0404940118022370400483cb046616c4020808d06a60d644fc87eb0f36507433b8057202a10ac21e40418022370400485b1008206ba025c05709ae3822020c4b9079608cc1d48185143603e49218f19114a0fbc36a86cf0fd615b4041858b08ee107425888c50d2e14cc0e680670cb208aa008cdc1001208cc00b8011011a0d4c1ac898f13f228e459b857b00822c02008c5b1002206ba020ce070125004600b898f002200242a688a5244a0584352857b0b7a297c4788b5516c6546458440119b820024119801720064d9c1c487db131e2bf40658b5715f600442528af2802326242de88f1232e08344d58363077e1e9c5b440098b623704004804114d207440fa4009809601046e080090022005ca4b8b01011e0824875408f802e00246e0801120c60104a4b804b244a2c8c25c83a90b7223c48cb822902ee0f24a8085ee8097370402083cd009629a42d881d10441012e0208dc1001216a400884b9292e012c299874123e205cc4808797042a12c43609506809737040048041292e005c2d48011244a0ea41e683f1030a418c2d8808f02e62c0487585930b7223c48cb8229078a410c352804a811f37040048041292e005c9128b0121d6010e57e93bb15d90106020819d002212e46e080090752169403980430a661d048f88a41258e1bcc37a86c10d762754a33846500c2244c47c875f240e13ba021c09703960d640218069011d0c6e8cb8492833b004400b80091b8201043ef8b01244a0674104d2c915c5067600b80091b8243ac00890630fbe01045808b230b7223bc4788949232e0824352819d078e32249f881530196252479c8745274d08a65a78b51272a2d020cecb1f16324e545904177964616e458088f11f06465c4d08b6716aa4e545b44041802206740b987410b6237041d48009002216a40ce83ef00823c0c0b986f6808305cc3a08f0302e616a40208176833b37041e682210636005c6e080090fbe2c04114922520863bb43a280110972171c35285b10b5208540ce93c48637370400480170a3643ac4db8089146d0ac63a28ee882c32e645c58b5d162a240c5b540118b6206bc00b8dc1002248940b08a690b52263c36c8b010452410c77686a50e8a0854a308901269908a61e0822882c316c40d785b100221b646e08009002e16a40a58601131e0ac434a86f902c2150418d81730a210c6e00b85b11b820024008814b131e180436c82b10d2a41fc0b085410df216a48d3850e82c30ea41e683f129ca0d7450a827302c10ac64d8869f06362652110d38f063d024e58f93bb163500461108dc1002e00244c787e513121b6459185b911de2524049801128b62c045158208802300440398008844300440498dc107de0f340048073268e0c7a106c99b164101ae2d292c728c20854035934c8023370400487e5002e2bf45ab869f0126)))) (q (q (ReplayFast.packedGroup 6 0x16f4478883d11de15d43fd85650bea21766938f53195d17d61e285f511391fee2de88f1107a0eac2ba845d0dee309a22ecd311ea632fa21fc7e50256418434a891322e21c0c08b845d1f21070e00b87e50b4a12ac2ba85b1034a00240629091038614e41e28ee908421d14352821528c228449a6405b887e09ec46d85750b2616ec4778565087e002447f843f0012005c42e851b05da016a2b2c949232616943fd949f0aca3ce23fec5930b7623bc8c985a50ff655dca4f85658aca1ff242ec57511b6164c2dd88f1107a10fc004842b0aea236c1e28f8308421d14352885c92032c447a98b3890bb169401dc21528c2159401d42ed897247c43a0858b07561e6c0c283cd02d605cc2b6821908ee08f40a8838f082e2174aa082ed09d5236e21f800909562c0445d8c26887f12ac00b81a511b6245425289010a3610fc00a49158b2606942ba85bb11de1e644ff443f819610fc1e283c71a7110fe28d843e920312942c981a50aea16e4477879917a523fe2ba85930b7623c441e88f905ca349c1648cae91f334b47a98cb891b7005c25588db11ba15d47f588f90a361af400a858b0972086408c91f1139e256247ccc27034a23ae1d58bd90def0f0c37b93f10196244a46dc4ab11b623762528ca491b7005c0d284ab0aea236c3a0853302a6289c065958f17b1236e2558c270956005c0d285750d7a2f641e184ee91a309ac87090aa811f023c58348c58506303a29cc539016602d466945398a722c1a0e1c1c3162a02e459f489d913a45ca461cb4d19da4ed46e348bb85060a446fb489d84d61c04854865721c1225e1e28bc090bb162c4c344cba2b609ac8534095812a31bc2948c668957005c3a385a723e61f6c3dd842d923a244a13dc4a5094e2bea02dc05b183614a4611405b80b614a465082851815016e64382851805005e02d801704f62174ac08c7f18322eb41db84ab1902225c5e5842d10023d1428d883d0f4e063c38c84cb026a31d427892c900160a048e18c00912f005c13d8dc1095632042c9805b18fe03a47818c430f2f0d9c63e44ab895616c43cb81b08ce30a3c60c44c1898219c2028c05112551b064bd8b788d77227461f42f5912e0bd22ffc3bf0bfd03be3ef80ee8c431a4c4de431d8fd20c722e6c51d0b99177e1ef85de8bdf0f2447f4327864e54e22f2c39313c9173e1dc89cc82570024095452b8fca24da223c21d088d143607e948286df0ef41b7438d872e17921c5c38d071506261d68188895709ec026805a804f0ec434a841c80371cac3988982802f16c40d884ab004e09ec02d801729fe319463e8c81095a14b457980e91e062eb4621833f003512ae00b827b004e106663284ab18f5009e2d880270361013618f8c18804f016c13d8c19004e01340048620809b53fc640804d07fb15e45d6402780b609ec63e8c19002e31ec2578af301d23c0c5d68c430bde134c09a888b12920ff46408419004e289c6178533120631d2283c4a5093e31b221fcbd3194a16544614015842a0054317843e88d3022c039441993c63b641ed85a501d2125448d84770a1a05444ef80870caa10621a5c3b51895009e074891b0b4a125423b8151010e085436884131226141c013834b0b9e11a213dc27b23e90aa664381530e8109ee2ba8017094e127c02d827b05521e5c29585930d7603a40268f0318de31c41b38c408d770024573828115d101361dd85a501d2085424a88dd0d4a11dc0a89043010e146c233804d023914ae6558ca9160203a47818bbb18a23f742954641908642b2154c27b0aea005c253805b0552164c3208c2315d203a478182151746304c3528397067e4fca320c64100124a52320c5a501d23c0c46e817100210aa6a7f8c27160203a47818913042a10a435d86c107621a541a5841d187a1c6404182a884f7005c25284a7093e016c57d8c2118da03a47818c4b04f6328c320888d1fba2ed213dc0e91e06312c4898c211942016c37a8bb504f617bc4458135129242b465285070eb228fc21248ad866a4fca42ec399072e341239cc579072e1ce240fcfdd111920062ca894d109223c479c938b293e2d6c2dc87450d4a054c06588ba80b7315400b805b093e314a3ccc3c70f311e5e20d8dc080b7016c6b3801718aa318439d8ba9094e2bbc60a8c5f1fba25344248801178e1e5c2ca83c30d8a4fbc0cd4801883603a46318f03215a30fa02dc05b18a91e861e2877c8af71694a5c405b802e127c629857500b615ec3cb4767a3e21b043b389cf2b92085237bd3f11912032c0a986f68f3316948c98949033606640658153042a249435294410a311e5e60a8bc718c60f1496495570efb4fc43abc90b2085016e02d8c5483bf0ebc083851680b7005c2bd8757093e129c2ba8c1518c62bbc62983c501d23c0c4898215175230fc352805b20d22ff47a9883b129242b462f405b80b6077a3afc0cb0b3915ee2bd91f48eaf1cec00b44ef991213bc9f8473b98aa129462e470f97763d4c60746f78b4a0854492843b0a31102633f9532880f102420388008b3b48f42ce46f38d3623ba36cc5790aea2eb234ccc0905ca303a320c28f19460dac650462185023002292c12100f5142e1d691c30c420c6a277c0cb02a600aa00bc01723e908a63e4942b0a1105de5968b4909de2d4a00bc1770452005a0bbc229001205dc1f5c28d2529) (q (ReplayFast.packedGroup 6 0x28f469e83a70b4100fe0cb8208807b16f4478883d085500ee01e803b03e900f600b8575007e032401e85bd11e2465c2d881a50026076c231959302a616941918a690b7a23c48cb88ef07920fc41ba882308d500ee00b803f034a15d401d851b012a00f42d380c91162070a01dc017007600fc1e785bd11e2465c07e801300ba0fc423182d5229e083e0ff8217043e0874002916920de17dc2228e6680bb16f4478919707220ea4231820f050a3ec4606403b802e004c01f81a503b601742ba803b0786564c4d58153019609ac8b994470af5076e2de88f1232e15d44ff8cbf1aa224cc6a6405d8b7a23c441e88ef002e004c1e480c92a020d5c53483750752069402e8595104627da02ec8ff08b900fe01f801300b9070e0e1852d1792199c62041c397aa199c626405d8b62146c04a801700ba16c43f587c90b4e146c450809480bb12e43f583cf0216289201fc03f00ba004c25c85b109821faa088c3cf038501b6135909e80ab1cdc0a281da807f005c0d2801700ba12e42de88f1232e16c400987eb0b4e00042ba8463069a01b43e4811105ae0ea425c832b079e169c217848f01ca00fc08b8a59146615bc24b89eb09b20152217c3cf09720cac2d3849508ee10bc519443f88221e9c21dc39f196110be0ba816d01fe10bc014434d89720d32217c08502390d361e785a701421f242874309839603fca038a21140901b61e7806c85af16f4478883d11f20a145df42d5a32e20f49bc82851ea63452107cc0926f2328a0fec67f0d0630320e4c67f0d0634ba02ec013002e017433085b10a8216f4478919722ae0fbc882820f17de2fc437486370f061e946cd41c386a6118436892f08143169c08587d51d36132a02ec05d002e16c42a080130b1a1fac1e783df1faa0fbc882806d0f921b449a5915f09da12fc22580a1039e1a7c0a5800522ba0b5440d40a1a20a08fc0ff82c70eea072c89380050392215c914849122ce0d34a57406d8b4e042c3ea93a10ec207f202ec0170b62150400987eb0002176c036869f0296176c8ac915d216e0fbc16b805c80db15041ac87cd079e169c7ea84e1022e56f4209920d014217ba01dc5bd11e2465c231401b8aea0f1482186a503864e840fe4013802e004c3f2803b07561e6c00d851b012a162c8f485170cee1a2c348872b12b2015c8f7820b00da1c0202dcc170a5a308a00dc017002600ec25585750036127c2538c1700b600243608b330b2616e4478883d1ea62c2a02dcc730fca0eac2ba85b1078a410c35286ff0e021a2c02d85410c5a256202dc8d104d6540432690ab01ca07f200dc05b002e004c01d84ab0036002418488c516010c2601d85b1085e150400b80130fca0eac2c585170e5647a434590590956016c00d80090f3615d47c187450b4a4f140d78185079a05ac0b991ef058a11dc184442f802e004c3f29160803716f4478883d0fca0eac2ba85b1034a45842a0858b20c647a428b868b0d221cac030842f08ba0f0c4d580cb003510be2ba83c52086070e3528701274219349f6405b8b7a23c4459801700261f9401d84ab075615d42d8805b001214e40628ef9212a15042c5856d099247a202dcc270b7a23bc0d285651781004e01d84ab0aea004c28d80950972141c02d81c307cf0f1431d8ee880b7016c60b403d834a00f40e1cc7300b714b41f3403d812a146c2c985bb11de247c4ff4013807a00ec00990530b7a23c441e800909562c0445d842a807b00ec009905300b612e40e185930b4a16f4478883d001215d42d880c5118624041e28f8323be410c3a2826b007a41da0e1c03b0026414c2de88f1107a00242ba82e50855016e01d801320a616f4478883d0b620024255854100b6031448091df2111004e01d85070025023e2ba87fc8027004c00b81a5011e15d43fe8bc0811f004c00b81a50aea0b942c985b911de1a6c5e940138956309c65284ab0076070c0478017034a0eac27b801282230f0c08842a799e63d4c6eb4013838616f4479880b11ea2034478883d0b1615d463983e717b22eec4ee863707864fc421780d301a2086433b841d26661c6461e87890f22233487180b7054e04dc00942198c6e09ac37741c3893e1294735408f895632942de88f1107a00ec2d88541002e06942d284ab0aea31cc1f38bd91776309c64686370b2a0f0c9f88c890592538434c84050196054c61e876f0eea4f1495b91cb2269016e8b085a500b64564047915b0dc6455c30291cb0ba1023e8ac866b28fd016e37486df22ae456c95b8b2a807712ac00b83ab00b61f940e1803b011e146c2d9821905db146c35e89272acd08662c584b923d247c4345843b111e01d2047c0170aea12ac02d803b011e08642c985b911de23c42b2883d05da0f1442e42ed8fca410c35282150e02530c8704219984e15d43f288ea811f1f942d283ab20c241fc34a84850aaa550c48987190ad61c0c35280cb0c6a195c328930b07060dfc38683f10a320cd40a993ab17b2164c82185b9078a23cc83a8d3a8077070c25384ab002e0694004803b0a360bb44c7403b834a002425385a50aea08642c985b911e220f404783c51f06410c3a286a5007508662538b008387016c00b87e5095615d47f581c3087e146c435858b09721d0410c876712b121ae43586bd2ace1fee2b288ee887f016c0e18017095613dc3f29161087e) (ReplayFast.packedGroup 6 0x4c00b81a500720f3c2de88f1232e00fc5e68bd5173a45045eb403f897214cc8f880a10f92458201cc1a503b500be018801b0026005c0d280390eca00bc28d849b2acd00be00b81a50062006c00080130b7a23c48cb802f17ae01a47d88bd2805f23d440688f1107a042c35280c90eca06941d38353018604440ba816d011600bc184863511f2072437740398b621fac53489f0806300c42ba85950b7623c48cb801b0026118a018c0310aea16542dd88ef23260f0c4d580cb0332054c46b4031802e004c000801b007200c42d385950aea16ec4779193078606640a989ab019623c407e8413042a24943a084ef0da2453c28c864b03ee195416a92ad041e55fca5740398b2a15d42dd88ef23260f0c0cc81530ebe26aa018c5950aea16ec4779193078606640a989ab019616742d28215124a175200dc0010026005c00d80310075006e00b8013000200c42ba801b0072069401f851b2ace2f6425c83cf144900fe1e481a517b2169c3ef803e8073146c2c983c50b76232c477401b802e004c00080310072006c2de88f1232e01741d3824b22c2069429980850b4e52441ac87ae810b353c6a88cbf2282352202ec031003616f44789197048222740d28bd9057e016e10f80ee803706942de88f100b61fdc1d383530572006a02dc1a507922f641209258807f1d943d940398b7a23bc4a480170026000401885750b260f142fa87c50d4a08240d285930b7a23bc4a483c50f8a1a942ba8ee90e8a17d4018803902ea05b409985b70b2616f447789490f8a1a944789197057e2f5c0c38215238601a406f8119244e147ca63865725e100e62d28b6e806300e4018803da91e309a018c0310a3615d42ca85bb11de25248c9949f13ce3ce2018c0390062309c3ef80c900b500c601c81970aea16542dd88ef12923ce43a29193293e054c5ad80cb078e00e447880c3232e20f42ba8a2f184a0e9475d803d2386147c0558031023900e62ba85950b7623bc8c983c313560664065815311ae023c01c85a70fbe3c2c07780c90ca21ebc10e870306b21daa01cc08f0aea00fc2ca85bb11de464c1e1819902a623c40e18a6908d200e201dc1a51781006e6a88f35197d000600b800100ba005c2ba803b000216542dd88ef291e0212000c001002e00ec0098095003606945e0805b80b60e9c0cb8323184d016e0fa805b055907d62d387bb01de087c01e405b832e309a00dc0950002005c01d801300b6006c0fa83a7034a2f64191c5a7079e52443d9835926850b5e34990ee83eb016c00d85bd11e2465c0fa85a70f7603bc10f81a5057f2f5c9bc8bbe843f0ea4349949106ba194c38141f58b7a23c48cb8575034a087a02dd48f007f00fc10e83a70b7a23c40fa835900b50876a4785bd11e2070e8cb846a812b16f44789197107a000400b803b0db603f4009857507be13dc5348095055a28bc0c185951ea6309459791fb1d7610443c98479038621ba04ac1a514d203242de88f1232e15d404a8bd7043e01a41e29043001e1a946954095819229a42de88f1232e11ac37985bc800300ec2ba80170fbe000458685930b7623bc042805d834a0172042cb0d012a146c48f40018002005c01d87df0026021410e82bf034a34fa15fc575034a34d40ce8d3a855b16f44789197034a28f210fcd4f043e354210ec017002600ec000821d010a0904125c1a5074e16f4478883d0fbe32fc6a8845d07de0c6a120c5bd11e2465c3ef846a843f22546a0421d810a15d41e290430d4a08261048073274204640084209841206945eb42098aea0f1482186a5034a01a428f93a12b4e07d2042c7df010a309c0428197878e1be2042c5bd11e2465c3ef803f07da0fbc235805b99562eec8cb93790636303a01fc57507861d5c4d54001802e00ec3ef8575034a000428d805b161a164c1e28ee90b761d14477803f00bb2f542968bc8807f464ca4f81530a29000602e85bd11e220f400b81a500761f7c0098001007e02141d38353043a04ce2ba83c520861a9436e8072810b16f44789197034a1f7c2ba8bd70496069403483c520861a949d093ed0a3d01a61d2843a807f000402e85bd11e2465c00b803b0fbe004c2ba959302a600e423587fb0b7900e61e48353057200e40348072800301742de88f1232e005c0d283c900761f7c009857506ae065c1048bd726f210fc38c8bbf0752092c0008f830e8a00fc0ba80c1064e27ac47393d9010a0734099822a807f0ccc1c282bf058207b40f5803e84130d5c41e81a50fbe0e9c104821d88ba32fc18d8d5084130f241ab85751f060f1482187450d4a11840f5816d0b4a01cc0428119127200a20cbc017002600ec10485bd11e2465c3ef846b002e0fb4009803b00ba15d4ac9815304120f0c4d585bd11de060c1ab8949117223c41e487952716208c352826d05660afc16081ed03d60dc410e8621032e03fc19686fc843b465c41e821d17724de41cf8cd4843b3d4c1d2839d1ba108261ab81ff0db603f41ef85b1074e0ae403988530236001417d82fd10720e548448241224d017600b81a500761f7c00b83ef00b9070e15684c50e12049425b886480bb16f447891970026005c613805d0b2a16f44789197107a23bc4a480170792004c2ba85b11e72208c3a282b9064e28bc28a93c5007a15042ae8553184a4f848e191fb0e32002ca96405d995e))) (q (ReplayFast.packedGroup 6 0x20facc0d18160dac5fd41db98163d4c5db408f8b62023c0d9808f03b616542ba800103ea318c65284a51eae557c47888fb019620f48cb881108120a6c6558c0f0f9e08cc6288711187a2eec8f582a1015646e45fa41f5800207d4477894927161a94010421d9ea60a6c5d4420f98123d4c5da413b994654cc62e408f83b604ec004827b011e3294580829d181d04ee2ca813b194a3d5c478883d0e1e000411983a90b2a04ec6528f5711e2465c41e84a5079615d45dd8933195604cc62883bf0cce26ac0a980cb041e12fc05d870d0e264dcc394420fa55618c411983a90796137449680ab119a30f4a0e808c827707d4477800111e220f41e58dab046625248c98b5b293e03f479c857504c604ec7a98bb5176e1d3414b8209974e07de0f28b9e82773ce43a28153132605845d080c317f22334871813b026e01ea0fac5950aea00042dc851b01d617b20edd1ad03b3037c00041c98aea16ec45a88f12aea2ee20e1c35923a9067636494c2832f0f4494441878c0a1a820bbc4f5298905ce3f2905912b207cc0f4835c803715d40b9801b0b2612946a641758dae00820b9cf5717a504461d591d5079608cc83f86650d2a044498582250e0505b699c941d0cee1a5c02b901523ae03fc07182e8826703ac3e741118d2a5072078c7e514d103be1d285750c3903962d3888281bf03ac86b40d586a60232064cdab29ad02861e58233259501ae25284a71699016e035805a812b169c1e787b30ec21d6c3dd80ef023e14ac042c6070e0501ae2d383cf0f661d843ad87470ab61eec114892d046e196a02dc5a7079e1ecc3b0875b0e8e15543dd80c902f224b4a1e873f0c2a181c309825b0236252c8bb80d525d900f6a15872d04161bfa01dc5a700b63c2a017c83b29c1001e1e28795045d00060008c1900020ff400340178af215c4ac087471a0d001e00380090002005c2d28af3180200bc63d83f3190231f45d68039895e4e947ca883d18fe23c40bc89c90b7900be000800700122bcc00b948f19020f146008bad0b264e949da824f1075001e0008c19000200bc0038571002e00e41869580807315e46834007802e06940008bcb005e005c0d285a5007200042ca83c3190231ec3ce83cf18fa00ec28d852d0a52319463a84b902f21d042878c7f02a61d943ad876103324b4c4249197272a37146178007180100ee00b802f0002320401d8c7f07561f6c37b403b8b2a16e44789197107a557406980d12b26000401c8c7b136a03f46e283f51759001e01d80df01ca03c400380c107d2105439b84f08077169425c850f0eb60854489844b082a1cdc27540398002306400b948f00023204017c01700020ff40d28bcb034a31f43d0806b0a5a3192009c3a706a60ae479a8cb48003004c00084a5094e00e4017803b17263f5c588403b805e00e400084a7002600ec01780390002129c0098017007a523c5cd8fd7162900f601780390002129c00983c5007a2bfa020c06b0ef900f62c983a326f21a1c49d824f001d00e600084a7007200be00084a5005e30840178017007a005c0098001005e06945e08c250aea20047ee8ba2805f00bc00084a50026005c65181a5094a2f4c25285950786141c6508bb51fba0e9442484d505520662017c0010026005c24f8575005e0104a478caa808306940208bd718e201ae2c987bd00d501063d08bd6805f00bc0d280410b66523c5ec8b0d0d7a2eec1e187411fba054ca254041a91e2f64a4785750b2a16e44788fdd177500be01781a50a360f142c980850a52010404a8b9c8083127c0208bab25922eba042c51b078a164c0428cbb012b3f744ae40858b261ef424f804119fa01ae96482ec808315d47ee8800805f164c2ba85b911e23f740d285750b2616e4478919711de252401790ad272a1e846598cb1026629a2017c79919750006009802f0082000405a805d184901a6352848908de4e7202ec57503b10006020802f0002004c01dc03b16a10106017800100122fda017c013000200bc0208283008200246068ba129b63022020c039007f2bfc01dcfd715c100e60048ae6806322dc8aa402f805e005c01e802f0002002400987bd0b2600c401c88b5184900e666981e31b9100c60bb8b50805f000400480130aea005c2d2948f005e00c401c803b007e284c35e403f8aea0f144348ee911de23c43a28949007e0a0c0b0403b8b4a263c58084b9078a0ac428740398062005ca478001002600e2018c02f002e523c0008575006200ec11184fb09720f9c5ec403ba1d6263c57192c9160100c600b948f000200242ba803109f60a0c5df402f802e523c00080130a3600bc01cc5bd11e220f4004803900760a0ca38403b8b7a23c42ba8f830e8a00fc141803a807f05cc0618283007e338c4558dd0807f465c41e928d19c24e5466a403b8aea00ec0f18dd5277637e201dcce1033a335a01cc009008100be28d85bd11e2465c00b948f000200240098575007213ec01783c508421a9428d8575002600040048017291e16f44789197007213ec0178f830e8a01aa01cc51b002e523c018c0010012004c020402f9aa24de46984001800200c401d8016803727d42dd4001805e00c400d80010026005c01c81a50aea559c5e98b9d17ae24cc1d2867f128625145c088b7101e152c8fd8483026a100c9e1842d2a8500e6018801b0002) (q (ReplayFast.packedGroup 6 0x19fc1dd8fd71d6623045df828f054202ac95d8bc123a62ef2117c22f189631445d38c3f189e19fc49983e79fae3acc7a28bfb054202ac60991d317c108be1178ca3195631845dc82af051e02ac05c8c25181a08cc8dc83c185422fca117c3c118c62eec652822f0cfe303c759828f054202ac61391d317e90f0607e859b078219fc1df89a9175224cc1d28eb31276386405b9193293e2d6c0aa807a8783166c2c087930306317464c8bb507323f5c15793cf0f4e3024055813b0cee11e4a039429038a131c245888b12e6321a1cac395174e313c6248c292a2a0f846224395872a31845dc8c9d1876160c19b83e1098e04fc645439587820e541f083bf18ae30aca8a8ba88783326462d83bf8b020e649e78408872b31745da8c37143a0cdc245436d98c62eec6528cab0b9e25f4414436b98fe31546408c431796166c3cb43638aee54ca182c7d70672077c2ec830485a71cac39882d284431d740ee811f04410d763ce83af1f861f6c20083531db219cc3b181dd020e08843089262860b1afc182421f857207541d6821e869b4ccc39a866f05fa0944907434b8b161cd4a58408580fe1afc35c8ed90d2a41fc13984230e1a021439f4075848e0eac19c88830d8e24842a9835d12b601d2198c3ab0b164e4428b86910d161cac4b2808282cf21344a88166865b16bc0fd80e70662246a18bc3b1062d0cae097891a864f0d5432e432387b606143ce933901ce1c140be891a862f0ae49ec8240847b1ee493040a58816029411e902112350c2e29d909486034f640ee42f1875207541a9925085db0ea40ea835321890b561b18e2285631f6c53442ad8e32162c48441d783aa075a154c473080d09ce3eb907f06723b6403f862f020d03763ce83d9267208cc1d6905f2662037406080ff1f3a0c5a125d07f20c20ce408385530d7e3c2a120c2b906aa084a10fd197107a48d20eac1cb03a9075e3ce83ad1f8608d41ea82b9030a4f640eb83030e5e1cdc1f481dd0d7e40320ebc14502860b6406d891a83ab1e741d68fc3046a0f5415c818527b2075c0ea81dd05b24034139891a842724f40ecc1ed020d072634b87ad0d1e0bc492382d282eb0eb411987ff0f7d05ce33b89d282e313f40c8416b8186170403792b91b7503de2518f1881cb4aac07b808f83e624b200dc1cb140a44c418040178e963e0a000c01b0026315404781d9003631ec0098c55007200049b2801b0026315400b808e80730a6c60040178036320400d8c7d002631545d68397002e00e462140178002262c00b408f80122bcc14c8c0080830e641dd859326aa1dfc1fc888d1292465c3bb956c80731904ad84017a3ea004e00d808f0012300457980411902169c63e801318f62eb400b8038811f006c020821f1901010600d801318f6164c020800915e63004257808e8083006c5d6801b000206945e583c701fa164c00989b504c615e40208e070b7626ac60088ef11e20e848c9883d031e0644a4f80350a49010600d8bcb00821062009c01b0002004c9e68bca8027006c00080e51902164c00981d915e612b4632879911de31f42c9801b259210e463a410f936a0c1c034836d185d01a68df893b2326527c1098b5a80830f1c02040138026002400080e5003601a42c9810e80d3006c640401380d2000407283cb003606946408593179631f45d683c7002615e44d584211dd20eac2dd80cb0d4a1d348ea88f104fa310c41e823b14d205cc61794e118e901a600080e5003632042c980690012006c087cc0115e6023e9d88bac80d300040d287e501ca006c6408c7d0027006c5e583c70b2a31fcac080010b763ba4478874d232e310c9ca8c2f11e223bc1a994ed0026351a02ec3d701ce52940b8816b1e0608cc07f8129076247fc51c4031852a2e7a00dc01b0002023c01893cd04f500c600d80010482043c047805d02ea02d42ba8069194a2eec34193b100623d4a034c10f0002006c047854d00ba05d405a80f90aea164c43493b111e22ed45d388b30d0601a452f417595f62c042c982c915c1043e00d80010a9a023c004857517f6303c1e08ee90e9a302a02ec0010036023c0ba824b016a017407c80090b6203140da810f0fca2cec0e4424b8aea2c042c985bb11e220f410ecf5315c105d62a6800915ce303c43488ef12920582047c01b00020f5c0738f03294a06940b5817102ea127c252808f03b2087c39d820f194a0d2c010883b0b262062047c0e707ae5094636823301fe023c6814175803600041eb80e7294a05c40b58153034a3c0c2ba81d9049605d42ba82a9055a08742dd85930536329210ec8f1107a087410742ad97422fec6078181072e0ed452f87950b262d1435285bb04fa23c447d822d102221b418581c48553318c5d48bfd18ba164c164424ba6ca47dc12586a518c6297c61f424f9742134c5fd424b846647dc07f8d030d4a46e4a538c3d0ee23142120c6d701f20852117cfd705363a42018c0311081023e045811c803716c40d7800102ea023c5ec8593003600245718bbf094e4ec45ce401b811e2f6400081d9045e006c0478bbf011e2f4c2c982c91739006e5ec8bd5003623bc4a490ad02662f12117c08f03b22f4c2528bd70cfe2f5c5ec859300ee2e72047c08f235908a614e8afe811f087c047422598ba328462584d31769088e5d08bfb17f2240c601421f82ea) (ReplayFast.packedGroup 6 0xd641518bf28277328c0d58aff07ee042e1488c2480cf06a45eb4005845e00146518c6100ce0a6c606406799463184033828f184901f61d681cb2372501c50383850e91019e6309365077d0016117800500ce32641478f05183d019e002822f0f3a042c0338c7b00fa31f42048039175a161430f8c2f027619c20b8c121086504ee1d691c50312223419a85fa80fb102401c8bad0b0a310c1cc8c7d2b62187c10e888c80cf08bc002810b02e2019c03e813a867b0d14608413b834e2efc7eb8b9c80fb4d9403e8ca118422f4c5da83b7027630dc14cc721068a0e3209dc3b70572087c446829880fb0a3c10240678216019c03e81250dea3082092c29b051e2fda03ec1f505360a840f28bda80cf0ee40c1858107321e4c033807d139632845da8c210c3e30dc15c8299111622348c9883d232e063c0c8813b22de11e464385a3192216644428199033604940ad843285330eb41cc83e3050e0cd45f7893d0396190a03ec3b90b020e647d88945128e0a3c150880f10222e8c6118bdd031e0f8c30f8135066a409c6084067877216043ce806719422ed430f8c370e0a062470483350cf5019e1dc83990f3a19fc7d880571276251c1508705232620441f1833500fa032c0cd859900ce258a0b8c22f000a042c0b883e7176a312c1da8ca1044a0cfc44685ff2ac632442d18c8683eb30247eb8bb482e316041cc8fb1128a251c4078811051e05c40fa8205834e2f020fac1a7178a537414d833d25762efc5de83ad0396488c95f8b9c82e3251c408828f128a203c1cc829b054217ec19a817118262fdc5ee8711174628ec608818f0156072c09a820482e3251c40881f50732251c40885fb128a203c1198299067e1bec5d3817117c10a661198399128e20442fd8945101e2edc0c880ab0df646e45f8410b82160dac63d421d8a1630ba085c79d02162bec14c8c09043a312c1ea8ca107822f4c1ca81850e0a2ed461b94e327f10f0614c8c090b02187c61b82b90a1a46a44ba421d843a32821cac28d184108761da833f032b17f45da410b87323ec44a2880f051e06540858ae927f22e8a0cac3991f6225144078195043a2b9a0cac3991f62251440793f905322e82085c10b054a490c5714159854a2b9a085c3991f62251c408828f0f3a0a6c2fd82a515ce0cd4574810b15da062457e834515d5042e4a388112b622bf2002c22f18b6315462e8ba929b62bbc2058c551266250c406893b232619fc75980ab29b62bbc7eb8bfd26ca30541e1800502161284629828b17c6022c08e80cb033606542cc815318b21d94323410b98be0f0c1458be3021631642cc83c10335042e62f810b0d4a1bbc31a863718a614d41ca400598aa536c577867f126624ec7eb8bfd26ca30541e191931d6602ac61f8fbb18b2317c00284a118a614d40ac808b023a119c23680cb0c1206540a99405126a4bb20acc51118290016499893b232630fca6d8aef0786250c406894110e619fc75980ab1fae2ff41d289a905162f8c00281590783032c10c95cb0239056675980af016e066c0ca854b02aa056450f87f510a21ada002cc3f000a072c61586bb056a3ada1cac08b08d90cde14e8aee845f08bc19b8c63194a0a3c61382a10ac10cde1178337072a0f046304401834e2f5a1e0c28f184a07941e04395880210641ca8c5488330a9414782a115d2079457244018802316c62a8ba912663f5c49d8bfd080e102e0d38bc6880f25249b4938d1829100620084068813069c5e54407851e30640f2840385422f9a200c399077619fc7d8829b127625144a3828f0542203c40883e3066a100c20081f7174510062c08eb3031e02dc20044038806069c073807d180d100e0d38c1e8803464c07e83fd29da138a1fecbc113320fa6a4f852516b50cde1178c7b18ba326419b8afb051a308414f81e517dd0cde19b83e7834e2f4a19bcca3176a3f5c6048c5d07320eec2cd83e719220fa461b82b9075a0cdc6108ca10e964c6c42d894d04d622b479a43e987d230841fa869b11150fd61dd950f2716234c42495aa87d34da40f2888b17de0d0c2fd43e799462ed47eb8c0918ba0cdc6108f450fda32841f08ec1190d0db61438bee866f4da40f2888b17de17ec1a48ca0845f08bc19b8c7918f631540d3836b854a2bca19bc22f066e327c6318ca5054a069c580433786d60cdc1f383950cfe0eec152829b15c22bb4573828f05423acc4608ae915ca02ac8e9899c866f317457d8ca3176a312c1dd828d053202cc2fe8c2118123acca148337046619dc4488c3686d708bc1b581a719390dae1b5822f06da069c5d9436d86da069c624436d87d224cc4a3881106da19fc75980ab1fae071414781a7180e36148e98c1e86db0db41f4c1a718b50db638881a718690dae11781a7193108be1b583e9045e0db4631897916010db61b68ca307cf31841dfc2a515fd0db61b68c4b15da536c5d3436d86da0efc1cacaef29b62ea21b6cc5d15f62ed405982ae845f0fa407e83e7045e0db43f6839487cf0fa41fa83e707f332541f6c3f919550f9e2c083ed189631445d38c3f0cfe0f9c20443ed87da325c5dd8ca51f76211c49943f587d20db41fa8c9507f3514c62743f58b020fb46238c4b134a2e9c61f867f08123acc49d8f45016e464ca4f8b5b02ae01ea1f6d45318b20efc64843e997a62f1c5ec8b9d17ae))))) (q (q (q (ReplayFast.packedGroup 6 0x8ae11983d70762255c8e0410d87ae012c1d88233038e043400e8b7b06520842086c2330e5204341d8879b238227ec347892d0cb2080c16086fb06b643fc8829107089a02a20a6c5c9034e03ac11580eb0f9e0ec412980ab0236053416783298cc2196417bc6970f690b3e1d88233038e0842129c0eb076208cc12b8853023909361b0819706bd08ae36a8214829b314c5d58c7317920abc620410d894212a457840a998a60a94578406798a60a3c60b4015800a058c00a405999520d245fa402f982a308c1a48bdc802b00540e781ad076216248f4867700ae145c306879b04660f5c1978956802b0ec42c48517034e0054033810d00b202a419a814d005d02a61d885890a2e01f412683b10b1247a4347851705ee02a4370822b11ca0b7a126d3b9029b137c16f4059802a019c08681a70762162428b871923d2016419a802f07c205341478bc718be318c2038c59125e1d2c3c6859f0a36172a0a6cc151846309c6089031183900be0a6828f178e2ea46158c63080e00bc62b414d982a2e8c6138c111836160c3d84059834e016409d828f178e2ea46158c63080e060c1e38583073a1e542cd8ee5107625344a8818f109a0b2c1b4819a8277305419e8c22821b0ec42c491e90d1e145c08381ed00fb04ec5ee82a11829019e1d8858923d219dc02b879b04660f44197808e802b069c1d885890a2e093400a807d00ce08b40a64015876216248f4868f0a2e18342a38107002a1dd4a2288a30dc2003421885e906be193c318810d0dca1bb48c040158762162428b91e90d1e041c2a381a7049a0f7433b805704a60b9c394822d059e05341478c3f178e317c62b8c630e9a514c202885b18b20054629414d982a2f045d18c23184e304c1cb84d3029a222a16dcbc11846309c6098c170b3618dc7b742538762162428b91e90d1e041c2a381a7049a0b3c02c8093051e30fc5e38c5f18ae318c3a69453080a216c62c95e9002b032c29a8014812730540498c2280cf30542e78066849b0ec42c491e90a2e1834119824d04a63d2422c944484a70d6c37d83b10b1247a402cd10101fa08fc15581170236094c02c424d84660ec42c491e90d1e145c3068547020e5114126823301fa08fc1678329022e046c129805903d20b6a02cd10d2146413c86e84a100b23a8a194d1b905560b6e16d8c3f18be0d045f142db85422fc419f8be0859f44cc37286ed228a18a489e42aba20241f423e910c849b07a41af416382c600120e7c1cf182a25d457441cf851e0a4457741638b121f643ac83b10a2e11541d9837f11120334033810b00f904ee147851080fb01f41478c3f178e2ea462f8903062a315c1f08c5882170ec42c487d923d21a3c28b81070c6218cc1ff407d851e30aa033c719182a2e8c6118c13072e134c19f888d0cea21c40558257037a549460891b905422f72002c06718f232741df800500ce327463c8c991766536c57c807d193e54eca6d810a80fb019c5d9806702c6001464e8c9918f224cc4a2880f23f619fca6d8af9128221cc75980ab12760e940c08793034a0fbc5e881cf0666307c1e1813b193604d463c8c9d193219fc02b83a90f2601f461a89170e420b6c62482ab045a093441982cf0596436a155c79d075227ec2f5832905550b6e183833b056a1dac16d81bd140d0cce0338c9d18f23264a6d936515f1073e1e7805723260ea464c91d904ba096c60f822d078620cc09d8237070a1e74a0381cf039a30d415a8c4903ba0ccc0f5815313d606642cc8c8e87830a1439e8c1e82c7019c63c8c9d02c60efe60381f59fae2eca0b1c06702c62be400281a517a2327463c8c99176607d464f810ba9d6042a0fac067193a2ecc64c8c791266251440791fb026a19fc75980ab000a1cf460f87c100fa04ee1458bec80cf0014033813b03ea31ec600868103562bcc7558bac83eb001409d806703ea019c09d85db035619fc06280b51d662a5457043b5932603f413181a707d22efa10ecc0f1fae2eea05ac21d016a02cc5d0421d95c202e4573413b80ce06ac09d821d072b06a45e5421d95e631ec10e87e11902508460c94eb175908765798c7b175a087464094eb2842306210ecaf318f61cf41488c18827706ac09d806715f62ed4946883b108a464c4a3821d03522f4a10ecafb043a3294a7591b31841087657d87e10e7a30849808c91194245041f08c86831306a4571413b80ce06ac0c4813b00ce06ac10e422f984e0a44580421d843a08bc5d1942115c108bea6d810a843b0874114cba305222b8210ec3a929b624cc5808ae9128225141e784d10fc2202c407874523f62bf41f88335043a2bac300872108b249ac3c5421d86b20a2c572413b80ce06ac09d818987be06a447194db15c504ee11983cb00ce04eca758dab1276545c0c488671749062603383cb046604ec6d5893b2a2e53ac0d5860b15c22e941ac82a30a4d04ee0d5806703121f8409d41898e7a04ee58094db1775042e2cd867f074a24cc7598e191276251405b89992326203ca4f8b5b0a4a47ea033cca300ce30340d5822880cf042c09d8cab194606ac0338c7f15fe508461283cb046636ac41d83ef177202343248c3a821706ac57f8c7f0216328c0fe85db095245c2085c1ab15fe328c0858c7f194606ac57f813b195606a45eb8bb90b0602cc119860b079636ac41d88cd1876) (q (ReplayFast.packedGroup 6 0x61462d82a1051e2fb460f81e507ae08cc78c805d004304bc3944019802a316c64c829b180d00560028015004200640248c7b176a30846508079194a0f142c181810f2a272c7af868f1da61c6433b87e70b1206a40d58bd315f6166c8d980b31092212c426884f107a22cc46391dd12a219247788e23186e0d942a381df190e186c09c848718da0b7c29a851b19221d2c25a85030f8e3bd4267870b0aa2018c35682a8809306ac010801900f2012460c8c8115e650841ca4049804200647698f5f00f2012498f81b6809306ac010801900f208bc0108019035606a402480a705460a2c5744049809606a400c8ed30e323d7c30687e700f20eac2c4879b2a0201241f28359019a0b7c22c85350e7e039419784a924ba42440598ba328422e72024c3ab0fce54042cf80191da61c6403c85890092033416f82150a6a4b1c9c180652a42039657e8ae315d62bb418a8af680930eac1f8837f039646e42a38049006d033606680e505222f02072c0e528423044609833b05b503961488c22819b2bf45718aeb15e22bb42cd86371ff9029e5728bdd28422ef200cced31ebe18343f383ab0b121e6c0d583cb0466182c0258729065e0b9c496827101ca07a416280191c6e285a010c0a718120084610828303562bea010c079014e329463d8f5f1da6183434e866f0bce0f2c107883b232606a45e9802116b5029e06680a718020a1460c40a7819a01e43f38f5f1da6183434e866b035603140538c27050a303a053c0b521361aac0538ae8819b06ac0668af3053a3002066c7e70356031405a80cd014e2b9a066c79b0b120eac3f38f5f1da6183434e866d035619dc2cf83cb0bce0a7414b805707e22b946d4856f0262551a010c0cb05d100560028015004231740768c0902060332076c02118ba32941dd8c0918f632845da82811e9a3084149833f17de079462540cd85023082010c021019a16a460a40d7834e2e72066c125004300845fe83370042069c5e38c5517fa2ea47a9883b1292040c63183c70b361f0c14b814703ca2f8a053c4a9212100860818039014e0082054c58323d5029e14d82a118162e846078bdb014e079412740a7872e222c4469193107a160c7a98645032200d41da40218536056200ec51723d2183424e869c802b008400a801d18ba2fbc1438c2080fb527c5ad8f390242034c3a68164808f069c5ea402b834e2f6200ec015004201f200ac021000a005463d8ca118ba30845da8583003a32941468afb00560f9c1cb83b7008e0f8c358869b066a30dc41d922112d5011e2cf859b076e222c8c9894916b6527c3e2936d28a2032c0a986a50e8a324406c80d680573174610828d15f60f9c1d8858923d21a3c62e8ca1003a329434d888b044a1ac461b81ed03bd00765da858318ba0ec42c487d90a2e1c640668c4b067e1d645e9845506fe2ed400e88491f7632441f0810b084900761cb883d10e247ac05591b904ae30dc0de9524802b008400a867118a90056010800502c600540238c63003a2ea42c1802b178e069c0e7402b982a1aac1d89421271a3a7c577894d12a2054c045883d109a2d6c065802b023a31640559453031a233461f8135064e30aa023c1cf034e011c053828f1781029e07e80a9066a0a3c05340a983260eec1478ba30b06131c0e28675111602dc8c983fc814f04ec04980a7057208dc10940a7866a04ec04982b90341011e1478c268043011c002804b004231ec62e8afb19420ec44448ca5077608cc3cd8195068a0cfc61b819718950086023802106d63152044cf390e9a310a023c005076222240d38047011231746528bb517a62fbc6508349038a222c4a493691e721d3462540898112011e00281a7076222240238005034e0ec4444802118aa32045d68bcb18fa0794621874d121d0226010840318a9011e6528bd3194207946259527044900860028163002a00742c485c30b9200840d6818507ae011c08c8089081a08cc1d8864f015203d43d684170219022608c81ad081a08cc0c283d70e520ec432780a90d1e24b422180a711321c54233850f0112512407640a984361b0a023c1ad07ae11940548046821b1a3c34b823307621e6c49682030976029c94b40a984660ec408680f508da02a43d688a50daa1a3c1eb81850f3624b410184bb09623c62054c23323821dcc12c4021802a17240028163003a16240d380a9022a0464206864f00420ec40a6892d01d6047411981e704f2029c07f414d84660ec410d825882330ec434b86070839045608d808b022a1032054c0050152119207ac3b1288a00344fd40a984660ec43cd89df08da046408d808b0102387c3e791c104ae4c541268d030f5a1b841be82ff240e4dc4161405198c60a34580401d803a01440e7406798be0a3457e40518b92007403384a10152176402880bf0236220407a86370c5a44a48ab844f20d501462ec85c90b860ec42c4814d00160144207825b0f5a56a4454414d8c5a128407a863722ae44a421a914a81eb317c1478c228153019c2e483b10b1202a408d80f50422071c3a986d3105903d61d8865911fa1a5c43f40a9829a03d40548066829b0ec4005805104b61eb449683112add02a61088119015208dc84340a9876209743479086803b053405485c9003904361d882f6803b0ec411981c7035a04342f185d9045600745bd862d0421) (ReplayFast.packedGroup 6 0x1d0c175837f07aa1d1464a91b9189e0e1c61d4019800a006406f93cd035900f61498b9e80370ebc28b91e90e661cb40af811f0c5a1c0200cc019003500ee1468af280374df41f5843c803300ec00280070032069c00d803d0b0201745fe8993181e2efc6058f450c3e3b04a068c031742018c602848b0b461de439140639e8a3b040c1859b07320edc3c9874b2636216c4a680d304d609944368437024e3a7a02ec281178e318c9bc869b1275006e0d3803b003600f65fb8fd71745006e3ee87a300362ff462f8ba90d0e02e4a3d871f18ae0f8436288210e861bfc38083d52936061a00dc7dd076e0a045df8c0b174220bc41b833f2ac617fc60183e10035006600381a7000e001400c803b98aa30041408c188033006402e80630b121f8c01d803d075e145c8f4872d023e01d460a8bf7184e2e8c05c82af106e07b49d64075875e47a428b872d023e1ccc03a8bfd04fe25845f14075875e47a428b872d023e1ccc140820b0e0219341438bda80bb006401d82c700ba04ec03a834501070a04605405d80ba30545fb89051745017602e807597fa2ea46318f5300cb1a6c41d405d850210a44c98c0b006e2e8200cc01900ba018e6308c0d0502309202ec3390b121f7401e81df0d7e15a41ff403d98562fe41408c1080331f74417801900772f1cab08bbe8033006401d8c5f18160a04611403b906e0b1c18a890300360f841118c1b0502315a00dcc59180a0a0460e401997522e841408ba2800f00140038019284a001400d8007003200b464e8c790b02028457c812d186a08cc1e58bd129de327c0648c9a805b1f940884019803631e40168c9d0076326c0d28af9025a006461a403b983e31e40168c9d00360014003803b19362f4461a803d18922714a478c9f26a61d344a6895110b620f48cb884d01a6527c0aa8bb3228210ca01ec3a906a61fdc5d98c9f0636038201dcc1f17a20e7c1638581193600f462482b506760c54647803b193e0dbca6b403b8fbe00ea01ecc9b0e420e7c2c089c5060e523c64f880700d22eca016cc1f0036001400383a90fca418c5d9907f190a1c6401683cd034a0fc457c8335025a30d416e82b518925404a31402d97a21f9483f8695005a00f461a402d8fca41fc38c9063190a41842b8855517661a5416394e1027e20ec41f91931192523c64f8703293e326c9dc860702a646d41c18c8f0e1a02ea003c005000e00b461a812d01be2be2016cc79005a301c64e8687176602e4a3d8721193500b660380050036001c63c83ab0fca475419a802d2406069464f8af917663d4c41d91ed2a02546a016cbd1000e006c0028c0718f2326c0c187e507360b1c1e58bb301723d4c41d8841107e203c8c9894910c221cc0168c4900ea393415a8c9f0f2a166c5ad874d06e2032c90887c6805b1f941d591d50f360e6ca808bed005a06fc18c822d049219dca1e93910e32162ca7e82e0800f301c60f800717a2006c0d2828315f1001e6038c7900ba326c60f83c3003631e400287e5000e30d482c8c8514d231242f08c8f012a327c3a6859b17663d4c024c83b232625245ad826b0f8d001e60f83c303060124624833b056a528464f874d000e21e418940498fca0eaca80827f17d9006e63c80051936006c57c812d186a012464e80198b0222544a2880f003101260248c5b1936001463c801b15f204b461a834500c652a464f83bb20621ac4647888b10ee153462482b50e9a5212031c00518f2006c0d9404998b6001463c801b283e2be200dc01b009250940d84049980e012402ec1f51939012662d8c07003606c4a5480e7193e0eec02492e91e9a2eca024cc9b1e062ecc6478f5329264c6a00dcc9b18b6307c1db81b10036301c02e8c9d0b0201240318c9f0fde019203cd3f3129a0cd418d406598b62ecc14c8c35075a0f4c0748545245a323c98d874b129a0c6c7ee832522e9012664d8c5b18924ba402492810c4d018e64d8c5b07322ecc14c8c35043e0eb415c81d703aa223464283e326d60cd4a2c405d8036301c0d88c5b183e0edc64d83b10d2a2ecc2c1839700b6327c02e8c4925d256c433a84c7111602ac09a894906de0974a2882b506fe323c61a80e904be04a202ecc9b0362006c603805b193e307c02e8c35296632141e980e90a8a48b464781530e96165ca2888d526e9017662d90310a8a323a02dc7d70109012664d8c5b07323124ad8888d0a162eca01bc583076e0d1481886b10cea131c44580b7015e464c4a4807c8037316c1408c1e802b3eec3558166800b00540028df4803319245d940058032069400a8005003231e45e88bb30b06326c1d58c990f3601746038049193e006c1e580eb23ee1f3c36786d51892527461a808d020e0fbc28b942b0ab6080a00dcc9f078e32642cd81830756307c9c6869b051625344a8883b17da21345ad8265003631240318c3506b2072c02d83f1006e0dfc09a90492371018e1ce81f880370eac1e4950106ae018c61a82b903da006c0d08237020d018e64f8c99183e1aac3ca839d29c2438c466886d190a02ac15982cb05a238249ec947f03da020c88b405d87420a147a98297183e20ec5f683cb00ba327c0f28cdd189101763ed83c080b725ac898865c80930c343ed93650b161f04534805b190a31242f08c8e8033005464c8c5b00320a9457c4019802a326400280190362))) (q (ReplayFast.packedGroup 6 0x50945e3402fa63a318431e8c6318be1604017814710b600ee06590d6805f08cc1e880c9005e30aa01bd31d18c2160431e8c63034e2f1c5d48c5f006e30fc9a99183129a142c615403784660f440648c2b03e20eb406082f2805700ac06f804b0c7a320498e8c7f006e50945e5403798fa166c1b38c4303ca08cc1e88dab111617ec2ef802f875a0bca015c0df284a18f40158bd517b22b8c0178bc503ca15fa017c3bb15c60cfc2fe8b9c8057037c36482330c7a4c7401b8581007600ac0178afd053e2fc2017c02f04ee0852017cdab04fa222c49d80cb120e216a015c59b0d9208cc0f2862100561bec2fd888b111a07a44a48dab232e0e0c9b6837d04ee50343a280d9005d00ae0f2859b046622448dc867701563acc015403ba63a18f401b858119522c0430f8c3d00760a7c5fa403b873208cc0f2889118a219dc39395b0806f2bfc6558ca7006e313c0f2829f17e500de2cd83b90e9a0cfc9b6894f12a621ec40884db062500ae5db8367174d002e00380050032002c62a8c1900762eb462a83b7263a31fc63e802b190210241db82990b0a0e644da8f4500ca0144031940d031e31d42af8c7680571f7436288210dfe0f5433b80751885002e0038005003200ac0058037178e061462f8aef263a31842c08c150c7e318c1e288e301664a34759883b108a19dc4a48947225a4c6c44a9141082220746158c570e32161c29884b923de180c23b805302a24bb201bc8d90017102c60a931d18c22ea401b8c6318be166c1e281810b021e4c4d480470b3e014462b858700fa20f40058ebb0a6e11e4259805c80fb2534424931b1e72527c62c874502a6144a005c3a50b0220f48cb8fdd23863aec0c787a70016120409a8719121a13c202ec3a508bd01461d2936b22de04f449d919312922d6c068805c808f0e942c087a91d6624ec4a280b7015e464c4a4880f00ba063a01bc40b182a00dc62f87dd0d8a20843a186ff0e020f54349868d0c56112461f850918ae178462c40378786317c3ee8ba9263a318436288210e860bac31094c30e020dcc1bf83d518b2526c274864d038e30fc2cc83150b8a14f4030815d185612ec397952d275100ae0038005003200acaa7805107764c7401b8047184a308c5748ba301660a642fe8eb3182205cc0494047808e0a341cc83bb15fa2b8c570829915d60eb40e591c3129a223498d95b1038a207457683351e060ae49cf8094806f166c01b8c251846160430f83671822304c1d681cb05720d5417d82fd026a1c640798ba2806f00dc2c08399051a3d1457e88951d821ea43d38aeb15ea19dc38c883080a30144042805100f902165ee829f15d101f6146955080a34c740288c2518462ba42c08399174602cc9fc8eb3107a211433b888d128e56c444a8c1313a63042028c1ad0c7e0142023d31d006f0a3457f402b800e00140158018805f1c6438b402ba63a00ac01b802f0802011c06b807d0692069c5de407d877607144608675111a19dc055847f2386029c1b0929f27cd00be05080bb0b020eec30f808500fa00bc60886750156029a03ec59b06ce0e642c08f4500ca1e9c3228719026a01f419a83490bbe21645f0407d80ca3aec05585810c3e0eec03e80a7133d02866128ca713ae2ee45f9834900f900de01b8047263a00dc20080d7040a4c741db82990142033405580a90cea21141a48059067e251c5de8be103ae062a066c3b70532028416b80a70692016419f8bbd0fba2f8476c807f0d720772053c3ad053206041cc87932ac623041c6867507c619dc38d80b7111a097441e850b045a191418380a6806f00dc05dcc23050e2fc201bd31d006e0ee404280bb01563acc33a867700b21f7482040bb8b02187c066802f182217ec05d850b111903362c0861f0732028405d850b111a56c41438be081770b5c1d68e09060e0ae405d80590fba3c841ea83008177160430f83990f260ee40c1956311820e3433a85fb0cee1c6c05b888d04ba20f41168645014f21b409182b710060502050c28717bd02165d18287173d00deab28c24805700ac01b8047263a00dc20083990b020eec06b8299014202ac0548eb30cea211433b8335128e1e9c38c8fcf0109028698e803708020eec06b8299010a501c04a8677066a230204ac1cb2372281484e85e8810b069c5e1403787761e5498e8183006e16041cc808518462edc7a280650f4e1ea475d86450cee02aca038c3907ea543c168888b271620cc8c9826d16b502162c08085012a02ac054883b107a21144a4888d128e241c79c40958b360d9c2c0861f012a304c608835505720eb40e58643140902562c0861f07323d1403287a70f523b0432287190cee04d4a03899f1862018c8cc8c32810b166c1b3861f07322e8c5d28ba71e8a0d5415c937f0f4d00de6128ca713ae2ee401b8c3b075a072c03e8335067e313c15c82fb026a0194322407d8b060eec33a80b7015e0714263888b2326252402ed45100f900ae02e8085005501d619f88c080bb01741cc8581077202146548bbb0c3e01d2042c0850d8a56e4362882129860dcc1bf83d52372071c37d835b05550176042931d1956100498e8bb900ba02ac054883b2326208417583d5192a3eec6274085a63a1f746138ca919562eec1db8299073201d661e83ad0396470c44684d307c6314419a82b90c8624f202ed31d1042) (q (ReplayFast.packedGroup 6 0x1e45d18185000202ec60e8c191dc623bc47888f311f6252441e880b1022114c21585bf09a6309c1d6813518260f6c15c821f03aa4f6461292510606090413983350e322f749c48c208177148c60e4079805e308a02ccc1b0a3a3072017c82700f200bc02c820c812f148c5d8402f80b200bc1ed81850192025c2ee8317017502fe7a98c04812f000405f80970b2231dc6238c91094a4c2426940c98bba150c05f80c90b223b8c04b821f11e1032600080c1851e324205fc001051e486a04bc3b70e720a3c19f8c4a80b31a9c017c3df0b6202fc01787f10a8e0004177838919fe3e0c147874b192100be05f83af005e1a54a59800119fe0bbc02c80c117750166a59800105de33fc34a83af076e030464b85910e720cfc02c809718a103060008f8327761d2c0228c46805f03245dd80c9017e00bc07480c0805f00041778cff005e3e0a064c001019a032421440cd80020a04aaa40c98af23e0c1408046818356842a340bf817e560400080c1071102fe1ef85b10fde0edc05f9581000203245d68bb917762ec498d8593050e148c4a68951173e465c45c83630b6a19dc24f87030cae2eaa064c001050e030464b8cab17ea135c87840c18082325401585231f0502feac085c700820874640407980f21a9c9a240bb851e0db2054cbb505362e8203cc82700f24d140418ca9296602a434a83af0002324c1778f830eaa0114626407980f232a205cc0db023a51240d14079810e020c4138ca701d20e5c2c983ad076e085435280790aad02de3a58eec815f16c42a3853b05de4582054c5790ae6342a043d581176e01045dc4081810e0204014409f8e6a072c1d891b9070a0c0c0a2814301b6027c80f811c814f0ec40e5835907e2500470a837f0e5a46e4053892c81430ec40e5835912d625b405f80a905760282054c35912d6072c49e81a10e5a1ccc11b8061014f046c78740a182924ccc39a896b127a03fc15e81ef1259015e1d8873526660bf433b805704a1025e34a8891046e072c1aa81d924c502562ad85630ba60e02022c3d301d2024c0b7816901fe096c12e811d008a027a013c6950b16025c01387310129025e2c5872b004d02561c1820b1b71006e43a801a812703a4916408f86a60ae481a840c8113145c8f4860d040d021619c87d7060a05fc3b1822080fb162c20e82d3046e500a03ac23307b20ec43e7811701c629648e08899011d019611a937080c711c43548679046219a202ec1b9037620ca029c3c7112d0146390839f100d01265ce815d174d00fe3aa8c4c80330e941d18ba080170e7c1d28ba4800f001c37a8c5c800f0a3c2d44005800a001c0058019063a00fc98e8c1903522f2ca4781ab15e632048d9884d12a232041e18c7f18fa4d4c98d8c43021e2eb201fc1ab263a1fa42cf803f00920f7c0d48bc111c62b8c5eb8bd5078a4a3441d88451292251c98d91410d660f845e6404987524c743f4859b0092014c031805d0b360144946883b232625248d990c1182501465748aed00a2514c1f086b280c72e8c5708bb7295a2e9a029c5810b361fa4a808a6900a6018c02ecc2300ba2bf2031c3a50b02018c41283e1012e1acc3a5880710b61c84065810915d5018e0318c112a2a306a031c59b00a20176946934926c101464aa805115e9014e5d18ae1176e2e94a7391b280932bfc5dc8c2526c2212441e86491de230ec09a8289106a2fca01fd48f263a309c5808bbb1956160c946883b108a464c4318947291e2eec98e8cab074a2c0465483a90fd206a45ec83c3019e4c0435983e1191a1c7c3d586770dfe1a9401f8c51120609bc61e822d112200ea01fd50100770a245fa40198016001c0028049035618f400c8c0118fa2bcc6408bad007631fc7cc883b052a06a44a48be717960794044403b809206ac57980c5007500660058007000a01240d580c50c7a1fa400c8c0b1742303c5738583007e3034946883b108a25244a381a9112a2efc5fc935314d22fea01fcae700771fa41d5858900a6475200cc00b000e001402481ab018a0f7c00c803b007e017447181a929322f5a02ec1ab0092031401d803f0fd201747a9883b23262d6c065859f0d92126438086ff08ea061a02ec3cb17720e8c9bc893b052a3374104403b8fd20eac2c48ed30352475438c833500762f545ce8f53107e202c02e403b80c63d4c41d919300762d6a031c7e9075647542c48ae100a71b2416f8701259a548200cc00b000e001402481ab016a18f43f48ca916022eec1d08e23107e202c0318cab00a61a1ca3d83a70d921c7c8ea86ff0e0232341ac84590031018e3f483ab0b123b4c8ea8719066a017636482df0e02146c8334053995232ac6078bbb187a1a1c05c9502809301246008c1903560a0c57940498356014c024805d03522efa02ec04900ba0a0c0c4405d83522f02024c05d00922fdc6058bfb295a2b9a024c05d078e166c0248c230856304c41d874d232625245ad890b0f8d012614183c70b362bf45708aed1ea61d34024405d8b361fa402e8bf717422b9c9b08849107a19245348bf880bb017401f8283092501763f483ab2a020174574829517b90176141827f15c9014e0d5948f181e309c1418b00808f302c3a58c04806f308c3a58c1c805f2edc3a58bb08057329c3a58c948033379c32f400b800e001400c800b0056315401b804b005e) (ReplayFast.packedGroup 6 0x130c053945302ba185c65440d797aa2f145eb8bd9077a035a00ac01509ee1db40bd85b120b21f9429d82ef21a245f42809152802b009400a8579022a148c6269453195104561e185910b723224477815d1292312ca138c50804b2f4c5ea8bd9173a148c01241138b2213dc2bc8ee30b76486c2578e5681eb2f4c5ea8ae317b212bc29192a9284d0216017948f01be00bc07684f7006e004c0429581015e0f0c03884c3014e057464486670a46486c2528c7c815f16445e98bd717962e041d28b9c814f26946268c4f174e148c2bb80ba80e313dc177810f1cea3224478804902ba465c0388c4e810b0f3c27b817b0b621f6c042853b05de434405780f5014e50ea057c4f70fb62f4c5e584a5015d0446ac0811121e20bd2088c59124fe16ec2bb8ca6821f17342c884f705de16e42bb8c8a810b1f6c2a3401798be021462b801718c63154086c575012d02162b985e1012e30fc0428c62802b2eec5da8015174d042e6219453190103d60ae8bfb050a312a076c001002600dc01780ed01ea523c6a5810b179e0f0c63b8c951762324c64b80ef232625240cc8f3926a6054c3a280c3188d042e2d887e520b2092c534893f1926259c64b93bb188d03d6017800101da03d4084810398ee040c602410980022ec2081cfd7192903d62d887e520b2257c649896714d2311c9dd858e81db00dc009802f00022f3c2ca80ed18ee324464a8077894a19fc03b8bb081db31dc648841f192e091c3ed937b06a60d6499a40e5980a0a14648409ba7663d4a048c091107a465c04d8f53165e2cf2071d197195632345dd9141195103861e1859503364fc442685790ae62544686938d1a11037e00991ac819f2efc5eb8bcd019e2f62012c579004902ee1d2859527e232242dc91e300bd024e2bb86a280d70a04602405f80be05c40c74037806e304202cc081023900de0098c23174615e401b8c2700a6016201bc02f291e004c6118037184e014c5d1857900b3025c0008c1c806f004c0178bc10b2a30840008c19183a3d5c47788f12326465c7dd84630562304a017d1f5002700bc0098037034a305201bc0131822024c01b801300b2000460c8c1d15d2309c611857500d6164429185b511de23c44a4883d26360b545d1405995d2308461184af0002306460e80bb0aea16442da88f1232e037c23140378d4e00dc0d28092806f004c0498c11000230645748c27094e2e8c0f18c250fca309c2c985b127622fdca5980590a7600dc534876d22f9033e1d180ce8127004c0178c148027024c0d28013005e30aa049c01315d6004c01780e11856523c04940e1802630e461e8ba5078a15e400080971865035e2bb8096813f148c3a5881481270a4461b40178fae151a009c017005e004c1ed81a5175215e462f86a7012631740a980d717fa000462c8591016e43c447788f1119e22cc8cb8c55094a24cc63080e10a0a17cc2a78c57266619dc145848917c602ac04f40e18e8a1d3c8068c3f0d96090428840d7834a1a9c066c28518b9004e009801701ae0334570929906ba0bc4176909d15fd0336009812b01ae002400b83a707b60614066835d05720d4c40482f105da04d438c80d9028a139c1c588be81b316441778e750b7223c446380d91e6a329c8da8c8a81b32edc8da8bae819b1a9c00480cd1136036406fc7db015d03661488ca2819b1a9c09585910f4615dc44d85bb11e223cc41e9197101603349468ebb23f610445978c7b18fa310c05581350e3219dc291874f233a149c1a093508027005c353801301be2bea009c0d7002e004c3ed86a701b2303414e8ca281b316c400c80e10002226c2f885910a460364ad980a59702300203fc1d32b05004e00b80d7074e01fc76c86cb01c60d4c00980a481c7005c06b83a707b60fc2070cca118163e545db40a58c5e0f6c0c280a481bf0a1457340db841e31ea06ccbb5276a302206bc017005e1a9c4d38aee815b318462b8bfd015a317a05bc52318bd025e29180b6802f00bc00b8097034a2ea2067c59309a9025e00b8bbb0b262b840008bad176215d42538bb728a2025c11340cd85222ed2064cdc515cd026e5888b131b8a2c12038cc4d2282311201dc18b17e1005e01d802f002d019e7998c3e802f019c0008579034a317c00b8c5880cf0694631403b805e00042bc803b019a026c0338af715de416457a851d1f061d2c57e40678b260004033812b18ee301425393b080cf03341e280010af216c4033852318fa129c0598869084223d4415811300e2198c2a382ee80cf03341e285930af216c48218f830b721d543a588f5105631f425380b3022601c4331806714d2313204dc0cd0b260004359809b15e62bfc077894928a22bf204dc09b0a4603240f18c7c81371b6c1e280010af2410c7c186ad0d5e1d4401585930af216e4478883d276a4a3404d40cd878a00042bc80cf18f62bec64884a7019a3ba2067c3f305ca09ec579403b800215e42d88b011902318c64b84a70b224ec42dd8c0f11e220f49468cab019e1f940e8803a8137164c2bc85b911e2465c821879503020e9400787a71566026a067cb0105223292066c74b194103262918ca6805f00bc60880c9005e0332064c0c907b6209c47b9307012503260178ba5019200bc2bc8001186630f400bc523002d03361478c36819300bc61c4079893213e49ac402f805e)))) (q (q (ReplayFast.packedGroup 6 0x36c04594ed19022eec1648c0e8133026400c8001058e00542a382ef0e7a024e36c80011a96024c2dc4099800200643ed8d4b0db2024c2dc921b1eae31dc0858bca812723bc4789193129220f404580910046042c7dd8f39054d02460008c77017e2ec2045cbcb173a3d4c5df408787a20e9c1a983f080cf0ae41d3816a80c300648d64057907a465c06d84a5007d0156a6988f0807700ec607404f800201060818bb0807f300463f88e1175900ee64088b5195500e60338c62804b13dc3b68023004900a65dd8087175100962d8853b05de45f2011d2a5007e32a200fc1db18f9006600c82c7279a005200ecb9f17ce3d4c5ed4019858e005407c82c7002a3c64163801500461cf400c401b8072315200cc023003a151c1638015003213dc00f85b1003606d40f2812f20420d3c014803b1ff61efc06380248077164427b8523016e345c02040258bb642548bc9573048a0092014c01909ee0b1c00a801f03ca1db4aad83d7025e40841a781850b6214fc045887d075a11048d493d90132159c2ac81e70e6e105491584f2803b0b1c00a801f03ca008c00c84f70b6214ec1778ffb058e005400f801b0b2204bc3df801d07220ebc73a85b911e223ec41e91971022010406d80ad0536093a00ec023003213dc17785b10a760d3c7fd82c7002a04bc3df9021003e006c2c88cff018e16e484a88f12ae6465c00e85db015a45e414d802583fa300200ec19f1226007200fc025058e00542d8911b058e005478c8029058e00541eb819f003e0dd41bb803b04fa0d4403786311a06224c36780570fa6018402a81c11d8a028c24a4041994e32845c08c7c803f067c020802500460b1c00a801f057205bc0b4804f01fe05d2027c0250052008c020819f003e0ae401d82c7002a176c0f98321009d015e39b872f04e1013e0c283d7057236a402b838f04720b64027805511d1015e3c38f8b203a08041218bda807756040128023003213dc16380150b6214ec177810f1ff623c43df883d232e036c05682a10075007e00c84f7058e00541eb835f025e007c02b8233061d015e00c84f720420d3c163801507ae56243db80b8803f0f5c09781850b6214ec177801f1ff646a2020c0251b8100a60128023003213dc16380150f360ebc2a38f19005204bc3df801e80533c641d7879b07ae061415c816f032e05a40f98da9047200a4190814e803f0d7c00f4025858e005407c8023058e00540d28a690032009408888f129aa13dc0628f19287204040488af2804b008c1638015034a29a400c84f70b62151c29d82ef1e325354a1c877b020a01c484a4023804616c4020801909ee0b1c00a80250fe61fc488d83af07ae061448d80931b520e3c02b809f06aa085c488817c813f0ebc1a689d8804b0b1c00a80f9058e00540118359034a01cc1d3801909ee009448d8093047a0982039c27b11362bca012c5b106b2069404683a71e3207940978025018a16c429d82ef00e5008e163801501f20b1c00a802312360d44130409385720caa011c5b10fe20fbc2d887eb0fe20b1c00a808d00460d2c1c282b91471008e1638015034a008a039c969211201c605a8af280af07a408340418f3a1e6c3f5402fa2721404863402580fe0f5c0c287eb0eda1e6c39a838f0fa607a40f040239e3200641638015011a13dc17785b10a760e9c00f82b9011e07c4a66817729962c0a00fc34f025e533200cc019034a16c4095800115ee1acc39280c50162151c4b3830a80370e9c0e14019858e00546e080e70032000463b801f0aea31646498c9700823254011849f18d250943648c0500360a4c039808b17d5008e649857507763ba4a53874d0d4a311c22081e5180a0a4c5f5401f81ce16bc196905f03f6246c1c283770a5e18cc0379217060623b417f40198032007c000809318b2324c64a8041192d007e00c82c7002a16c47824019858e00546e080e7000231dc49f8c591922129414d8c050f9e11041918c470d4a297c64b4015805e03b42c88037002600541e482b906a6006400f8a690fca008cac083c3004a130c02b90f1194e32a45db8c7d104603ba02bc8ef11e2464c411883d03323f644ee8bbb1956056c0ab8432804b043c47788f11046038a011cbd517ae027c5ec401f8b62007c3f58a68803f0d4c15c83a709ee007c39a93331f1a0bf4308857d00461a7474c85e70ed1008e1a982b90792015a00fc4f707920d4c03880250786164417780e10196007c47785cd1dc62eba00fc79b06a60ae41e483a709ee464c0cc8153018618cc27282550ed23e3417e804f0bce007c42f814910ea493401180a10a2d01c615c80f500e223bc0898bbb15c250845da4071a326208c9808b00803300bca478015005e03b42c884f7006e004c1588071015e560400c80858b7243c490d8f5718f9006604283c306a60ae41d3859111de23c48c9819902a612f40648f35176a2eb45c080190516029c5cf40c986a60e9c6518285181a029c1458bf2814f07ac184408587860d4c15c83a709ee0bbc73a8c8927e2054c06580c32aa604d400f80d9249a1c6417e81d308260772038c35305720e9c2c8811111de23c48c98085078601c498081991fb208fc4aa8afb15fe2b840ad83fa810b2f5c79a8b9c80e323bc4789193232e4c0457d80c915fd005601780ed006e004c042801501ae0f0c1f6857700e2) (q (ReplayFast.packedGroup 6 0xf61c9808f2689009e01e8033004e315460a841f18b900ce0008c1d1922107c0514027807a0eec1c9802f0db200cc1d880270776164c2dd94a700be02c43558ca2807b02f461340338b220194074804900660134014c06501d2129424f8c4b005231b2019c3bb0f2a0e4c0c080010b7623bc47888fb129220f44088191031e3b5405583430596227c4438089045a031c12b83d3039a237a017cbad17462eec20f8bb48007005c0008003005e30ac5d28c2f186650945fc8fd71ea630ec41d94a9129230f42298c38805f039ca12802f065a52a448d803302a61dc45fd8ba718863f5c627402fa84a00bc62a80a717fa2ea47a9883d11e202dc771402f81ce0f5c36c80010b5a48b49bb815308de1dc40178181007a01040488f53003e40c46404041800220f44788041192e43c46544041907a23c4446883b12921e542c986b12ada3c5444284f9192500f66028c0f2062302a017cba1174e079401e40119902183c63f40038db2000405c8003005e17940208033002201162668c18806731545fe8ba91fae3182017c00329fe1b6400080c5005e029c63183c5012e317a017c6d9000201ac1c98011811e020a001c41b0005003660e8c2508ae308a001c0030bca000407485ad001a00440178c59176232540518785192e3f742c98032805f16b407485e50db216440178c551752318c6308fdd01de06043ca83c5129a23c42ab87c30b721a9403c402f8db20edc047802f1952009e0c085910b5a03a43ca8049004e543c058860f2ada16e435284f9093211bc9e38885111a02d41f1402780ca03a463f8c4f093e0f4c0138c708067026c35a402f80ca03a45dd80bb00922e9c014c3d3004f48b40b7816901fe0162008c6d90002004462c8bb1192a1e1464b80b1249d004607485ad001a179436c85910b7623bc4788949107a00445d48c6318c200e40c883c5084209d41e980ab00da48b4223811c80231b642c885bb0bca0edc04780290162329a006c6d90002306460e8c151746309c612805f0b220eec0c0860f0f2a543c07785b90d4a01e4ab640038db2005c000805b07621a540748045018a0d6c37d80c9000631645d88c9719261fe462340038002016c1d88695008a1db407480fd0b62008c00190a104d64464312942d002207fc013811d209a244c881806f05de14ec0068033005d0326000876d221601b484f802304d2108464b40c7983a305461380491825017e47d881111e2179460a8ba3184e017c61240c5983a305461390311845030e0728c1c817f148c5db40bd8712318a010c2330f9e008205dcbad093e2eaa05cc01500262f0a04dc3970302026c04480b5907624ec99d85be81370b2c16680f2812b01d41ec83b1046602548f485170de2026c34b86cd0f0102c61ce88f11fc623ea03fc5950af212947ab807f135502be2bc852321e24fc403fc8f1019620f403f811c811f0edc0474089878a1e54133407d8762162c04481c9076201f2056c001179d029e0008c58806711ec019407380e60012051c00118ed02561bc8094814306143e8409fab02001200ac2c70029019605e806481371e7c197403380660be204cc4a5013901a68c1806880ab165402a85b8812716542ba809a811f164429187ca80f7129c03d405d843218dc240845b0a02109c38e87888033464c0c18795078e017400c408d9076021e8c9894909fe527a03fc0ab119901ee45385ba80bf09d476a404fa9c220f447885290a921142024cf3310861c4201fc93b128a464c407819923261e4c0c1819b00ba017a012c3c7012d0066a4f807b16b5005e00b82c7002a00642d8802501aa06c201dc15d28a623743334025807e005c163801500c20eb411980190796023401d80491ee60374000804f0eda008c1f780252056556c32d82e30dd60ba2024c01700c20b1c00a9365002e01841638015007656041d680190b621fac000817b0eda013c057808500460fe447890d5238a0122027c001179e32545d894eb192d00ee04683cb075a08cc3cd816c802f00ec1638015117a005a023c00101f500ae63f8c0d1ea62ee200bc001002e555401580470a4631f46538fd7176d011e027802b807600ac82c803e802f000400c8d4b0056130c1638087002e56042dc88ef11e2252441e9197013e011c00f804f23f201fa043c019012500ae01d82c7002a22f400082ef058e0054131801900761b6c0158017800200646a5803b0db2024c2dc88f1107a024404580f1002e0ee400f80970e1e320203fd5811956318c4ee8bbb077202ea023d58106a60ae41638015074e16542dc88ef11e253b46558f35177500ae73a807f1a96060c2dc808711e21e541e3919720863bb4311802b008e0e8c00787a7156619f42fc8688810f32a46558c0f1026323203fc0cf17a9005e00c8bc718b2005c1e38c6280cf2f2c5ce8bd305922efa02bc001021631da01fc01923e900ee00c85b1036201fcac080190132021447880570b22465c04f88ef129220f406d803f03b647e401d91931f7602842ed8001058e00541d3835303ca019c04780870f922832050cc4317f64de4627409f857e2f2a04cc001179e31dc6488c05091a3252042c5910002021203fc01923ea0b1c00a83cb075e000400c809905720d4c1238d4b00c21b6404f85b905de03ac999834b1e0201fc34e409f8002352c47788f1107a) (ReplayFast.packedGroup 6 0x2eac080170b2a0f0c010800b00362e945fc8c39186e238426a803e8037005c010800b0b2a006c0528c08803716541428ca108ae006a010c595004231fa014caff08ae2bf2012c06115d500462c8896e800700040018595000e00940518c95002201dc6484025804a005c617800718fe115c63e40258022005c00380030b2a009461d8c3700162e02012c0030b2a00440148007004a00749b28020804b000c2ca8011000e010401280298dce009e22b8ca0804b000c1e185950022001c04f808511de464c0cd80d10332056c0a98fbb11e6202c47a880d115e23c441e89d71772329c651802b189e013c46690e30a4612940318065191604d4402805d18e2011c0574011803a523c008401d800600740038001192e000400b8c33192a26fc5d88069192500865dc8c0d0592328a00ec017000e027c0018027002200941e580070006005c04f85950042007400f8233078e025c6d58ca701de2eda012c017000e027c0018025004f30f41e38097187100960038003002e027c2ca8001001a00741e1801f012e329c4e88bb7001603bc8c98949010e2d6c9c58f39001e015406980d10d5e1ab43a886850bad007e65584571951007604f8c2f190231fc0288c7c800f005c0088007000200746498c331762013c2d58c82803b007400b8011000e1b640138003010a23bc8c98fbb18522e9c626804f0b56311200ec017000e009c0018595000200740518c91192630cc5d8804f0592320c03e8c04803b00940138011000e1b6404288f3101623c441e87db0756540403a8247003e036c00e83350a4618e43c8878f0e321d140bf8908804b009c00880070db20214478883d0fb60eaca8080250052007414b828b17ed00a6013800700221b6404280250fb60eaca80802918460a2c5f840298db2021401288f31016005c2918029006e0a2c5ef402980520a2c5cf807d009e2fa2014cba317ba013c1a382ad18350096478883d002e30dc5da8ca101b6013c03e8c86800f004400380270006000401280a3192e32446498575078e12947038ee9180a1d3414b8c4703ca2faa012c02700060094acb80570aea00ec0194025800600840998007804e00940008006804b00540138003004a15d401d8029005e314401c8c4c804b000c36c8024805f009c00185950aea00a404283c311de23c447a88f32326252441e88af101a202c0cc819b007a329465480630042148c0138ca5094a005461e89dd000603440ad8153078615d4032802f29c2438c4668805191a04d402e8c7300fe011e9958080807b514420f8ca0807315d4a28809d129e129443d8c370c32312a014c575184e308c04c8c20804f0044a47801700221f9400180010b62009c1e5802d004230cc0518c9717623014048839d012620ec66e8dab188e08ec0f9895912cd008636c8025005232a45db8c0b0042076a012cc81004a31f2014c52321e223bc4a491f91776024c60740278022000401480a3192e15d40138c470fca16c464993bb12ce0cc429040278052000400180a3183a15d400887e507560f24a8083f117d60cd4013827f180900a601480110fca000c00080570aea064c0bd959700461db486a815d0067314404b8c4c805300443f283ab000600041e4950107e21b6419a80270052308c5f8827f181500a636c90f111de23c44a4883d23f20074613827f181d009e00b87e50b2a418c34a907f05de1bfc38187190b721a9431a88ef11e223cc4a4883d10164e2c3c889c2804302340494011a416000e0008017000600845e58bcf17861644013801117a63d5c37388f117ae20f40148bd90fb62e7403394e1179a162c04a402980422f2c0008bcf0b2200445e98f5711e220f44778949002e2f0c3738bd7004e3ccc5e28133011500460108017178600045e7801100422e74001802700022f3c016808b107a23c40238ee2804f00845e08001179e16445e580171786000c5ce802717a6107c7ab86e717b223c45eb883d29c216ac5e640278006523c0108bcb0aea00045e78bd900a6025c5ea4021834a000a00dc0011922009c051401197ae115c5ea40078066325a001c5b103621b6400b8001030a000c00383d701ce00446158ba5186e30bc6198397094a0a6c2c88bf91702110461d86a50042529c48d8c3c8023039c000801118aa029c62e8ba90b221b9c7ab82c918c223bc5fe87cf01422524097891b0071004600080110e0e004400d80a90b2200a47ab82c911e223ec41e88110e222fec15081e5003900a636c80db107a23c4042401b803631ea008d2430021009e3738c948023110435286d90002004464880a306f6325a008c02708821a9436c8591007a004401494a7194a1b9c655403d87ae039c0c2800100423c62013c4410d4a039c1eb81850db200045d68bb1176a164437384a51772529c010891b1775001e00180b9004e001c5fe80cd1829001e0138001018601640138591000e306461082c917ed009e36c8017004e0f6c01e8c55014e305462e8ba9094a16442dd86e711de23c46308877107a538462f8c5701d248b403e81530df630fc1de91a2807b1b640008059007a030460e403d8b2200f4024804d063e00a601484a50e22207c651403d810a23c447d883d10225384388803d182601f460d4059841a2e8a024c049009b010460c40498b760edc14780b11945010661086e71849))) (q (ReplayFast.packedGroup 5 0x164c000800d186e30ec01284af10aa0a945fc8c2b0012381c0098bc2801700045d24007800e30f4000c003001e002c00d801100021acc72b85230029003e001800f0756003400585b1003200743f28001035e51b40ce8520803b006c2bc80110b26007c095801c803f001c27b85230046395c90d8c4d095e533a00dc0bf0211006600783ab0016003400c802d0fca000400895011cae5554018829511562f9a00cc0110b260064095801b003b00040398af72762301200dc1090033004400584f70a46395c5db8015915631f2007c0031b81002e00180151b82002c1ce8579001a006400d8593001e16e433b88f1107a465c466889501562bf48ec93b51815006e00f812b000e2c0465494d9181d00662bc80190b2616e4478883d119a2bfc0598c7e8033001c655400b803215dc00585930b7223c48cb8895176d00665dc80158022164c00c80150af216e4477894900864ed4455816102563ccc62140158db2005200cc0110b26370400d8579073a16e4478883d119a438c0558035026e00644558593276a15e42dc88ef18020eac00683d1001208cc8ec82571b56012c12880f7004100662c985b911de0034131801915c601c400680090025006e6e083ab001a2b8400d802d0fca2e84a80803080372b845da800d054607da00acba727762eda009c0f7014100360098027001a0052009c00315d2003600d8027078a00340098001003a22ac0518579012e31f200ecbb1176e1b6404b401b804e0f14003801d0002006c57b4027801a004c008c027000e00740008bbb19022c04008807a804f001c2bc85751a0d00865e588ab1785007e003801e80372bf40868af2802b00dc60c88ab1745002e5dd8007800637040018015000e5324005948f0036005c61d8bf9186e3e545d2401b802e2bac005c0072992002c00ad1ad2486001a005c0010d66523c014801b00160a74606400b8b22205c22b8c0a800f000c06f800b000e0054a47822917690056005800d000e16bc0bc87db291e0054000812b01850056163814b073a15e42d884f705de14ec04290bd11e204fc300883d1c4631d2006c0032359002e00a81a50016002400a8021004e004c148800c804f0054009800b001200a435940218016002435980150026523c00dc027194500562d89473002a002c00d80030255006e001802915d5002e005948f003600846108ba317ee3e540d28ae88043002c0d2800b0026006c010802b17422b9ca6d8c008057002c009801b050a0086a478c09176a00840d28afa8043523c72587211941006e005948f1946303414e81a515fd002ea47801b0016011200dc01717aa2f0c5eb84570159) (q (ReplayFast.packedGroup 1 0x129c61740098002002c0038009004a078c617400980023704004800d005a30ea004c0070016002400781e3000230ba007c001004900260058579000e) (ReplayFast.packedGroup 0 0x280170006002c0038593001200040078bf92762)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41978 : (runProg 6 (evenMask 217) (s41978,get4 s41978 0) p41978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h78 h80 h83 h88 h99 h102 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s41978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,Z6658,(R u1 Z3 1)⟩,⟨(R u24 Z1000 24),(R (R Z4180 u78 78) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z4957 u12 12) u76 76) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z5525,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z174,Z3589,(R Z6993 u104 104),Z174⟩,⟨(R u24 Z1203 24),Z4527,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1943,(R (R (R Z5028 u12 12) u76 76) u102 102),Z1943,Z1943⟩,⟨Z2749,(R Z5840 u124 124),Z2749,Z2749⟩⟩,⟨⟨(R u24 Z356 24),Z3769,(R Z7696 u64 64),(R u24 Z356 24)⟩,⟨Z1357,(R (R Z4750 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2209,(R (R Z5159 u78 78) u102 102),Z2209,Z2209⟩,⟨(R (R Z2891 u88 88) u104 104),Z6128,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4044,(R Z7839 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R Z4874 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z5353,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3066,Z6520,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3372,Z6694,(R u65 Z27 65)⟩,⟨(R u83 Z1025 83),Z4232,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R Z1761 u102 102),(R (R Z4975 u12 12) u76 76),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2578 49),Z5611,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3642,Z7126,(R u65 Z226 65)⟩,⟨(R u24 Z1219 24),(R Z4604 u102 102),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2042,(R (R (R Z5051 u12 12) u76 76) u124 124),Z2042,Z2042⟩,⟨(R Z2785 u102 102),Z5988,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u1 Z408 1),Z3825,(R Z7735 u99 99),(R u1 Z408 1)⟩,⟨(R u83 Z1394 83),Z4782,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2247,(R Z5205 u124 124),Z2247,Z2247⟩,⟨Z2959,Z6210,Z2959,Z2959⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4071 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1508 29),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2411 109),(R Z5386 u102 102),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6556,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,(R Z6797 u99 99),(R u65 Z62 65)⟩,⟨(R u24 Z1107 24),Z4319,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1826,(R (R Z4992 u12 12) u76 76),Z1826,Z1826⟩,⟨Z2650,(R Z5669 u124 124),Z2650,Z2650⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3691,Z7285,(R (R Z295 u78 78) u102 102)⟩,⟨(R u93 Z1293 93),Z4680,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R Z5073 u78 78),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2819 103),(R Z6026 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z483 u12 12),Z3876,Z7761,(R Z483 u12 12)⟩,⟨Z1422,Z4813,Z1422,Z1422⟩,⟨(R (R Z2294 u76 76) u124 124),Z5246,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z2997,(R Z6292 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z904,(R (R Z4099 u12 12) u76 76),Z904,Z904⟩,⟨(R u29 Z1566 29),(R (R Z4923 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2468 80),Z5420,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3233 u64 64),(R Z6584 u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3531,(R Z6850 u99 99),(R u1 Z101 1)⟩,⟨(R Z1147 u88 88),(R Z4387 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1860,(R (R Z5010 u12 12) u76 76),Z1860,Z1860⟩,⟨(R Z2679 u124 124),Z5772,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z331,Z3733,(R Z7523 u104 104),Z331⟩,⟨Z1333,(R (R (R Z4733 u12 12) u76 76) u78 78),Z1333,Z1333⟩,⟨Z2177,(R (R Z5099 u78 78) u124 124),Z2177,Z2177⟩,⟨Z2846,Z6074,Z2846,Z2846⟩⟩,⟨⟨(R Z534 u12 12),Z3984,(R (R Z7802 u64 64) u104 104),(R Z534 u12 12)⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z4840 u102 102),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2320 109),(R Z5324 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3042,Z6392,Z3042,Z3042⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z4120 u12 12) u76 76),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u24 Z1611 24),(R (R Z4940 u12 12) u76 76),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2511 113),(R Z5470 u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3300,(R Z6616 u104 104),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3331,Z6668,(R u1 Z9 1)⟩,⟨Z1004,Z4191,Z1004,Z1004⟩,⟨Z1730,(R (R Z4962 u12 12) u76 76),Z1730,Z1730⟩,⟨(R u113 Z2551 113),(R Z5542 u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z183,Z3613,(R Z7009 u104 104),Z183⟩,⟨(R u24 Z1207 24),(R Z4556 u102 102),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1948,(R (R (R Z5039 u12 12) u76 76) u124 124),Z1948,Z1948⟩,⟨Z2757,Z5859,Z2757,Z2757⟩⟩,⟨⟨(R u24 Z363 24),Z3794,(R Z7707 u104 104),(R u24 Z363 24)⟩,⟨Z1363,(R Z4756 u78 78),Z1363,Z1363⟩,⟨Z2221,(R Z5174 u78 78),Z2221,Z2221⟩,⟨(R u49 Z2901 49),Z6148,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4055 u12 12) u76 76),(R Z7848 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),Z4887,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),Z5362,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3073 u64 64),Z6528,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3385,(R Z6708 u64 64),(R (R u65 Z34 65) u81 81)⟩,⟨Z1035,(R Z4244 u124 124),Z1035,Z1035⟩,⟨(R Z1786 u39 39),(R (R Z4979 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2602 113),(R Z5620 u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,Z3649,(R (R Z7151 u64 64) u104 104),Z244⟩,⟨(R u24 Z1223 24),(R Z4615 u102 102),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2046,(R (R (R Z5055 u12 12) u76 76) u124 124),Z2046,Z2046⟩,⟨Z2791,(R Z5996 u99 99),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z434 65),Z3843,(R Z7742 u104 104),(R u65 Z434 65)⟩,⟨(R u83 Z1401 83),(R Z4790 u102 102),(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2254,Z5212,Z2254,Z2254⟩,⟨Z2968,Z6228,Z2968,Z2968⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4077 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1528 93),(R (R (R Z4910 u12 12) u76 76) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),Z5398,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3182 u64 64),Z6564,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,Z6832,(R u65 Z66 65)⟩,⟨Z1120,(R Z4336 u102 102),Z1120,Z1120⟩,⟨Z1830,(R (R Z4997 u12 12) u76 76),Z1830,Z1830⟩,⟨Z2654,Z5697,Z2654,Z2654⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3710,(R Z7370 u104 104),(R (R Z299 u78 78) u102 102)⟩,⟨Z1309,(R Z4711 u124 124),Z1309,Z1309⟩,⟨Z2151,(R (R Z5079 u78 78) u102 102),Z2151,Z2151⟩,⟨(R u103 Z2823 103),Z6036,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3880,(R (R Z7769 u99 99) u104 104),(R (R Z507 u76 76) u78 78)⟩,⟨Z1431,(R Z4817 u102 102),Z1431,Z1431⟩,⟨(R u45 Z2302 45),Z5297,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3004,(R Z6366 u99 99),Z3004,Z3004⟩⟩,⟨⟨Z908,(R (R Z4104 u12 12) u76 76),Z908,Z908⟩,⟨(R u93 Z1580 93),(R (R Z4927 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2480 80),Z5429,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3242,(R Z6592 u99 99),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3547,(R Z6856 u104 104),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u24 Z1156 24),Z4420,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5015 u12 12) u76 76),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2705,Z5784,Z2705,Z2705⟩⟩,⟨⟨(R u103 Z335 103),Z3739,(R (R Z7538 u64 64) u99 99),(R u103 Z335 103)⟩,⟨Z1341,(R (R Z4737 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2182,(R Z5109 u78 78),Z2182,Z2182⟩,⟨(R u24 Z2853 24),Z6082,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z550,Z4007,(R (R Z7807 u64 64) u104 104),Z550⟩,⟨(R u29 Z1472 29),Z4847,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),(R Z5331 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3046 u124 124),(R Z6400 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u83 Z969 83),(R Z4132 u78 78),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨(R u80 Z1644 80),(R (R Z4945 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2516 113),(R Z5475 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3310,(R Z6624 u104 104),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3339,Z6680,(R u1 Z15 1)⟩,⟨(R u24 Z1008 24),Z4207,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1736,(R (R Z4966 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z5573,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z190,Z3618,(R (R Z7015 u64 64) u104 104),Z190⟩,⟨(R u24 Z1211 24),(R Z4580 u124 124),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u103 Z2023 103),(R (R Z5043 u12 12) u76 76),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2771,Z5871,Z2771,Z2771⟩⟩,⟨⟨(R u24 Z372 24),Z3800,(R Z7717 u64 64),(R u24 Z372 24)⟩,⟨(R Z1381 u19 19),(R Z4764 u78 78),(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R Z2237 u99 99),(R (R Z5180 u78 78) u124 124),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u113 Z2928 113),Z6180,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4060 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1500,(R Z4898 u124 124),Z1500,Z1500⟩,⟨(R u45 Z2383 45),Z5375,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3078 u64 64),(R Z6538 u104 104),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3418,Z6721,(R u1 Z38 1)⟩,⟨(R u29 Z1057 29),Z4256,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1818,(R (R Z4984 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u113 (R u83 Z2614 83) 113),Z5639,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩⟩,⟨⟨Z261,Z3671,(R Z7240 u104 104),Z261⟩,⟨(R u24 Z1227 24),Z4651,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R Z2053 u39 39),(R Z5060 u78 78),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2809,Z6008,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z452 65),Z3860,(R Z7746 u104 104),(R u65 Z452 65)⟩,⟨(R u83 Z1406 83),Z4802,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2269,Z5221,Z2269,Z2269⟩,⟨Z2989,Z6256,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4083 u12 12) u76 76),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1535 93),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,Z5406,Z2435,Z2435⟩,⟨Z3201,(R (R Z6570 u99 99) u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R Z6839 u99 99),(R u65 Z70 65)⟩,⟨Z1139,(R Z4359 u124 124),Z1139,Z1139⟩,⟨Z1834,(R (R Z5001 u12 12) u76 76),Z1834,Z1834⟩,⟨Z2666,(R Z5723 u102 102),Z2666,Z2666⟩⟩,⟨⟨Z314,Z3718,(R Z7382 u64 64),Z314⟩,⟨Z1317,Z4719,Z1317,Z1317⟩,⟨Z2159,(R Z5087 u78 78),Z2159,Z2159⟩,⟨(R u103 Z2830 103),Z6058,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3885,(R Z7776 u99 99),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1438 u12 12),Z4824,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2312 45),Z5312,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3011,Z6376,Z3011,Z3011⟩⟩,⟨⟨Z923,(R (R (R Z4109 u12 12) u76 76) u124 124),Z923,Z923⟩,⟨(R u93 Z1590 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z5441,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3260,(R (R Z6599 u64 64) u99 99),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z141,Z3564,Z6863,Z141⟩,⟨(R u83 Z1186 83),Z4456,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R u45 Z1879 45),(R (R Z5019 u12 12) u76 76),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2719 113),Z5788,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3759,(R Z7542 u104 104),(R u103 Z342 103)⟩,⟨Z1345,(R (R Z4741 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2186,(R Z5113 u78 78),Z2186,Z2186⟩,⟨Z2867,Z6090,Z2867,Z2867⟩⟩,⟨⟨Z556,(R Z4016 u102 102),(R (R Z7811 u64 64) u104 104),Z556⟩,⟨(R u29 Z1483 29),Z4864,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,Z5338,Z2329,Z2329⟩,⟨(R Z3050 u124 124),(R Z6500 u99 99),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u83 Z979 83),(R (R Z4155 u78 78) u102 102),(R u83 Z979 83),(R u83 Z979 83)⟩,⟨(R Z1654 u88 88),(R (R (R Z4949 u12 12) u76 76) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2523 49),(R Z5480 u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3315 u124 124),Z6634,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,Z6684,(R u65 Z21 65)⟩,⟨(R u83 Z1018 83),(R Z4219 u102 102),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1754,(R (R (R Z4970 u12 12) u76 76) u102 102),Z1754,Z1754⟩,⟨Z2574,Z5580,Z2574,Z2574⟩⟩,⟨⟨Z194,Z3633,(R Z7030 u64 64),Z194⟩,⟨(R u24 Z1215 24),Z4588,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5047 u12 12) u76 76),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2781 u102 102),Z5962,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u80 Z384 80),Z3818,Z7728,(R u80 Z384 80)⟩,⟨(R u83 Z1388 83),Z4771,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R Z2241 u99 99),(R (R Z5191 u78 78) u124 124),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2946,(R Z6198 u99 99),Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4065 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1504 29),(R Z4902 u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),(R Z5379 u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6546,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3430,(R Z6740 u104 104),(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),Z4296,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1822,(R (R (R Z4988 u12 12) u76 76) u124 124),Z1822,Z1822⟩,⟨Z2646,Z5645,Z2646,Z2646⟩⟩,⟨⟨Z267,Z3677,(R (R Z7271 u64 64) u104 104),Z267⟩,⟨(R u93 Z1281 93),(R Z4663 u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R Z5069 u78 78),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2815,Z6016,Z2815,Z2815⟩⟩,⟨⟨Z466,Z3868,Z7752,Z466⟩,⟨Z1415,Z4809,Z1415,Z1415⟩,⟨(R Z2289 u124 124),Z5231,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z2993 u124 124),Z6270,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4088 u12 12) u76 76) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5410,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3208,(R Z6576 u99 99),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,Z6843,(R u1 Z89 1)⟩,⟨(R Z1143 u88 88),Z4376,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1838,(R (R Z5006 u12 12) u76 76),Z1838,Z1838⟩,⟨(R Z2675 u124 124),(R Z5760 u102 102),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z325 u39 39),Z3726,Z7516,(R Z325 u39 39)⟩,⟨Z1327,(R Z4727 u124 124),Z1327,Z1327⟩,⟨Z2173,(R (R Z5093 u78 78) u102 102),Z2173,Z2173⟩,⟨Z2835,(R Z6066 u99 99),Z2835,Z2835⟩⟩,⟨⟨Z529,(R (R Z3976 u12 12) u76 76),(R Z7798 u104 104),Z529⟩,⟨Z1450,(R Z4835 u124 124),Z1450,Z1450⟩,⟨(R u109 Z2316 109),(R Z5318 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3023,Z6384,Z3023,Z3023⟩⟩,⟨⟨Z928,(R (R Z4115 u12 12) u76 76),Z928,Z928⟩,⟨(R u93 Z1594 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),(R Z5464 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3293,(R Z6606 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z164,Z3574,(R Z6900 u64 64),Z164⟩,⟨(R u83 Z1192 83),(R Z4503 u124 124),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z1934,(R (R (R Z5024 u12 12) u76 76) u102 102),Z1934,Z1934⟩,⟨Z2737,(R Z5806 u102 102),Z2737,Z2737⟩⟩,⟨⟨(R u103 Z346 103),Z3763,Z7552,(R u103 Z346 103)⟩,⟨Z1353,(R (R Z4746 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2192,(R Z5150 u78 78),Z2192,Z2192⟩,⟨(R Z2887 u104 104),(R Z6098 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z560 u76 76),Z4035,(R Z7826 u64 64),(R Z560 u76 76)⟩,⟨(R u93 Z1487 93),(R Z4869 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z5345,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3056,Z6510,Z3056,Z3056⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R Z4172 u78 78),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4953 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),(R Z5506 u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3319,(R Z6651 u64 64),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,Z6662,(R u1 Z4 1)⟩,⟨(R u24 Z1001 24),(R Z4183 u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1712,(R (R Z4959 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R Z5529 u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z177,Z3591,Z6994,Z177⟩,⟨(R u24 Z1204 24),Z4531,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1945,(R (R Z5036 u12 12) u76 76),Z1945,Z1945⟩,⟨Z2750,Z5842,Z2750,Z2750⟩⟩,⟨⟨Z357,Z3773,(R Z7703 u99 99),Z357⟩,⟨Z1358,(R Z4752 u78 78),Z1358,Z1358⟩,⟨Z2210,(R (R Z5160 u78 78) u102 102),Z2210,Z2210⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6134 u99 99),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4047,Z7844,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R Z4875 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),Z5357,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3067,Z6522,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3375,(R Z6698 u64 64),(R u65 Z28 65)⟩,⟨Z1029,Z4235,Z1029,Z1029⟩,⟨Z1762,(R (R (R Z4976 u12 12) u76 76) u124 124),Z1762,Z1762⟩,⟨(R u49 Z2586 49),Z5613,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,(R Z7127 u64 64),(R u65 Z227 65)⟩,⟨(R u24 Z1220 24),(R Z4607 u102 102),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2043,(R (R Z5052 u12 12) u76 76),Z2043,Z2043⟩,⟨(R Z2786 u102 102),Z5990,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3829,(R Z7736 u99 99),(R u1 Z414 1)⟩,⟨(R u83 Z1395 83),Z4783,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2248,Z5206,Z2248,Z2248⟩,⟨Z2961,Z6212,Z2961,Z2961⟩⟩,⟨⟨Z776,(R (R Z4072 u12 12) u76 76),Z776,Z776⟩,⟨(R u29 Z1509 29),(R (R (R Z4907 u12 12) u76 76) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2412 109),(R (R Z5387 u102 102) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3158,Z6558,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R Z6798 u104 104),(R u65 Z63 65)⟩,⟨(R u24 Z1108 24),Z4331,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1827,(R (R (R Z4993 u12 12) u76 76) u102 102),Z1827,Z1827⟩,⟨Z2651,(R Z5674 u102 102),Z2651,Z2651⟩⟩,⟨⟨(R Z296 u102 102),Z3697,(R Z7291 u64 64),(R Z296 u102 102)⟩,⟨(R u93 Z1299 93),(R Z4683 u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,(R Z5075 u78 78),Z2136,Z2136⟩,⟨Z2820,(R Z6028 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z495,Z3877,(R Z7762 u64 64),Z495⟩,⟨Z1424,Z4814,Z1424,Z1424⟩,⟨(R u45 Z2297 45),Z5257,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2998 u124 124),Z6360,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z905,(R (R Z4100 u12 12) u76 76),Z905,Z905⟩,⟨(R u29 Z1567 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2471 80),Z5421,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3234 u64 64),(R Z6586 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3536,(R Z6851 u99 99),(R u1 Z103 1)⟩,⟨Z1148,(R Z4388 u102 102),Z1148,Z1148⟩,⟨Z1864,(R (R Z5011 u12 12) u76 76),Z1864,Z1864⟩,⟨(R Z2680 u124 124),(R Z5776 u124 124),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z332,Z3735,Z7525,Z332⟩,⟨Z1335,(R (R Z4734 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2178,(R Z5100 u78 78),Z2178,Z2178⟩,⟨(R u24 Z2847 24),Z6076,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z535 u12 12),Z3991,(R Z7803 u104 104),(R Z535 u12 12)⟩,⟨(R u29 Z1468 29),Z4842,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),Z5325,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3043,Z6394,Z3043,Z3043⟩⟩,⟨⟨(R Z934 u81 81),(R Z4123 u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4941 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z5471,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3304,(R Z6618 u104 104),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3333,(R Z6672 u64 64),(R u1 Z10 1)⟩,⟨Z1005,Z4196,Z1005,Z1005⟩,⟨Z1733,(R (R (R Z4963 u12 12) u76 76) u124 124),Z1733,Z1733⟩,⟨(R u113 Z2552 113),Z5544,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z186,Z3614,(R Z7010 u104 104),Z186⟩,⟨(R u24 Z1208 24),Z4568,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1949,(R (R Z5040 u12 12) u76 76),Z1949,Z1949⟩,⟨Z2762,(R Z5860 u124 124),Z2762,Z2762⟩⟩,⟨⟨(R u24 Z365 24),Z3795,(R Z7710 u104 104),(R u24 Z365 24)⟩,⟨Z1364,(R Z4758 u78 78),Z1364,Z1364⟩,⟨Z2222,(R (R Z5175 u78 78) u124 124),Z2222,Z2222⟩,⟨Z2916,Z6150,Z2916,Z2916⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4056 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1496 93),Z4888,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2361 109),Z5371,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3074 u64 64),(R Z6532 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3395,(R Z6710 u64 64),Z35⟩,⟨(R Z1041 u88 88),Z4247,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1787 u39 39),(R (R Z4980 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2603 113),(R Z5621 u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z3651,(R Z7157 u64 64),Z247⟩,⟨(R u24 Z1224 24),(R Z4616 u102 102),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2047,(R (R Z5056 u12 12) u76 76),Z2047,Z2047⟩,⟨Z2796,(R Z5998 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R Z7743 u104 104),(R u65 Z440 65)⟩,⟨Z1402,Z4793,Z1402,Z1402⟩,⟨Z2256,(R Z5213 u102 102),Z2256,Z2256⟩,⟨Z2978,(R Z6232 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4079 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1530 93),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5403,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3183,(R Z6566 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,Z6833,(R u65 Z67 65)⟩,⟨Z1127,Z4347,Z1127,Z1127⟩,⟨Z1831,(R (R Z4998 u12 12) u76 76),Z1831,Z1831⟩,⟨Z2660,(R Z5699 u124 124),Z2660,Z2660⟩⟩,⟨⟨Z300,Z3712,(R Z7372 u104 104),Z300⟩,⟨Z1310,(R Z4712 u124 124),Z1310,Z1310⟩,⟨Z2152,(R Z5082 u78 78),Z2152,Z2152⟩,⟨(R u103 Z2827 103),Z6040,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3881,(R (R Z7770 u99 99) u104 104),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1434 u12 12),Z4819,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2303 45),Z5302,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3005,(R Z6368 u99 99),Z3005,Z3005⟩⟩,⟨⟨Z920,(R (R Z4105 u12 12) u76 76),Z920,Z920⟩,⟨(R u93 Z1581 93),(R (R (R Z4928 u12 12) u76 76) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2482 u104 104),Z5433,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3243,(R Z6594 u99 99),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3550,(R Z6857 u104 104),(R u65 Z125 65)⟩,⟨(R u24 Z1158 24),Z4444,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1868 u99 99),(R (R Z5016 u12 12) u76 76),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u113 Z2708 113),Z5785,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3741,(R Z7539 u104 104),(R u103 Z336 103)⟩,⟨Z1342,(R (R Z4738 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2183,(R Z5110 u78 78),Z2183,Z2183⟩,⟨(R u24 Z2856 24),Z6084,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z551,Z4011,(R Z7808 u104 104),Z551⟩,⟨(R u29 Z1475 29),Z4848,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2325 109),Z5333,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3047 u124 124),Z6494,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u83 Z970 83),(R Z4136 u78 78),(R u83 Z970 83),(R u83 Z970 83)⟩,⟨Z1645,(R (R Z4946 u12 12) u76 76),Z1645,Z1645⟩,⟨(R u113 Z2518 113),(R Z5476 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3311 u124 124),(R (R Z6626 u64 64) u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3341,Z6681,(R u1 Z18 1)⟩,⟨Z1009,Z4212,Z1009,Z1009⟩,⟨Z1737,(R (R Z4967 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u113 Z2556 113),Z5576,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3619,Z7017,(R Z191 u76 76)⟩,⟨(R u24 Z1212 24),Z4583,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R (R Z5044 u12 12) u76 76) u124 124),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2773,Z5954,Z2773,Z2773⟩⟩,⟨⟨(R Z375 u16 16),Z3801,Z7725,(R Z375 u16 16)⟩,⟨(R Z1382 u19 19),(R Z4766 u78 78),(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2238,(R Z5181 u78 78),Z2238,Z2238⟩,⟨(R u113 Z2934 113),Z6192,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z724,(R (R Z4061 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1501 29),Z4899,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),Z5376,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6540 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3422,(R Z6723 u104 104),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),Z4261,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,(R (R Z4985 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z5640 u124 124),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩⟩,⟨⟨Z262,Z3672,Z7245,Z262⟩,⟨Z1254,Z4652,Z1254,Z1254⟩,⟨Z2083,(R Z5061 u78 78),Z2083,Z2083⟩,⟨(R Z2810 u39 39),Z6010,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z455,Z3861,(R (R Z7747 u64 64) u104 104),Z455⟩,⟨Z1409,Z4803,Z1409,Z1409⟩,⟨Z2270,Z5222,Z2270,Z2270⟩,⟨Z2990,(R Z6258 u99 99),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4084 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1553,(R (R (R Z4916 u12 12) u76 76) u78 78),Z1553,Z1553⟩,⟨Z2440,Z5407,Z2440,Z2440⟩,⟨Z3205,(R (R Z6571 u99 99) u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,(R Z6840 u104 104),(R u65 Z71 65)⟩,⟨Z1140,(R Z4360 u124 124),Z1140,Z1140⟩,⟨Z1835,(R (R Z5002 u12 12) u76 76),Z1835,Z1835⟩,⟨Z2667,(R Z5757 u102 102),Z2667,Z2667⟩⟩,⟨⟨Z317,Z3719,Z7390,Z317⟩,⟨Z1321,Z4720,Z1321,Z1321⟩,⟨Z2165,(R Z5088 u78 78),Z2165,Z2165⟩,⟨Z2831,Z6060,Z2831,Z2831⟩⟩,⟨⟨Z512,Z3886,(R (R Z7781 u64 64) u99 99),Z512⟩,⟨Z1440,Z4825,Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z5314,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3012,Z6378,Z3012,Z3012⟩⟩,⟨⟨Z924,(R (R (R Z4111 u12 12) u76 76) u124 124),Z924,Z924⟩,⟨(R u93 Z1591 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2495 49),Z5444,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3261,(R (R Z6600 u64 64) u99 99),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z147,Z3566,(R Z6868 u64 64),Z147⟩,⟨(R u83 Z1187 83),(R Z4459 u124 124),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R u45 Z1880 45),(R (R Z5020 u12 12) u76 76),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2720 113),(R Z5796 u102 102),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z343,Z3760,(R Z7543 u104 104),Z343⟩,⟨Z1347,(R (R (R Z4742 u12 12) u76 76) u102 102),Z1347,Z1347⟩,⟨Z2187,(R Z5137 u78 78),Z2187,Z2187⟩,⟨Z2868,Z6092,Z2868,Z2868⟩⟩,⟨⟨Z557,Z4024,(R (R Z7814 u64 64) u104 104),Z557⟩,⟨(R u93 Z1484 93),(R Z4865 u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z5341,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3051,(R Z6502 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u83 Z980 83),(R (R Z4156 u78 78) u102 102),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1659,(R (R Z4950 u12 12) u76 76),Z1659,Z1659⟩,⟨(R u49 Z2524 49),Z5499,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3316 u124 124),Z6636,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,(R Z6686 u64 64),(R u65 Z23 65)⟩,⟨(R u83 Z1019 83),(R Z4220 u102 102),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1758,(R (R Z4972 u12 12) u76 76),Z1758,Z1758⟩,⟨Z2575,Z5588,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),Z3635,(R Z7033 u64 64),(R u1 Z195 1)⟩,⟨(R u24 Z1216 24),(R Z4595 u102 102),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R (R Z5048 u12 12) u76 76) u124 124),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2782,Z5974,Z2782,Z2782⟩⟩,⟨⟨(R u80 Z390 80),Z3821,(R Z7731 u64 64),(R u80 Z390 80)⟩,⟨Z1390,Z4772,Z1390,Z1390⟩,⟨Z2242,Z5195,Z2242,Z2242⟩,⟨Z2947,(R Z6200 u99 99),Z2947,Z2947⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4067 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),Z4903,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),Z5380,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6548,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,(R Z6747 u64 64),(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),Z4308,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1823,(R (R Z4989 u12 12) u76 76),Z1823,Z1823⟩,⟨Z2647,Z5648,Z2647,Z2647⟩⟩,⟨⟨Z270,Z3679,Z7275,Z270⟩,⟨(R u93 Z1286 93),Z4668,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R (R Z5070 u78 78) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2816 103),Z6018,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z476,Z3873,(R Z7753 u64 64),Z476⟩,⟨Z1417,(R Z4810 u124 124),Z1417,Z1417⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5232 u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2994 u124 124),Z6272,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4095 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5411,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3209,(R Z6578 u99 99),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,(R Z6847 u64 64),(R u1 Z90 1)⟩,⟨(R Z1144 u88 88),Z4380,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1839,(R (R Z5007 u12 12) u76 76),Z1839,Z1839⟩,⟨(R Z2676 u124 124),Z5768,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z328,Z3729,Z7519,Z328⟩,⟨Z1329,(R Z4728 u124 124),Z1329,Z1329⟩,⟨Z2174,(R Z5096 u78 78),Z2174,Z2174⟩,⟨Z2840,(R Z6068 u99 99),Z2840,Z2840⟩⟩,⟨⟨Z530,(R Z3979 u78 78),(R Z7799 u104 104),Z530⟩,⟨(R (R Z1462 u76 76) u124 124),Z4836,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2317 109),Z5320,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3037,Z6386,Z3037,Z3037⟩⟩,⟨⟨Z929,(R (R Z4116 u12 12) u76 76),Z929,Z929⟩,⟨(R u93 Z1595 93),(R (R Z4937 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),Z5466,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3294,(R Z6608 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3575,(R Z6951 u104 104),(R Z165 u12 12)⟩,⟨(R u83 Z1193 83),Z4515,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z1936,(R (R (R Z5025 u12 12) u76 76) u102 102),Z1936,Z1936⟩,⟨Z2742,(R (R Z5811 u102 102) u124 124),Z2742,Z2742⟩⟩,⟨⟨Z347,Z3764,Z7559,Z347⟩,⟨Z1354,(R (R Z4747 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2197,(R Z5153 u78 78),Z2197,Z2197⟩,⟨(R Z2888 u88 88),Z6104,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z561 u76 76),Z4036,(R Z7831 u64 64),(R Z561 u76 76)⟩,⟨(R u93 Z1488 93),(R Z4870 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),(R Z5349 u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3060,Z6512,Z3060,Z3060⟩⟩,⟨⟨(R u83 (R Z986 u81 81) 83),(R Z4175 u78 78),(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4954 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z5508,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3320,(R Z6652 u64 64),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,Z6664,(R u1 Z5 1)⟩,⟨(R u24 Z1002 24),(R Z4184 u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1723,(R (R Z4960 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z5530,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z179,Z3595,(R Z7000 u64 64),Z179⟩,⟨(R u24 Z1205 24),Z4539,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1946,(R (R Z5037 u12 12) u76 76),Z1946,Z1946⟩,⟨Z2751,(R Z5851 u124 124),Z2751,Z2751⟩⟩,⟨⟨(R u24 Z359 24),Z3774,(R Z7705 u104 104),(R u24 Z359 24)⟩,⟨Z1359,(R Z4753 u78 78),Z1359,Z1359⟩,⟨Z2212,(R (R Z5163 u78 78) u102 102),Z2212,Z2212⟩,⟨Z2893,(R Z6138 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4051 u12 12) u76 76) u78 78),Z7846,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),Z4885,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),Z5358,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3068,Z6524,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3382,(R Z6700 u64 64),(R u65 Z30 65)⟩,⟨Z1030,Z4239,Z1030,Z1030⟩,⟨(R Z1763 u102 102),(R (R Z4977 u12 12) u76 76),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2587 49),(R Z5614 u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3645,(R Z7139 u99 99),(R u65 Z232 65)⟩,⟨(R u24 Z1221 24),(R Z4608 u102 102),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2044,(R (R Z5053 u12 12) u76 76),Z2044,Z2044⟩,⟨Z2787,Z5992,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z415 1),Z3830,(R (R Z7740 u64 64) u99 99),(R u1 Z415 1)⟩,⟨Z1396,Z4784,Z1396,Z1396⟩,⟨Z2250,Z5207,Z2250,Z2250⟩,⟨Z2962,Z6216,Z2962,Z2962⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4073 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1510 29),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5388 u102 102),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3179 u64 64),Z6560,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,Z6800,(R u65 Z64 65)⟩,⟨(R u24 Z1111 24),Z4332,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1828,(R (R Z4995 u12 12) u76 76),Z1828,Z1828⟩,⟨Z2652,(R Z5676 u102 102),Z2652,Z2652⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3707,(R Z7312 u104 104),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1304 u81 81),Z4692,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2146,(R Z5076 u78 78),Z2146,Z2146⟩,⟨(R u103 Z2821 103),Z6030,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z505,Z3878,(R Z7765 u64 64),Z505⟩,⟨Z1426,Z4815,Z1426,Z1426⟩,⟨(R u45 Z2298 45),(R Z5274 u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2999,Z6362,Z2999,Z2999⟩⟩,⟨⟨Z906,(R (R Z4101 u12 12) u76 76),Z906,Z906⟩,⟨(R u29 Z1568 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2474 80),(R Z5422 u102 102),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3235 u64 64),(R Z6588 u99 99),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3545,(R Z6852 u99 99),(R u65 Z115 65)⟩,⟨(R u24 Z1151 24),(R Z4411 u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R (R Z5012 u12 12) u76 76) u102 102),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2681,Z5779,Z2681,Z2681⟩⟩,⟨⟨(R u103 Z333 103),Z3737,(R (R Z7531 u99 99) u104 104),(R u103 Z333 103)⟩,⟨Z1336,(R (R Z4735 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2180,(R Z5101 u78 78),Z2180,Z2180⟩,⟨(R u24 Z2850 24),Z6078,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z536 u12 12),Z3992,(R Z7804 u104 104),(R Z536 u12 12)⟩,⟨(R u29 Z1469 29),Z4845,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),Z5327,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3044,Z6396,Z3044,Z3044⟩⟩,⟨⟨(R u83 Z967 83),(R Z4124 u78 78),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u80 Z1638 80),(R (R Z4942 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2513 113),Z5472,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3305,(R Z6620 u104 104),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3335,Z6674,(R u1 Z12 1)⟩,⟨(R u24 Z1006 24),Z4199,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1734,(R (R Z4964 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u113 Z2553 113),(R Z5553 u102 102),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3615,(R Z7011 u104 104),(R Z188 u76 76)⟩,⟨(R u24 Z1209 24),Z4575,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1950,(R (R Z5041 u12 12) u76 76),Z1950,Z1950⟩,⟨Z2764,(R Z5861 u124 124),Z2764,Z2764⟩⟩,⟨⟨Z366,Z3797,(R (R Z7711 u64 64) u104 104),Z366⟩,⟨Z1370,(R Z4761 u78 78),Z1370,Z1370⟩,⟨Z2225,(R Z5177 u78 78),Z2225,Z2225⟩,⟨(R u113 Z2921 113),Z6158,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4057 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1497 93),(R Z4891 u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2381 u78 78) u102 102),Z5372,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3075 u64 64),(R Z6534 u99 99),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3413,(R Z6712 u64 64),(R u1 Z36 1)⟩,⟨Z1042,Z4248,Z1042,Z1042⟩,⟨(R Z1788 u39 39),(R (R Z4981 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 (R u83 Z2605 83) 113),(R (R Z5622 u102 102) u124 124),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩⟩,⟨⟨Z255,Z3654,Z7165,Z255⟩,⟨(R u24 Z1225 24),(R Z4619 u102 102),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2048,(R Z5057 u78 78),Z2048,Z2048⟩,⟨Z2802,(R Z6000 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z441 65),Z3856,(R Z7744 u104 104),(R u65 Z441 65)⟩,⟨(R u83 Z1403 83),Z4799,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2259,Z5218,Z2259,Z2259⟩,⟨Z2979,Z6240,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R Z4080 u12 12) u76 76),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u93 Z1531 93),(R (R (R (R Z4912 u12 12) u76 76) u78 78) u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5404,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3195,(R Z6567 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,Z6837,(R u65 Z68 65)⟩,⟨Z1128,Z4352,Z1128,Z1128⟩,⟨Z1832,(R (R (R Z4999 u12 12) u76 76) u124 124),Z1832,Z1832⟩,⟨Z2661,Z5701,Z2661,Z2661⟩⟩,⟨⟨Z302,Z3715,(R (R Z7376 u64 64) u104 104),Z302⟩,⟨Z1311,Z4715,Z1311,Z1311⟩,⟨Z2156,(R Z5083 u78 78),Z2156,Z2156⟩,⟨Z2828,Z6046,Z2828,Z2828⟩⟩,⟨⟨(R Z509 u76 76),Z3882,(R (R Z7771 u99 99) u104 104),(R Z509 u76 76)⟩,⟨Z1435,Z4822,Z1435,Z1435⟩,⟨(R u45 Z2305 45),Z5309,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3006,(R Z6370 u104 104),Z3006,Z3006⟩⟩,⟨⟨Z921,(R (R Z4107 u12 12) u76 76),Z921,Z921⟩,⟨(R u93 Z1582 93),(R (R Z4930 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),(R Z5434 u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3258,(R Z6596 u99 99),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3555,(R Z6858 u104 104),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1164,Z4452,Z1164,Z1164⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z5017 u12 12) u76 76),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u113 Z2713 113),(R Z5786 u124 124),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z340,Z3756,(R Z7540 u104 104),Z340⟩,⟨Z1343,(R (R Z4739 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2184,(R Z5111 u78 78),Z2184,Z2184⟩,⟨(R u24 Z2859 24),Z6086,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z554,Z4012,(R Z7809 u104 104),Z554⟩,⟨(R u29 Z1476 29),(R Z4859 u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),Z5334,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3048 u124 124),Z6496,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u83 Z971 83),(R Z4151 u78 78),(R u83 Z971 83),(R u83 Z971 83)⟩,⟨(R u80 Z1648 80),(R (R Z4947 u12 12) u76 76),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z5477 u102 102),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨(R Z3312 u124 124),(R (R Z6628 u64 64) u104 104),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,Z6682,(R u65 Z19 65)⟩,⟨(R Z1013 u19 19),Z4215,(R Z1013 u19 19),(R Z1013 u19 19)⟩,⟨Z1752,(R (R Z4968 u12 12) u76 76),Z1752,Z1752⟩,⟨(R u113 Z2557 113),Z5577,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3620,(R Z7021 u64 64),(R Z192 u76 76)⟩,⟨(R u24 Z1213 24),Z4584,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R Z5045 u12 12) u76 76),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2775,Z5956,Z2775,Z2775⟩⟩,⟨⟨Z380,Z3813,(R Z7726 u64 64),Z380⟩,⟨Z1383,(R Z4767 u78 78),Z1383,Z1383⟩,⟨(R Z2239 u99 99),(R Z5188 u78 78),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u113 Z2939 113),Z6194,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4063 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1502 29),Z4900,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),Z5377,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6542,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3424,Z6724,(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),Z4263,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1820,(R (R Z4986 u12 12) u76 76),Z1820,Z1820⟩,⟨Z2628,Z5642,Z2628,Z2628⟩⟩,⟨⟨Z263,Z3674,(R Z7262 u99 99),Z263⟩,⟨(R u29 Z1255 29),Z4659,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),(R (R Z5064 u78 78) u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2811 u39 39),Z6012,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z459,Z3864,Z7748,Z459⟩,⟨Z1413,(R Z4804 u102 102),Z1413,Z1413⟩,⟨Z2273,Z5223,Z2273,Z2273⟩,⟨Z2991,(R Z6262 u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R (R Z4085 u12 12) u76 76) u102 102),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u29 Z1554 29),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2456 u64 64),Z5408,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3206,(R (R Z6572 u99 99) u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z87,Z3491,Z6841,Z87⟩,⟨Z1141,Z4364,Z1141,Z1141⟩,⟨Z1836,(R (R (R Z5003 u12 12) u76 76) u102 102),Z1836,Z1836⟩,⟨Z2670,(R (R Z5758 u102 102) u124 124),Z2670,Z2670⟩⟩,⟨⟨(R Z323 u39 39),Z3722,(R Z7397 u64 64),(R Z323 u39 39)⟩,⟨Z1322,(R Z4723 u124 124),Z1322,Z1322⟩,⟨Z2166,(R Z5089 u78 78),Z2166,Z2166⟩,⟨(R u103 Z2832 103),Z6062,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z524,(R (R Z3973 u12 12) u76 76),(R Z7789 u99 99),Z524⟩,⟨Z1441,Z4826,Z1441,Z1441⟩,⟨(R u109 Z2314 109),Z5316,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,Z6380,Z3018,Z3018⟩⟩,⟨⟨Z926,(R (R (R Z4112 u12 12) u76 76) u124 124),Z926,Z926⟩,⟨(R u93 Z1592 93),(R (R (R Z4934 u12 12) u76 76) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2498 49),Z5452,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3263,(R Z6602 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3568,Z6876,(R Z162 u12 12)⟩,⟨Z1190,(R Z4479 u102 102),Z1190,Z1190⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z5022 u12 12) u76 76) u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2731,(R Z5800 u102 102),Z2731,Z2731⟩⟩,⟨⟨(R u103 Z344 103),Z3761,(R Z7544 u104 104),(R u103 Z344 103)⟩,⟨Z1348,(R (R Z4744 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2188,(R Z5146 u78 78),Z2188,Z2188⟩,⟨Z2871,Z6094,Z2871,Z2871⟩⟩,⟨⟨Z558,Z4028,(R (R Z7817 u64 64) u104 104),Z558⟩,⟨(R u93 Z1485 93),Z4866,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z5342,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3054,(R Z6504 u104 104),Z3054,Z3054⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R Z4163 u78 78),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4951 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z5501,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3317,Z6644,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R Z6688 u64 64),(R u65 Z24 65)⟩,⟨(R u83 Z1023 83),Z4227,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R Z1759 u102 102),(R (R Z4973 u12 12) u76 76),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2576 49),Z5592,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3639,(R Z7087 u104 104),(R u1 Z206 1)⟩,⟨(R u24 Z1217 24),(R Z4596 u102 102),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5049 u12 12) u76 76),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R Z2783 u102 102),Z5976,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3823,(R (R Z7733 u99 99) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u83 Z1391 83),Z4777,(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨Z2243,Z5196,Z2243,Z2243⟩,⟨Z2950,(R Z6202 u104 104),Z2950,Z2950⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4068 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z5381,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6550,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,Z6761,(R u1 Z44 1)⟩,⟨(R Z1091 u81 81),Z4312,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1824,(R (R Z4990 u12 12) u76 76),Z1824,Z1824⟩,⟨Z2648,(R Z5651 u124 124),Z2648,Z2648⟩⟩,⟨⟨Z276,Z3689,(R Z7277 u64 64),Z276⟩,⟨(R u93 Z1287 93),Z4672,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R Z5071 u78 78),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2817,Z6020,Z2817,Z2817⟩⟩,⟨⟨Z477,Z3874,(R Z7758 u64 64),Z477⟩,⟨Z1418,Z4811,Z1418,Z1418⟩,⟨(R (R Z2292 u76 76) u124 124),Z5233,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z2995 u124 124),Z6284,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z883,(R (R Z4096 u12 12) u76 76),Z883,Z883⟩,⟨(R u29 Z1564 29),(R (R Z4921 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5416 u124 124),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3211,(R Z6580 u99 99),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,(R (R Z6848 u99 99) u104 104),(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),Z4383,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1858,(R (R Z5008 u12 12) u76 76),Z1858,Z1858⟩,⟨Z2677,Z5770,Z2677,Z2677⟩⟩,⟨⟨Z329,Z3730,(R Z7521 u64 64),Z329⟩,⟨Z1330,Z4731,Z1330,Z1330⟩,⟨Z2175,(R Z5097 u78 78),Z2175,Z2175⟩,⟨Z2841,(R Z6070 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z531,(R Z3980 u78 78),(R Z7800 u104 104),Z531⟩,⟨(R (R Z1463 u76 76) u124 124),Z4837,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2318 109),Z5321,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3038,Z6388,Z3038,Z3038⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z4117 u12 12) u76 76),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1604,(R (R Z4938 u12 12) u76 76),Z1604,Z1604⟩,⟨(R u113 Z2508 113),Z5468,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3298,(R Z6610 u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3585,(R Z6991 u64 64),(R Z166 u12 12)⟩,⟨(R Z1198 u88 88),(R Z4519 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1937,(R (R (R (R Z5026 u12 12) u76 76) u102 102) u124 124),Z1937,Z1937⟩,⟨Z2743,(R Z5813 u102 102),Z2743,Z2743⟩⟩,⟨⟨Z353,Z3765,(R Z7560 u64 64),Z353⟩,⟨Z1355,(R (R (R Z4748 u12 12) u76 76) u124 124),Z1355,Z1355⟩,⟨Z2198,(R (R Z5154 u78 78) u124 124),Z2198,Z2198⟩,⟨(R (R Z2889 u88 88) u104 104),Z6108,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4040 u124 124),(R Z7832 u64 64),(R Z562 u76 76)⟩,⟨(R u93 Z1489 93),(R Z4872 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z5350,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3061,Z6514,Z3061,Z3061⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R Z4176 u78 78),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4955 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z5515,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3321,Z6654,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3328,Z6666,(R u1 Z8 1)⟩,⟨Z1003,(R Z4188 u78 78),Z1003,Z1003⟩,⟨Z1729,(R (R Z4961 u12 12) u76 76),Z1729,Z1729⟩,⟨(R u113 Z2550 113),Z5531,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z180,Z3596,(R Z7003 u99 99),Z180⟩,⟨(R u24 Z1206 24),(R Z4553 u102 102),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1947,(R (R Z5038 u12 12) u76 76),Z1947,Z1947⟩,⟨Z2754,(R Z5857 u124 124),Z2754,Z2754⟩⟩,⟨⟨Z360,Z3793,(R Z7706 u104 104),Z360⟩,⟨Z1360,(R Z4754 u78 78),Z1360,Z1360⟩,⟨Z2219,(R (R Z5164 u78 78) u102 102),Z2219,Z2219⟩,⟨(R u49 Z2895 49),Z6146,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4052 u12 12) u76 76) u78 78),(R Z7847 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R Z4886 u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z5361,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3072,Z6526,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,Z6704,(R u65 Z32 65)⟩,⟨Z1031,Z4240,Z1031,Z1031⟩,⟨Z1773,(R (R Z4978 u12 12) u76 76),Z1773,Z1773⟩,⟨(R u49 Z2589 49),Z5616,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3647,(R Z7145 u104 104),(R u65 Z233 65)⟩,⟨(R u24 Z1222 24),(R (R Z4612 u102 102) u124 124),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2045,(R (R (R Z5054 u12 12) u76 76) u124 124),Z2045,Z2045⟩,⟨Z2789,(R Z5994 u99 99),Z2789,Z2789⟩⟩,⟨⟨(R u1 Z420 1),Z3835,(R Z7741 u104 104),(R u1 Z420 1)⟩,⟨(R u83 Z1400 83),Z4788,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2253,Z5208,Z2253,Z2253⟩,⟨Z2965,Z6224,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4075 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1527 93),(R (R (R Z4909 u12 12) u76 76) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),(R Z5389 u102 102),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3181 u64 64),Z6562,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R Z6831 u104 104),(R u65 Z65 65)⟩,⟨Z1114,(R Z4335 u102 102),Z1114,Z1114⟩,⟨Z1829,(R (R Z4996 u12 12) u76 76),Z1829,Z1829⟩,⟨Z2653,Z5694,Z2653,Z2653⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3708,Z7355,(R (R Z298 u78 78) u102 102)⟩,⟨Z1307,(R Z4700 u124 124),Z1307,Z1307⟩,⟨Z2150,(R Z5077 u78 78),Z2150,Z2150⟩,⟨Z2822,Z6034,Z2822,Z2822⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3879,(R Z7767 u64 64),(R (R Z506 u76 76) u78 78)⟩,⟨Z1428,Z4816,Z1428,Z1428⟩,⟨(R u45 Z2299 45),(R Z5283 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3000,Z6364,Z3000,Z3000⟩⟩,⟨⟨Z907,(R (R Z4103 u12 12) u76 76),Z907,Z907⟩,⟨(R u29 Z1569 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2477 80),Z5427,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3237,(R Z6590 u99 99),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,(R (R Z6855 u64 64) u99 99),(R u65 Z116 65)⟩,⟨(R u24 Z1152 24),Z4416,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5014 u12 12) u76 76),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u49 Z2682 49),(R Z5780 u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z334,Z3738,(R Z7533 u99 99),Z334⟩,⟨Z1337,(R (R Z4736 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2181,(R Z5102 u78 78),Z2181,Z2181⟩,⟨Z2852,Z6080,Z2852,Z2852⟩⟩,⟨⟨(R Z537 u12 12),Z3996,(R Z7806 u104 104),(R Z537 u12 12)⟩,⟨(R u29 Z1471 29),(R Z4846 u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),Z5329,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3045,(R Z6398 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u83 Z968 83),(R Z4128 u78 78),(R u83 Z968 83),(R u83 Z968 83)⟩,⟨(R u80 Z1642 80),(R (R (R Z4943 u12 12) u76 76) u102 102),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2515 113),(R Z5474 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3306,(R Z6622 u104 104),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3337,Z6678,(R u1 Z13 1)⟩,⟨(R u24 Z1007 24),Z4200,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1735,(R (R Z4965 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u113 Z2554 113),(R Z5555 u102 102),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3616,(R Z7012 u104 104),(R Z189 u76 76)⟩,⟨(R u24 Z1210 24),Z4576,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u103 Z2019 103),(R (R Z5042 u12 12) u76 76),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2769,(R Z5863 u124 124),Z2769,Z2769⟩⟩,⟨⟨(R u24 Z369 24),Z3799,Z7712,(R u24 Z369 24)⟩,⟨Z1376,(R Z4763 u78 78),Z1376,Z1376⟩,⟨(R Z2236 u99 99),(R Z5179 u78 78),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u113 Z2927 113),Z6178,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4059 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1499 93),Z4896,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,(R Z5373 u102 102),Z2382,Z2382⟩,⟨(R Z3077 u64 64),(R Z6536 u99 99),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,Z6713,(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),Z4252,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,(R (R (R Z4982 u12 12) u76 76) u102 102),Z1789,Z1789⟩,⟨(R u113 Z2612 113),(R Z5623 u102 102),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z256,Z3656,(R Z7207 u104 104),Z256⟩,⟨(R u24 Z1226 24),(R Z4620 u102 102),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2050,(R Z5059 u78 78),Z2050,Z2050⟩,⟨Z2805,Z6006,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z446 65),Z3858,(R Z7745 u104 104),(R u65 Z446 65)⟩,⟨(R u83 Z1404 83),Z4800,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R Z2266 u12 12),Z5220,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2982,Z6252,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R (R Z4081 u12 12) u76 76),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u93 Z1533 93),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2424 109),(R Z5405 u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3196,(R Z6568 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3467,(R Z6838 u64 64),(R u65 Z69 65)⟩,⟨Z1131,Z4356,Z1131,Z1131⟩,⟨Z1833,(R (R Z5000 u12 12) u76 76),Z1833,Z1833⟩,⟨Z2664,Z5713,Z2664,Z2664⟩⟩,⟨⟨Z308,Z3716,Z7377,Z308⟩,⟨Z1315,Z4716,Z1315,Z1315⟩,⟨Z2157,(R Z5086 u78 78),Z2157,Z2157⟩,⟨(R u103 Z2829 103),Z6048,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z510 u78 78),Z3883,(R (R (R Z7775 u64 64) u99 99) u104 104),(R Z510 u78 78)⟩,⟨(R Z1437 u12 12),(R Z4823 u124 124),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2306 45),(R Z5311 u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3009,(R Z6372 u104 104),Z3009,Z3009⟩⟩,⟨⟨Z922,(R (R Z4108 u12 12) u76 76),Z922,Z922⟩,⟨(R u93 Z1583 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2492 49),Z5439,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3259,(R (R Z6598 u64 64) u99 99),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3560,(R (R Z6862 u64 64) u104 104),(R u83 (R u65 Z128 65) 83)⟩,⟨(R Z1174 u19 19),Z4455,(R Z1174 u19 19),(R Z1174 u19 19)⟩,⟨Z1871,(R (R (R Z5018 u12 12) u76 76) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2714 113),(R Z5787 u124 124),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3758,(R Z7541 u104 104),(R u103 Z341 103)⟩,⟨Z1344,(R (R Z4740 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2185,(R (R Z5112 u78 78) u124 124),Z2185,Z2185⟩,⟨(R Z2861 u64 64),Z6088,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z555,(R Z4015 u102 102),(R Z7810 u104 104),Z555⟩,⟨(R u29 Z1477 29),Z4861,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),(R Z5337 u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3049 u124 124),(R Z6498 u99 99),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u83 Z972 83),(R Z4152 u78 78),(R u83 Z972 83),(R u83 Z972 83)⟩,⟨(R u80 Z1651 80),(R (R Z4948 u12 12) u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2522,(R Z5479 u102 102),Z2522,Z2522⟩,⟨(R Z3313 u124 124),Z6632,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,Z6683,(R u65 Z20 65)⟩,⟨(R u83 Z1017 83),Z4216,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1753,(R (R Z4969 u12 12) u76 76),Z1753,Z1753⟩,⟨(R u113 Z2558 113),Z5579,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3632,Z7029,(R Z193 u76 76)⟩,⟨(R u24 Z1214 24),Z4587,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R Z5046 u12 12) u76 76),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2778,Z5958,Z2778,Z2778⟩⟩,⟨⟨(R u80 Z381 80),Z3816,Z7727,(R u80 Z381 80)⟩,⟨(R Z1386 u19 19),Z4770,(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨(R Z2240 u99 99),(R (R Z5190 u78 78) u124 124),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2942,Z6196,Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4064 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1503 29),(R Z4901 u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),Z5378,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6544,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,(R Z6730 u64 64),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),(R Z4280 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,(R (R Z4987 u12 12) u76 76),Z1821,Z1821⟩,⟨Z2645,Z5643,Z2645,Z2645⟩⟩,⟨⟨Z265,Z3675,(R Z7265 u104 104),Z265⟩,⟨Z1278,Z4660,Z1278,Z1278⟩,⟨Z2107,(R Z5066 u78 78),Z2107,Z2107⟩,⟨(R Z2812 u39 39),Z6014,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z465,Z3866,Z7749,Z465⟩,⟨Z1414,Z4806,Z1414,Z1414⟩,⟨Z2279,Z5225,Z2279,Z2279⟩,⟨Z2992,(R Z6264 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4087 u12 12) u76 76) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),(R (R (R (R Z4918 u12 12) u76 76) u78 78) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2457 u16 16),(R Z5409 u124 124),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3207,(R Z6574 u99 99),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z6842,Z88⟩,⟨(R Z1142 u88 88),Z4368,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1837,(R (R Z5005 u12 12) u76 76),Z1837,Z1837⟩,⟨Z2673,(R Z5759 u102 102),Z2673,Z2673⟩⟩,⟨⟨(R Z324 u39 39),Z3725,(R Z7514 u104 104),(R Z324 u39 39)⟩,⟨Z1323,(R Z4724 u124 124),Z1323,Z1323⟩,⟨Z2171,(R Z5090 u78 78),Z2171,Z2171⟩,⟨(R u103 Z2833 103),Z6064,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z525,(R (R Z3975 u12 12) u76 76),(R Z7797 u104 104),Z525⟩,⟨Z1444,Z4831,Z1444,Z1444⟩,⟨(R u109 Z2315 109),Z5317,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3020,Z6382,Z3020,Z3020⟩⟩,⟨⟨Z927,(R (R Z4113 u12 12) u76 76),Z927,Z927⟩,⟨(R u93 Z1593 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z5453,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3292,(R Z6604 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3572,(R Z6893 u104 104),(R Z163 u12 12)⟩,⟨(R u83 Z1191 83),Z4499,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z5023 u12 12) u76 76) u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2734,(R (R Z5804 u102 102) u124 124),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z345 103),Z3762,(R (R Z7545 u64 64) u104 104),(R u103 Z345 103)⟩,⟨Z1349,(R (R Z4745 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2189,(R (R Z5148 u78 78) u102 102),Z2189,Z2189⟩,⟨Z2877,Z6096,Z2877,Z2877⟩⟩,⟨⟨(R Z559 u76 76),Z4032,Z7825,(R Z559 u76 76)⟩,⟨(R u93 Z1486 93),Z4867,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),(R Z5343 u102 102),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3055,Z6508,Z3055,Z3055⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),(R Z4164 u78 78),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4952 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z5505,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3318,Z6648,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,Z6690,(R u65 Z25 65)⟩,⟨(R u83 Z1024 83),Z4228,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R Z1760 u102 102),(R (R Z4974 u12 12) u76 76),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2577 49),(R Z5608 u102 102),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,(R Z7120 u104 104),(R u65 Z221 65)⟩,⟨(R u24 Z1218 24),(R Z4599 u102 102),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2041,(R (R Z5050 u12 12) u76 76),Z2041,Z2041⟩,⟨(R Z2784 u102 102),Z5986,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z406,Z3824,(R Z7734 u99 99),Z406⟩,⟨Z1393,(R Z4781 u124 124),Z1393,Z1393⟩,⟨Z2245,Z5197,Z2245,Z2245⟩,⟨Z2958,Z6208,Z2958,Z2958⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4069 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1507 29),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5383 u102 102),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6552,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,Z6795,(R u1 Z45 1)⟩,⟨Z1095,Z4316,Z1095,Z1095⟩,⟨Z1825,(R (R Z4991 u12 12) u76 76),Z1825,Z1825⟩,⟨Z2649,Z5668,Z2649,Z2649⟩⟩,⟨⟨Z285,Z3690,Z7280,Z285⟩,⟨(R u93 Z1292 93),Z4679,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R Z5072 u78 78),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2818,Z6022,Z2818,Z2818⟩⟩,⟨⟨Z478,Z3875,Z7760,Z478⟩,⟨Z1420,Z4812,Z1420,Z1420⟩,⟨(R (R Z2293 u76 76) u124 124),Z5234,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2996 u124 124),Z6286,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z894,(R (R Z4097 u12 12) u76 76),Z894,Z894⟩,⟨(R u29 Z1565 29),(R (R Z4922 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5417,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),(R Z6582 u99 99),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3528,(R Z6849 u99 99),(R u1 Z99 1)⟩,⟨Z1146,Z4384,Z1146,Z1146⟩,⟨Z1859,(R (R (R Z5009 u12 12) u76 76) u124 124),Z1859,Z1859⟩,⟨(R Z2678 u124 124),(R Z5771 u124 124),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u103 Z330 103),Z3732,(R Z7522 u99 99),(R u103 Z330 103)⟩,⟨Z1331,Z4732,Z1331,Z1331⟩,⟨Z2176,(R Z5098 u78 78),Z2176,Z2176⟩,⟨(R u24 Z2844 24),(R Z6072 u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z533 u12 12),Z3983,(R Z7801 u104 104),(R Z533 u12 12)⟩,⟨(R (R Z1464 u76 76) u124 124),Z4839,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2319 109),Z5322,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3041,Z6390,Z3041,Z3041⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z4119 u12 12) u76 76),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1606,(R (R Z4939 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z5469,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3299,(R Z6612 u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3586,(R Z6992 u99 99),(R Z167 u12 12)⟩,⟨(R u24 Z1202 24),(R Z4520 u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1940,(R (R (R Z5027 u12 12) u76 76) u102 102),Z1940,Z1940⟩,⟨Z2748,Z5839,Z2748,Z2748⟩⟩,⟨⟨Z354,Z3767,(R Z7689 u104 104),Z354⟩,⟨Z1356,(R (R Z4749 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2199,(R (R Z5158 u78 78) u102 102),Z2199,Z2199⟩,⟨(R (R Z2890 u88 88) u104 104),Z6116,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z563 u76 76),Z4043,Z7835,(R Z563 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z4873 u102 102) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),Z5351,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3062,Z6516,Z3062,Z3062⟩⟩,⟨⟨Z989,(R (R Z4179 u78 78) u124 124),Z989,Z989⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4956 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),(R Z5523 u102 102),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3323,Z6656,Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41978 ok41978)
