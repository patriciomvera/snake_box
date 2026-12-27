import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s33787 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 1098960780235833366) (lf 57349)) (node (lf 88255274414891845003001860) (lf 1144008873016803372) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 98967723868206) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1130538757541249062) (lf 16443547845) (lf 16443547845))) (node (node (lf 11208417415) (lf 3178869) (lf 1153049059096592422) (lf 11208417415)) (node (lf 3020251147) (lf 6420223628153316507676) (lf 3020251147) (lf 3020251147)) (node (lf 15772262603) (lf 117659958689846) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 129752774836312) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1215997190170861574) (lf 13087522846) (lf 1108015258624950342) (lf 1215997190170861574)) (node (lf 12148170899) (lf 9371702681051725103134) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 747682759421771784) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798732086116386390070) (lf 1062924286098538504) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 14429642899) (lf 13423108168) (lf 14429642899) (lf 14429642899)) (node (lf 1548467) (lf 9371756729744811786280) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 1130494775867523092) (lf 8523603999) (lf 8523603999)) (node (lf 3547567) (lf 1107963581578280974) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597573) (lf 3260743) (lf 90164651556900) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 900819990696493110) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377215173) (lf 9298077843139431333934) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 138005084799032) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004101) (lf 3359103) (lf 134148203872312) (lf 13490004101)) (node (lf 7315234853) (lf 9297933718055750565916) (lf 7315234853) (lf 7315234853)) (node (lf 1062970472097464516) (lf 9371900858127027437632) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1958063) (lf 1071986464089030764) (lf 1958063) (lf 1958063))) (node (node (lf 79724190736521) (lf 13087604776) (lf 140753998102616) (lf 79724190736521)) (node (lf 93089501971846011145191444) (lf 7084369466302363254814) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287332425) (lf 1062934733338279944) (lf 53332287332425) (lf 53332287332425)) (node (lf 1040507) (lf 675616915288408076) (lf 1040507) (lf 1040507))) (node (node (lf 253979) (lf 15033172035) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 8265060171711282511912) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457315920) (lf 85222217941014) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277077) (lf 8560036929110215540756) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3293529) (lf 1044925280483409956) (lf 2483134469)) (node (lf 2751782949) (lf 13422952520) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 7896071253637961613364) (lf 1646665) (lf 1646665)) (node (lf 15638241449) (lf 1107993268728021060) (lf 15638241449) (lf 15638241449))) (node (node (lf 7453250302387237781643) (lf 100065222246435) (lf 1098986069003124804) (lf 7453250302387237781643)) (node (lf 3154468903) (lf 7527136358968959959068) (lf 3154468903) (lf 3154468903)) (node (lf 184724396580936) (lf 117661166649416) (lf 184724396580936) (lf 184724396580936)) (node (lf 7986913395) (lf 630578719991365640) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465171) (lf 1135002774548742190) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772796951) (lf 9298077834343338311710) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728715) (lf 1130494775330652172) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 882782498684698636) (lf 2089087) (lf 2089087))) (node (node (lf 10551960965571011592206) (lf 10470162460) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12684992669) (lf 7379481350381815316524) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 137999715598372) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 1153055654958497812) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3309923) (lf 1107976775717552166) (lf 1105927)) (node (lf 3825541129) (lf 17046831230) (lf 3825541129) (lf 3825541129)) (node (lf 57729259970569) (lf 123157382692916) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 138005219033158) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479093893) (lf 756694358065217564) (lf 9076861041537218084932) (lf 112710479093893)) (node (lf 1071961176664260750) (lf 117658213859356) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762089264516544363790356) (lf 139652204838996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461525) (lf 1044909887320424456) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295670933) (lf 1144014369366499382) (lf 14295670933) (lf 14295670933)) (node (lf 1107989974220161174) (lf 7379472340983537303592) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305045) (lf 1107962482402443276) (lf 15101305045) (lf 15101305045)) (node (lf 17249050849) (lf 675618014128947214) (lf 17249050849) (lf 17249050849))) (node (node (lf 1843393) (lf 864783497096069160) (lf 1843393) (lf 1843393)) (node (lf 12953575599) (lf 9298023798844391161900) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 91269867438118) (lf 7852597349) (lf 7852597349)) (node (lf 3457327) (lf 82468070162454) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155655) (lf 3408193) (lf 9076897045045469675542) (lf 155655)) (node (lf 99517145063557) (lf 954858788178526254) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 100067235512366) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 10402447416) (lf 1892455) (lf 1892455))) (node (node (lf 9740205152082650513412) (lf 3211639) (lf 107757508788280) (lf 9740205152082650513412)) (node (lf 11745468587) (lf 7822176177757792567324) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 139650191573046) (lf 15772246155) (lf 15772246155)) (node (lf 69826438291503) (lf 138005084799064) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731956871) (lf 774711499381112872) (lf 130849266401360) (lf 9731956871)) (node (lf 16308920467) (lf 7895981169550786134046) (lf 16308920467) (lf 16308920467)) (node (lf 103366625961301253300994070) (lf 882790748243132424) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805995245751) (lf 1062924286098604040) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12282159239) (lf 1008918479804039244) (lf 12282159239) (lf 12282159239)) (node (lf 1564851) (lf 100066832859176) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 137998641971220) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 6124994653782087483412) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3244363) (lf 140748494667812) (lf 1597575)) (node (lf 96218610196615) (lf 12214992950) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111747289221) (lf 117659421818926) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 107762541969476) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490266249) (lf 3506559) (lf 130849266401336) (lf 13490266249)) (node (lf 95119232770189) (lf 6715425576528734748700) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 9371909865326282195008) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 1108015258624950299) (lf 16040911023) (lf 16040911023))) (node (node (lf 79724123619464) (lf 1144021519011135528) (lf 9076897092324469669996) (lf 79724123619464)) (node (lf 134702322573477) (lf 9371765731446508404766) (lf 134702322573477) (lf 134702322573477)) (node (lf 1549291054346960968) (lf 1098963530357309448) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2056427) (lf 738667309400621068) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 17046986878) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 116559507521576) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668572) (lf 137998776188950) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326231) (lf 1044916484390191124) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 1107975676206120996) (lf 4630814725)) (node (lf 3825541159) (lf 963882480107700300) (lf 3825541159) (lf 3825541159)) (node (lf 40136939708425) (lf 9371810779537410097204) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 16844980294) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 109960827043875) (lf 1062957271447371844) (lf 42334217805837)) (node (lf 7449468967) (lf 105563585773596) (lf 7449468967) (lf 7449468967)) (node (lf 16309199059) (lf 8265096220299510841420) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 738665109437841416) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 12080144436) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 117658348077086) (lf 65424767508519) (lf 65424767508519)) (node (lf 1663131) (lf 1130511268005314572) (lf 1663131) (lf 1663131)) (node (lf 141304358953199) (lf 1044912086343794700) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10671546511) (lf 783713206245113886) (lf 10671546511) (lf 10671546511)) (node (lf 1564735) (lf 7084360466799689891884) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 137999715713060) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 738672806958759958) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3228009) (lf 882796792335859750) (lf 4764803079)) (node (lf 92919941079177) (lf 6420178592157042720796) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745161) (lf 7379562420672666271798) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726061) (lf 10402594896) (lf 15906726061) (lf 15906726061))) (node (node (lf 7526974222789667537028) (lf 10469531676) (lf 129749620490310) (lf 7526974222789667537028)) (node (lf 4362461225) (lf 138548935098396) (lf 4362461225) (lf 4362461225)) (node (lf 121510330671253) (lf 139652339056726) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 882780299124572168) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117110136283269) (lf 1008911876090232867) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558581) (lf 9297933724652820332584) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353237) (lf 747682759824424974) (lf 16980353237) (lf 16980353237)) (node (lf 3162371) (lf 738668407972724750) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 963862688898400296) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 9298059827641410191404) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 91269867552806) (lf 7315693637) (lf 7315693637)) (node (lf 3309873) (lf 1107967979624529942) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3178821) (lf 747687702794911780) (lf 548875)) (node (lf 125906229502117) (lf 1144009972528431150) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 105564793733166) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274535) (lf 10402594872) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731907719) (lf 3187075) (lf 5906153528) (lf 9731907719)) (node (lf 15772016811) (lf 9297915703657241051164) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 9371846814931498893376) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718443) (lf 1062977065811017832) (lf 17114718443) (lf 17114718443))) (node (node (lf 96217938911371) (lf 878307491728326696) (lf 1108015258624950352) (lf 96217938911371)) (node (lf 31339638579221) (lf 7379481342685233922078) (lf 31339638579221) (lf 31339638579221)) (node (lf 135254830145746) (lf 74775045652488) (lf 135254830145746) (lf 135254830145746)) (node (lf 135805189939383) (lf 1153049057083326472) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100615985488007) (lf 1144026463994478659) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466539) (lf 105564391079976) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 1062934734143586324) (lf 17114587295) (lf 17114587295)) (node (lf 3178765) (lf 738671706507608084) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3244369) (lf 90165322760228) (lf 1335443)) (node (lf 100617059360903) (lf 918839886764146752) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 138550143057966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621353597059760168) (lf 138001863278660) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 5033271307) (lf 92368640737315) (lf 1108016358136594488) (lf 5033271307)) (node (lf 130304812884109) (lf 9371756723147742019612) (lf 130304812884109) (lf 130304812884109)) (node (lf 15973728458) (lf 138551351017536) (lf 15973728458) (lf 15973728458)) (node (lf 17248936169) (lf 140753327317100) (lf 17248936169) (lf 17248936169))) (node (node (lf 3422740499) (lf 918828892922937388) (lf 3422740499) (lf 3422740499)) (node (lf 134702322458773) (lf 7896071241543333707806) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 140747891343368) (lf 1810643) (lf 1810643)) (node (lf 114852565098911132447113276) (lf 8707601870102859120652) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164998020038606868) (lf 711654512695427100) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107757) (lf 9298122875837170237480) (lf 8389107757) (lf 8389107757)) (node (lf 876647) (lf 1071941933532561430) (lf 876647) (lf 876647)) (node (lf 3473693) (lf 9002893894868871446548) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 1107975676206186532) (lf 13221568645)) (node (lf 57728185999399) (lf 963886878154211412) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745223) (lf 9298059832039456702516) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 138004279394374) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049483) (lf 1335440) (lf 140750642348100) (lf 95118293049483)) (node (lf 96218744414351) (lf 109961632350236) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309182611) (lf 123158993305676) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 747672308692598792) (lf 2007157) (lf 2007157))) (node (node (lf 14295408787) (lf 1144013269854871604) (lf 14295408787) (lf 14295408787)) (node (lf 93694038668630720082395158) (lf 9298167906335885885470) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389402717) (lf 85221547114508) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099734106302) (lf 1044912086343876620) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302673) (lf 918821195066474526) (lf 1302673) (lf 1302673)) (node (lf 8523358271) (lf 98967589650476) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 1130531060825522212) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 9002749780780306956310) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617434119) (lf 3195245) (lf 1107976775717666854) (lf 2617434119)) (node (lf 92919873962120) (lf 7526983236581629083676) (lf 92919873962120) (lf 92919873962120)) (node (lf 127556839309448) (lf 105565330604086) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906676941) (lf 129752774836304) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980976582788) (lf 774708756708950046) (lf 17180524614) (lf 7527046286980976582788)) (node (lf 167128854790184) (lf 6420223629252828135454) (lf 167128854790184) (lf 167128854790184)) (node (lf 1098999269653364884) (lf 139654889193596) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298262528114529304756) (lf 1153029265873731592) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47830836371475) (lf 1135012670153392192) (lf 47830836371475) (lf 47830836371475)) (node (lf 1405154423445291048) (lf 8264925063722461151272) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 16980353181) (lf 85221681266702) (lf 16980353181) (lf 16980353181)) (node (lf 3227907) (lf 738668410120208398) (lf 3227907) (lf 3227907))) (node (node (lf 1368227) (lf 810742500590780460) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 116559775957036) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 91269867700262) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 82469278236694) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 8781397866791225835556) (lf 1106053)) (node (lf 8412526037914533249156) (lf 12080775220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 109962840309806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 129752774836280) (lf 7986798663) (lf 7986798663))) (node (node (lf 13490004103) (lf 3416479) (lf 135247849635896) (lf 13490004103)) (node (lf 3020251149) (lf 7379472334386467536924) (lf 3020251149) (lf 3020251149)) (node (lf 130305886871749) (lf 7896161332227578953792) (lf 130305886871749) (lf 130305886871749)) (node (lf 1958119) (lf 1130537662458789992) (lf 1958119) (lf 1958119))) (node (node (lf 10671480967) (lf 954870334661230632) (lf 1099008059235991640) (lf 10671480967)) (node (lf 31339638464533) (lf 9371729702649489375262) (lf 31339638464533) (lf 31339638464533)) (node (lf 135254830145686) (lf 85221278679048) (lf 135254830145686) (lf 135254830145686)) (node (lf 1112522164304265398) (lf 6051171644292049518604) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1237129) (lf 14227767363) (lf 1237129) (lf 1237129)) (node (lf 2056363) (lf 109962437656616) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600517712) (lf 140754333892628) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244303) (lf 8560027921910960783380) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3539287) (lf 1098968476817080356) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 1144019868133081152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027664485213765386246) (lf 7896026217641687826484) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1621353596925313064) (lf 1130531062973005892) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 11476770955) (lf 94567664025635) (lf 107758045675588) (lf 11476770955)) (node (lf 1062952877763674252) (lf 7896026204447548293148) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15973728398) (lf 7896125307828606435400) (lf 15973728398) (lf 15973728398)) (node (lf 15973843176) (lf 1130538762373087342) (lf 15973843176) (lf 15973843176))) (node (node (lf 14161207443) (lf 1135001672419213347) (lf 14161207443) (lf 14161207443)) (node (lf 1098977826827436180) (lf 9371810767442782191646) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827027) (lf 698140415009931276) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131196) (lf 1107962482066391052) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506572181645) (lf 819740903752515612) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980123837) (lf 138549740404776) (lf 16980123837) (lf 16980123837)) (node (lf 876611) (lf 1130538756467507222) (lf 876611) (lf 876611)) (node (lf 3408159) (lf 1044916484390453268) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3162467) (lf 882796790993584166) (lf 11074183301)) (node (lf 7046766629) (lf 14362476630) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874309) (lf 116560312827956) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 138004682096710) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787525) (lf 138549405024380) (lf 1098986069003272260) (lf 112709673787525)) (node (lf 131403384938639) (lf 9298077833243826683932) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 117661971955796) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724904574675183108148) (lf 1153012773199069192) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12147990677) (lf 12215148598) (lf 12147990677) (lf 12147990677)) (node (lf 135802505322663) (lf 9372080983420424912926) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820701) (lf 1062934733606715404) (lf 6241820701) (lf 6241820701)) (node (lf 17249067261) (lf 1107962482066653196) (lf 17249067261) (lf 17249067261))) (node (node (lf 1581213) (lf 1144001176435408926) (lf 1581213) (lf 1581213)) (node (lf 4228243487) (lf 100067101294636) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 1130537657895387172) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 747680007421476886) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 1062940778773020710) (lf 10134560903)) (node (lf 127554691580040) (lf 86871887822876) (lf 127554691580040) (lf 127554691580040)) (node (lf 7181279307) (lf 8265060179407863906358) (lf 7181279307) (lf 7181279307)) (node (lf 15906480301) (lf 138005219033168) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961448981879698046982) (lf 918823944785068062) (lf 134148203937862) (lf 9961448981879698046982)) (node (lf 3557187603) (lf 7895963155152276619294) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 698139315229851656) (lf 1761367) (lf 1761367)) (node (lf 65428660084791) (lf 1062924286098456584) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10256777031044682629126) (lf 918844288233209928) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 516123) (lf 7084360464600666636328) (lf 516123) (lf 516123)) (node (lf 8523620447) (lf 140754333843470) (lf 8523620447) (lf 8523620447)) (node (lf 3326211) (lf 1153012773601722382) (lf 3326211) (lf 3326211))) (node (node (lf 29140078370853) (lf 918828891647868972) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 9298167914032467279916) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 1062940781927301158) (lf 15638241445) (lf 15638241445)) (node (lf 3211577) (lf 82469278318614) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 9003056025554968707094) (lf 90117)) (node (lf 99517413531813) (lf 819750799357165614) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 7084369475098456277038) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 140754334040102) (lf 16443547813) (lf 16443547813))) (node (node (lf 1122313) (lf 3195253) (lf 9076861025044543668262) (lf 1122313)) (node (lf 7181017131) (lf 6641584557038233780252) (lf 7181017131) (lf 7181017131)) (node (lf 13758980235) (lf 123157516910646) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 138004547862616) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96216999387275) (lf 1134996726899245086) (lf 1108019656671526982) (lf 96216999387275)) (node (lf 16308936883) (lf 6420241643651337650206) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003799) (lf 1130494775062216712) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798700558169410289718) (lf 1098953083654373384) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10671546503) (lf 13423370312) (lf 10671546503) (lf 10671546503)) (node (lf 1548459) (lf 7379517376979811090472) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 85222083723284) (lf 15101321431) (lf 15101321431)) (node (lf 3383707) (lf 9076861011850404134926) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138823) (lf 3293511) (lf 90165322645540) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 918834389206007862) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 8265096203806836424750) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 135250333057080) (lf 15638257831) (lf 15638257831))) (node (node (lf 11342585993) (lf 3383707) (lf 135247849717816) (lf 11342585993)) (node (lf 7315234829) (lf 9371720694350722990108) (lf 7315234829) (lf 7315234829)) (node (lf 990904631520952460) (lf 8265105220901695832128) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718443) (lf 1130534364192292972) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731956877) (lf 1134999476013858856) (lf 9076861061328427384936) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 8264961087021922041886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691792317210438565960) (lf 1130533257969762312) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2072827) (lf 675616915825278988) (lf 2072827) (lf 2072827))) (node (node (lf 1286299) (lf 15033983072) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 112161460944936) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401323098192) (lf 137998776074262) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162391) (lf 9002758786880050085908) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3342681) (lf 1062939679261327396) (lf 4630618117)) (node (lf 31338833174565) (lf 1135017066924834888) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453701) (lf 8265006135112823734324) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474212521) (lf 1130538759554515012) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1155085) (lf 100066498052150) (lf 140750642266180) (lf 1155085)) (node (lf 3154468879) (lf 7822284264148849655836) (lf 3154468879) (lf 3154468879)) (node (lf 1728595) (lf 123158724870216) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 630578720528236552) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509587) (lf 864790088797028387) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424767508531) (lf 9371864810638310735902) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056403) (lf 85221546852364) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902398014) (lf 8560172032700990390284) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960982613777399830) (lf 1134992877669023772) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091053) (lf 7527055302971760164908) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 882795697320525860) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 6125057705276382412822) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3342691) (lf 140748628885542) (lf 1006706695)) (node (lf 7046897705) (lf 1144052853481914492) (lf 7046897705) (lf 7046897705)) (node (lf 57730333810761) (lf 138550545711156) (lf 57730333810761) (lf 57730333810761)) (node (lf 13429720636300764741676) (lf 17181139014) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112711552835717) (lf 774708756574732316) (lf 1153055658179723332) (lf 112711552835717)) (node (lf 1071961176664227982) (lf 9298122869240100470812) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 9372081013107238862932) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 1107960283043135496) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516339626117) (lf 954868679756505152) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107986125593821334) (lf 7527046293573482151976) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305037) (lf 1130538755796418572) (lf 15101305037) (lf 15101305037)) (node (lf 17249050817) (lf 675618015336906766) (lf 17249050817) (lf 17249050817))) (node (node (lf 1008911880251736208) (lf 900812294115098664) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12953575583) (lf 9371810775139363586092) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 137999849816102) (lf 7047258181) (lf 7047258181)) (node (lf 3178801) (lf 82469278122006) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548871) (lf 3506497) (lf 1153055655092715542) (lf 548871)) (node (lf 125906229469349) (lf 963865987433283630) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 7822284274044454305838) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 16844898360) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205152082650513412) (lf 3252619) (lf 107758045659192) (lf 9740205152082650513412)) (node (lf 11611234443) (lf 7895963154052764991516) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 9372080996614564446262) (lf 1679437) (lf 1679437)) (node (lf 1648378493627318318) (lf 138005219033176) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 96217938927759) (lf 783718705078321192) (lf 134148203937872) (lf 96217938927759)) (node (lf 8929043885775664726162) (lf 8264916051025648255006) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 882780302010253320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323415) (lf 1098953083654438920) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14429642887) (lf 13690830883) (lf 14429642887) (lf 14429642887)) (node (lf 1564843) (lf 9297978760649094119464) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 137998642118676) (lf 14967038111) (lf 14967038111)) (node (lf 3260681) (lf 675621311724306452) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3293515) (lf 882795691616272420) (lf 1204363)) (node (lf 127005338443943) (lf 1135007171320184886) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377182341) (lf 123156980039726) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365787996326) (lf 107760394485828) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 7379454313395251101828) (lf 3539327) (lf 135247849783352) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 7084360458003596869660) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097415308) (lf 123158187999296) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114718383) (lf 1108015261108060268) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 783720904101576748) (lf 1153056760375722092) (lf 1204243)) (node (lf 134702322573461) (lf 7379562407478526738462) (lf 134702322573461) (lf 134702322573461)) (node (lf 778333) (lf 1130537656016338952) (lf 778333) (lf 778333)) (node (lf 2072701) (lf 738667310071709708) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 17046683715) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 9298113868637915480104) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 137998776336406) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 1098959680723943444) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 140748494864420) (lf 9463472261)) (node (lf 2751782921) (lf 13691387980) (lf 2751782921) (lf 2751782921)) (node (lf 48933703852103) (lf 7527172400960118521908) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960523) (lf 10402594886) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887797121270128132100) (lf 109960827043907) (lf 1071964470836330564) (lf 9887797121270128132100)) (node (lf 7449468943) (lf 9298023790048298139676) (lf 7449468943) (lf 7449468943)) (node (lf 14295916691) (lf 116561923440716) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 738665111048454152) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981059645083369476) (lf 1135006073083625524) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 65424767508503) (lf 9298122870339612098590) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956932425629850) (lf 85221546967052) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358953183) (lf 1062926485121712140) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12819095695) (lf 810734804009386014) (lf 12819095695) (lf 12819095695)) (node (lf 4362592311) (lf 7379508371979579588652) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 90168208588836) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 738672807629848598) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3260777) (lf 91264834388006) (lf 1543626759)) (node (lf 128104447402149) (lf 6715326497336932417564) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 7527136373262611120182) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639757) (lf 16845045840) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7527046280383705464964) (lf 13087506460) (lf 130849266335814) (lf 7527046280383705464964)) (node (lf 4362444841) (lf 139648446742556) (lf 4362444841) (lf 4362444841)) (node (lf 134704470204565) (lf 138553498501216) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980596) (lf 882780299661443080) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7822230220957683957892) (lf 12886237248) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772813353) (lf 9371720700947792756776) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832803997) (lf 85221681070094) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 7231862345302922264590) (lf 3187075) (lf 3187075))) (node (node (lf 352291) (lf 11275468840) (lf 352291) (lf 352291)) (node (lf 17114325175) (lf 7822338316140471222316) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 137999849930790) (lf 7315693605) (lf 7315693605)) (node (lf 3195187) (lf 882787995034877974) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 747687703466000420) (lf 286739)) (node (lf 6641602578041397330052) (lf 819754097892048948) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412128261) (lf 9298023799943902789678) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986864231) (lf 16845045816) (lf 7986864231) (lf 7986864231))) (node (node (lf 92918464454791) (lf 3219847) (lf 127550328717368) (lf 92918464454791)) (node (lf 15771984011) (lf 9371702679952213475356) (lf 15771984011) (lf 15771984011)) (node (lf 44535388872717) (lf 7822338327135587500096) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958123) (lf 1130533264412213352) (lf 1958123) (lf 1958123))) (node (node (lf 10671480971) (lf 900812295390167080) (lf 140753863868496) (lf 10671480971)) (node (lf 64325255864371) (lf 7527055295275178770462) (lf 64325255864371) (lf 64325255864371)) (node (lf 122060220809366) (lf 137997836664840) (lf 122060220809366) (lf 122060220809366)) (node (lf 1144050111280365782) (lf 9076861008551869251592) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 7896026205551422750854) (lf 963886879429279828) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466523) (lf 7527172394363048755240) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 1130533258775068692) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 738671707447132180) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 90165859631140) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 954868683783176256) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 139649654702126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282128667113555558440) (lf 107762542116932) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885804043) (lf 92369916657704) (lf 140753863868472) (lf 2885804043)) (node (lf 846771849111306380) (lf 7084369465202851627036) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14899822734) (lf 139650862661696) (lf 14899822734) (lf 14899822734)) (node (lf 17248919785) (lf 140754334613612) (lf 17248919785) (lf 17248919785))) (node (node (lf 10134659219) (lf 918841537910636588) (lf 10134659219) (lf 10134659219)) (node (lf 846776247694688404) (lf 8265006123018195828766) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810635) (lf 140754333794312) (lf 1810635) (lf 1810635)) (node (lf 141304224719085) (lf 1153011673955860492) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164998020038606860) (lf 774704907478728732) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107741) (lf 123156577386536) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 1130534358420930582) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 81369766608916) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 9003056033251550101540) (lf 10000375941)) (node (lf 57727112241161) (lf 14228258900) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 9371846808334429126708) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 129752774836294) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093899) (lf 1179715) (lf 1044942872669519940) (lf 112710479093899)) (node (lf 131403384971431) (lf 7822338307344378200092) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 9298167931624653324364) (lf 1744981) (lf 1744981)) (node (lf 68727329415253) (lf 7231871349203642138632) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 99516339626131) (lf 864791188308672547) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 9371954882630858309662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321693) (lf 137998105247756) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099733975230) (lf 1062926485121794060) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1581215) (lf 954849992085504030) (lf 1581215) (lf 1581215)) (node (lf 4228309039) (lf 9297969755648862617644) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 1062939682415673380) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 9076536757075279380502) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764917767) (lf 3244397) (lf 91265371340838) (lf 4764917767)) (node (lf 127554691580068) (lf 7822131141761518780444) (lf 127554691580068) (lf 127554691580068)) (node (lf 127556839309448) (lf 9298023804341949300790) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906676909) (lf 138004547862608) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 819744752982736926) (lf 127550328864838) (lf 1171471)) (node (lf 167130062766120) (lf 6715371534432717832222) (lf 167130062766120) (lf 167130062766120)) (node (lf 1098995421161226388) (lf 698134917183275016) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1135041811574325428) (lf 74772159971336) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47830836371463) (lf 1144019869408149568) (lf 47830836371463) (lf 47830836371463)) (node (lf 1405158271937314856) (lf 95668786282536) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 9298167940976408625308) (lf 1044920335231418382) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3260675) (lf 8560027918612425900046) (lf 3260675) (lf 3260675))) (node (node (lf 1400995) (lf 819749699845537836) (lf 1400995) (lf 1400995)) (node (lf 9371810785588483047582) (lf 117659287601196) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906709733) (lf 137999850078246) (lf 15906709733) (lf 15906709733)) (node (lf 3359031) (lf 1044917583901933590) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 9002758795676143108132) (lf 1138821)) (node (lf 8412526040113556504708) (lf 1135006071808557108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 9298059828740921819182) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798631) (lf 138004547862584) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731907717) (lf 3441021) (lf 5906235448) (lf 9731907717)) (node (lf 7315234859) (lf 7527046286976412385308) (lf 7315234859) (lf 7315234859)) (node (lf 112713566560397) (lf 8265096213702441074752) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 1108013062084804712) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 963877533915988008) (lf 1108015258624950360) (lf 11745222791)) (node (lf 64325255864357) (lf 7084360459103108497438) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951382) (lf 137997836812296) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1144050110474928310) (lf 6051198665889813790732) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1220745) (lf 1144030862041055299) (lf 1220745) (lf 1220745)) (node (lf 2056347) (lf 9298059825442386935848) (lf 2056347) (lf 2056347)) (node (lf 12986944728738600517712) (lf 1130493676490096662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326223) (lf 1153011674492731412) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3178841) (lf 1107975676206039076) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 954873081829687368) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736542807803314182) (lf 100067638165556) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257865) (lf 1062957274601717828) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624254603) (lf 94568939913260) (lf 1044942872669372484) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 100066027552796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130856783528078) (lf 112163608428616) (lf 130856783528078) (lf 130856783528078)) (node (lf 17181819116) (lf 140754334679156) (lf 17181819116) (lf 17181819116))) (node (node (lf 14161436819) (lf 1144008874291871788) (lf 14161436819) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 109961766567966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 738675560435449868) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345000124) (lf 140746884055052) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414155484147122316) (lf 864776900026302492) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 139649252048936) (lf 12685058221) (lf 12685058221)) (node (lf 942147) (lf 140754333909014) (lf 942147) (lf 942147)) (node (lf 3440927) (lf 1098959680724205588) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 91264163184678) (lf 13221666949)) (node (lf 31338833158153) (lf 15033565280) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 9298113875234985246772) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478797) (lf 138005084799046) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95118293082253) (lf 139648916652158) (lf 140750642413636) (lf 95118293082253)) (node (lf 855780147877691534) (lf 116558702215196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610133) (lf 123159530176596) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664576213) (lf 882780298319167496) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295474325) (lf 12214362166) (lf 14295474325) (lf 14295474325)) (node (lf 135801968320663) (lf 6420241649148895789096) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369933) (lf 1130533258238197772) (lf 8389369933) (lf 8389369933)) (node (lf 141304359002305) (lf 9076861010750892507148) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1843357) (lf 774711504548495400) (lf 1843357) (lf 1843357)) (node (lf 8523341871) (lf 7822284272944942678060) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 1130538757407031332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195179) (lf 8560036930209727168534) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208302727) (lf 3309935) (lf 1107976775717814310) (lf 11208302727)) (node (lf 127554691563656) (lf 9297870667660967264284) (lf 127554691563656) (lf 127554691563656)) (node (lf 5167996939) (lf 112162400469046) (lf 5167996939) (lf 5167996939)) (node (lf 139104127590605) (lf 17181925456) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1215988393071165446) (lf 1008895937332641822) (lf 17180590150) (lf 1215988393071165446)) (node (lf 7717953587) (lf 8264898036627138740254) (lf 7717953587) (lf 7717953587)) (node (lf 48934106587159) (lf 698140414741495816) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826975162455) (lf 140746615734280) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10256777044238822162438) (lf 954873085252239432) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1007679) (lf 7379508369780556333096) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 1130485979774369812) (lf 6510338079) (lf 6510338079)) (node (lf 3350935) (lf 882783597659455502) (lf 3350935) (lf 3350935))) (node (node (lf 88253503491431971867082756) (lf 954857688666898476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17248559295) (lf 9371954890327439704108) (lf 17248559295) (lf 17248559295)) (node (lf 16443613413) (lf 1130533259983028262) (lf 16443613413) (lf 16443613413)) (node (lf 3277113) (lf 1107967979624726550) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 9076843001849941131286) (lf 548869)) (node (lf 95119098552453) (lf 864786795630952494) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 7379517380278345973806) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 107762541953080) (lf 15369543845) (lf 15369543845))) (node (node (lf 1188972292462395396) (lf 3228021) (lf 1153052357631524902) (lf 1188972292462395396)) (node (lf 7181033515) (lf 6715371533333206204444) (lf 7181033515) (lf 7181033515)) (node (lf 1925323) (lf 9371954895824997842998) (lf 1925323) (lf 1925323)) (node (lf 1957999) (lf 130852286480472) (lf 1957999) (lf 1957999))) (node (node (lf 9731956875) (lf 1144003926154002462) (lf 127550328864848) (lf 9731956875)) (node (lf 12282388627) (lf 7084324430306089467934) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 85221278416904) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 140746615816200) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12282224791) (lf 1144024264971190339) (lf 12282224791) (lf 12282224791)) (node (lf 1548443) (lf 7896026211044618059816) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 137998641856532) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 1153052356020912142) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3342663) (lf 90165859516452) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 954863186225037366) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907571875973) (lf 116559910174766) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577847527) (lf 138005219033144) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490069641) (lf 3408255) (lf 127550328864824) (lf 13490069641)) (node (lf 59926403915789) (lf 7084333436405832597532) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 117660629778496) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718439) (lf 1099008061853302892) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956873) (lf 1144006675268616232) (lf 1153055660595642472) (lf 9731956873)) (node (lf 93091568025198314593337364) (lf 100066161770526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549287205854937160) (lf 1071941932593037320) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2089211) (lf 6125057699778824273932) (lf 2089211) (lf 2089211))) (node (node (lf 1302683) (lf 16912769148) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 9371864816135868874792) (lf 4362575901) (lf 4362575901)) (node (lf 17248821471) (lf 882787998591647766) (lf 17248821471) (lf 17248821471)) (node (lf 3211543) (lf 81368558534676) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 1071946878650286116) (lf 2483200005)) (node (lf 22542605918217) (lf 1144024266179592264) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 105565196386356) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638012073) (lf 140754334285892) (lf 15638012073) (lf 15638012073))) (node (node (lf 24740957888523) (lf 100065222352950) (lf 107758045757508) (lf 24740957888523)) (node (lf 7449468971) (lf 7896071240443822080028) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 138551887888456) (lf 5839167571) (lf 5839167571)) (node (lf 16443662547) (lf 8707493781512778776584) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465157) (lf 954862082686615587) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638441930775) (lf 116558836432926) (lf 34638441930775) (lf 34638441930775)) (node (lf 1728667) (lf 137998104985612) (lf 1728667) (lf 1728667)) (node (lf 14093884496544365527102) (lf 76971183226892) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777399822) (lf 1144000076923781148) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091037) (lf 8264925065921484406828) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 1130511269615927332) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 738672806019235862) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3178857) (lf 882796791127900198) (lf 1543577607)) (node (lf 7046766601) (lf 6198817663272125448220) (lf 7046766601) (lf 7046766601)) (node (lf 48933703852041) (lf 139650057355316) (lf 48933703852041) (lf 48933703852041)) (node (lf 16980484331) (lf 17180876870) (lf 16980484331) (lf 16980484331))) (node (node (lf 112711552966797) (lf 864780749122306076) (lf 5906235462) (lf 112711552966797)) (node (lf 3154485289) (lf 9371909845535072895004) (lf 3154485289) (lf 3154485289)) (node (lf 117112149942421) (lf 123159664394326) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664330421) (lf 140746615619592) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108525670533) (lf 963875879145439267) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220062870) (lf 8264916056523206393896) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980386013) (lf 738668406630473742) (lf 16980386013) (lf 16980386013)) (node (lf 17248821441) (lf 9076473702282449567758) (lf 17248821441) (lf 17248821441))) (node (node (lf 1335331) (lf 918826692624613416) (lf 1335331) (lf 1335331)) (node (lf 17114341567) (lf 7527172396562072010796) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 882796796832153638) (lf 7047258149) (lf 7047258149)) (node (lf 3211569) (lf 1044917583901818902) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 747687701855387684) (lf 155659)) (node (lf 125905424130181) (lf 11678122030) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613893) (lf 7896071250339426730030) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 10402529336) (lf 7986815079) (lf 7986815079))) (node (node (lf 1188989886728839174) (lf 3342711) (lf 1044942872669356088) (lf 1188989886728839174)) (node (lf 15772000427) (lf 8264898035527627112476) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162635) (lf 7896107289032050409536) (lf 59928820162635) (lf 59928820162635)) (node (lf 1648386740300103726) (lf 17180876888) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 10671497359) (lf 810740302842593320) (lf 135247849783376) (lf 10671497359)) (node (lf 1482805) (lf 94568603549726) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 1130511267736879112) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310323383) (lf 140746615881736) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14429905047) (lf 13691543628) (lf 14429905047) (lf 14429905047)) (node (lf 1564827) (lf 7822284270745919422504) (lf 1564827) (lf 1564827)) (node (lf 2089183) (lf 1044920335634071572) (lf 2089183) (lf 2089183)) (node (lf 3293449) (lf 9002686729286012026900) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3178833) (lf 882795692287361060) (lf 1335435)) (node (lf 100616656707719) (lf 1144014370574942262) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172896167502018) (lf 9298167915131978907694) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 138001863196740) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 1335363) (lf 140753058463800) (lf 1138699)) (node (lf 130304812884133) (lf 7822230220953321111580) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040681615) (lf 9298167925027583557696) (lf 16040681615) (lf 16040681615)) (node (lf 16040960233) (lf 1108015258960576620) (lf 16040960233) (lf 16040960233))) (node (node (lf 1543675923) (lf 819749701120606252) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 7527136360068471586846) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608356753915930) (lf 1107970729612066824) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675216444) (lf 738667310608580620) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10478020865789331144716) (lf 1144052854756982908) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107765) (lf 9371900844932887904296) (lf 8389107765) (lf 8389107765)) (node (lf 942181) (lf 1130531059885998102) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 882786895523250196) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 1044925280483475492) (lf 10000343173)) (node (lf 7046766631) (lf 1135019265948090444) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874311) (lf 7896107282434980642868) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 16845045830) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743115) (lf 117660831580246) (lf 1098986069003206724) (lf 95117487743115)) (node (lf 61026049810447) (lf 9371810766343270563868) (lf 61026049810447) (lf 61026049810447)) (node (lf 16309215443) (lf 9298113888429124780108) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 9002749773083725561864) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312403) (lf 1135006070465912884) (lf 10537312403) (lf 10537312403)) (node (lf 65424633258007) (lf 9371909846634584522782) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321749) (lf 137998105100300) (lf 6510321749) (lf 6510321749)) (node (lf 141304358953151) (lf 1107962482066505740) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8191210140077751713934) (lf 864777999537930270) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 7527082324569524437036) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 137999715860516) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 738672808166719510) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3309929) (lf 91265371258918) (lf 2617368583)) (node (lf 128104447402121) (lf 7084261378811794538524) (lf 128104447402121) (lf 128104447402121)) (node (lf 15570903236) (lf 7822284278442500816950) (lf 15570903236) (lf 15570903236)) (node (lf 139104127639725) (lf 127553751547984) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7527046286980976582794) (lf 1144003926019784732) (lf 134148203872326) (lf 7527046286980976582794)) (node (lf 1369129474180087848) (lf 9372080982320913285148) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1098999269653364932) (lf 139653010145376) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135041812513849524) (lf 8560172030501967134728) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 6715398561528040243240) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353229) (lf 1130511268139532302) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 738668408912248846) (lf 3195139) (lf 3195139))) (node (node (lf 417827) (lf 1144006673993547816) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 7896125292435443646508) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 91269867634726) (lf 7852564549) (lf 7852564549)) (node (lf 3277107) (lf 882787995705966614) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 548883) (lf 3227973) (lf 747687704002871332) (lf 548883)) (node (lf 8412526040113757855906) (lf 864790094165835828) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926090784102505085681668) (lf 9371810776238875213870) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927751) (lf 127553751547960) (lf 7449927751) (lf 7449927751))) (node (node (lf 110510650499207) (lf 3375485) (lf 129749620408376) (lf 110510650499207)) (node (lf 8633859947400709554314) (lf 6715389547731715719196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 112163071557696) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943791) (lf 1071984265065775208) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 900827139132686376) (lf 140753998102608) (lf 11745222795)) (node (lf 64324987412517) (lf 8264925058224903012382) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951382) (lf 85221278613512) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1144050111280365750) (lf 1153055654153191432) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1237141) (lf 963886881576763476) (lf 1237141) (lf 1237141)) (node (lf 2056371) (lf 7822320299542938452008) (lf 2056371) (lf 2056371)) (node (lf 53332690018385) (lf 1130537656821645332) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162383) (lf 738671708118220820) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3424597) (lf 1044925280483328036) (lf 1089541)) (node (lf 6715398561535624495238) (lf 12886081600) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670172895966150788) (lf 7379517383576880857140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282128667113555558440) (lf 138001863344196) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5033287691) (lf 92368640958504) (lf 140753998102584) (lf 5033287691)) (node (lf 1062952877763674276) (lf 7527091322972686172188) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15973564558) (lf 9372081002112122585152) (lf 15973564558) (lf 15973564558)) (node (lf 140753462198504) (lf 1099009161364930670) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 12013707411) (lf 11543085091) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675319574692) (lf 105563719991326) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056413) (lf 1130481581190922252) (lf 2056413) (lf 2056413)) (node (lf 141304224719069) (lf 76971719983116) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663780156267462668) (lf 783712106733486108) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 9298167911833444024360) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 1130537656955863062) (lf 843843) (lf 843843)) (node (lf 3522845) (lf 1044916484390305812) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 1153049058962374692) (lf 11074117765)) (node (lf 3825541157) (lf 1135023663994601556) (lf 3825541157) (lf 3825541157)) (node (lf 57729259986953) (lf 7822338320538517733428) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 138004547862598) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835723) (lf 1597584) (lf 1062957271447437380) (lf 112711552835723)) (node (lf 131403384971407) (lf 8265060165114212745244) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972369429) (lf 138552156323916) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727329169461) (lf 8560036922513145774088) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136283283) (lf 900819991971561526) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730988573316399126) (lf 138549069316126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241820749) (lf 1044920335097200652) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099197104318) (lf 1044912086343942156) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1843359) (lf 10604380190) (lf 1843359) (lf 1843359)) (node (lf 4228309023) (lf 7084369473998944649260) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 1062939680268189732) (lf 1925283) (lf 1925283)) (node (lf 3260711) (lf 1153011674626949142) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 1044926379995037734) (lf 4765048839)) (node (lf 1044928033423917192) (lf 7895918118056491204636) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15570903176) (lf 9371810780636921724982) (lf 15570903176) (lf 15570903176)) (node (lf 16980484301) (lf 138004682096720) (lf 16980484301) (lf 16980484301))) (node (node (lf 25840603750411) (lf 864780749256523806) (lf 129749620555846) (lf 25840603750411)) (node (lf 1466419) (lf 7084306415907579953182) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1130480481410842632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 74772696842248) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 1144019866924638272) (lf 47832447049751) (lf 47832447049751)) (node (lf 499739) (lf 9297942731852075089960) (lf 499739) (lf 499739)) (node (lf 1826911) (lf 1130531059349127182) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 8781388847497343172622) (lf 3285391) (lf 3285391))) (node (node (lf 1466531) (lf 864785696119324716) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 9298122878036193493036) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1044926383417786406) (lf 16443580645) (lf 16443580645)) (node (lf 3424567) (lf 1062931982679851030) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1153012775078117412) (lf 1204357)) (node (lf 1368103) (lf 1144013271063314484) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 8265060175009817395246) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 130852286480440) (lf 6912794663) (lf 6912794663))) (node (node (lf 92918464454789) (lf 3506557) (lf 127550328799288) (lf 92918464454789)) (node (lf 59926403964941) (lf 7822194192156302082076) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793800333) (lf 116561118134336) (lf 121509793800333) (lf 121509793800333)) (node (lf 2089199) (lf 1130538761970434152) (lf 2089199) (lf 2089199))) (node (node (lf 11745353871) (lf 11275624488) (lf 1108019656671527000) (lf 11745353871)) (node (lf 64325255864341) (lf 8264952079822667284510) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348821) (lf 1044920334828765192) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372058511608756486326) (lf 6051207673089068548108) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10067542152) (lf 14362632278) (lf 10067542152) (lf 10067542152)) (node (lf 9224227824150015983770) (lf 9371846801737359360040) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348696) (lf 747682760361295894) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178773) (lf 747678906701889556) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3211609) (lf 140748494782500) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 963880281084444744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 7527136372163099492404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257833) (lf 1130533261996294212) (lf 15638257833) (lf 15638257833))) (node (node (lf 11476787339) (lf 94567664214060) (lf 1062957271447289924) (lf 11476787339)) (node (lf 1062952877763625100) (lf 9297978754052024352796) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395977) (lf 7896161336625625464904) (lf 53331750395977) (lf 53331750395977)) (node (lf 17181819112) (lf 140754334695542) (lf 17181819112) (lf 17181819112))) (node (node (lf 7748434236364146507923) (lf 11677319203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675319459988) (lf 8265060166213724373022) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056415) (lf 1130493675819008012) (lf 2056415) (lf 2056415)) (node (lf 9445872513899808129212) (lf 882782497476739084) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302559) (lf 954848892573876252) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 9372080988917983051816) (lf 12685058205) (lf 12685058205)) (node (lf 548899) (lf 747687708499165220) (lf 548899) (lf 548899)) (node (lf 3473695) (lf 9003056024455457079316) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221798021) (lf 3228003) (lf 91265371144230) (lf 13221798021)) (node (lf 57728185999397) (lf 1135030261064368224) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 9371900851529957670964) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792429645) (lf 135250333057094) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 112711552868493) (lf 139647641436227) (lf 8707908145663846449220) (lf 112711552868493)) (node (lf 1071961176664260774) (lf 9298113862040845713436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 9371954912317672259668) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 74772159856648) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147925125) (lf 13087719478) (lf 12147925125) (lf 12147925125)) (node (lf 855784546461073558) (lf 6641602578033813061672) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6241755165) (lf 1130534357749841932) (lf 6241755165) (lf 6241755165)) (node (lf 17249067233) (lf 6051198666989325418510) (lf 17249067233) (lf 17249067233))) (node (node (lf 1581201) (lf 783718703803252776) (lf 1581201) (lf 1581201)) (node (lf 8523341855) (lf 8265006130714777223212) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 140748495478820) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 8707610882799672016918) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134610055) (lf 3342703) (lf 8781695105466144456742) (lf 10134610055)) (node (lf 1400875) (lf 9371657643955939688476) (lf 1400875) (lf 1400875)) (node (lf 12175328511995280900106) (lf 116560447045686) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104127590573) (lf 127553751547992) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1215997189164187654) (lf 10940039198) (lf 1099005860212703302) (lf 1215997189164187654)) (node (lf 92487031301390908245950482) (lf 92369580261406) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426915254343) (lf 738675560167014408) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975031351) (lf 74772696924168) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10671546515) (lf 963880277192015907) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558540946620442) (lf 98967321215016) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 1130493676355878932) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 78071231725582) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414894044227608610) (lf 11543904300) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441922748) (lf 138550008840236) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676933) (lf 1071947981182058534) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 1044917583902081046) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 9076861016248450646038) (lf 90119)) (node (lf 125905692598437) (lf 900815592649981998) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 8264961095818015064110) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 138001863180344) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1188989884648439812) (lf 3162487) (lf 107756837699640) (lf 1188989884648439812)) (node (lf 90068884478223274941366282) (lf 7527028272577902870556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663115) (lf 138550679928886) (lf 1663115) (lf 1663115)) (node (lf 69826438324271) (lf 138004682096728) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 96216999387271) (lf 774711505823563816) (lf 129749620555856) (lf 96216999387271)) (node (lf 16308953267) (lf 7527046288075924013086) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151174) (lf 137997836550152) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421687) (lf 1044909887320686600) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14429708439) (lf 1008918477656555596) (lf 14429708439) (lf 14429708439)) (node (lf 2056381) (lf 8264961092519480180776) (lf 2056381) (lf 2056381)) (node (lf 1827031) (lf 1130511268542185492) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 6051207677487115059220) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3162443) (lf 1044925280483213348) (lf 1335431)) (node (lf 100617059377319) (lf 963870385479794742) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377247941) (lf 8265105211006091182126) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 17181925432) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261177481) (lf 3441023) (lf 129749620555832) (lf 110512261177481)) (node (lf 90673421238057828838834188) (lf 95667980976156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062970472097464460) (lf 9298122889031309770816) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203773452463) (lf 1130537662727225452) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731940489) (lf 1144006672785104936) (lf 9076870070726705397868) (lf 9731940489)) (node (lf 99517816152213) (lf 9297978755151535980574) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549291054346977352) (lf 1130534357481406472) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2056435) (lf 738667308461096972) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 16912449603) (lf 1269907) (lf 1269907)) (node (lf 8389140541) (lf 7896161319033439420456) (lf 8389140541) (lf 8389140541)) (node (lf 17248821469) (lf 1130511268676403222) (lf 17248821469) (lf 17248821469)) (node (lf 3277079) (lf 81369766494228) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 1098968476817162276) (lf 4630683653)) (node (lf 57727112241189) (lf 954875280852942924) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 9298023803242437673012) (lf 57729259987013) (lf 57729259987013)) (node (lf 1049465172316979368) (lf 10402529350) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 24740957888517) (lf 105564056191040) (lf 1044942872669454404) (lf 24740957888517)) (node (lf 3154436111) (lf 8265006121918684200988) (lf 3154436111) (lf 3154436111)) (node (lf 14430150867) (lf 139651399532616) (lf 14430150867) (lf 14430150867)) (node (lf 16443662515) (lf 6125057697579801018376) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190509573) (lf 12080930868) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772698647) (lf 9298113863140357341214) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056395) (lf 882790748511567884) (lf 2056395) (lf 2056395)) (node (lf 115457101795695841518534718) (lf 76971720097804) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572064459407374) (lf 774706006990356510) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9298023808193998979228) (lf 95669054717996) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876163) (lf 90170355925028) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 7231862349700968775702) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 882796791798988838) (lf 2617319431)) (node (lf 57728185999369) (lf 6346391615862070296604) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 9372080995515052818484) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726093) (lf 17181925446) (lf 15906726093) (lf 15906726093))) (node (node (lf 6346382602072256233604) (lf 10940022812) (lf 127550328799302) (lf 6346382602072256233604)) (node (lf 4362461229) (lf 123155772080156) (lf 4362461229) (lf 4362461229)) (node (lf 134705007206597) (lf 138552827412566) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 882780298453483528) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136348821) (lf 963875879145463872) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 94569274638376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 738668412469018638) (lf 14832804045) (lf 14832804045)) (node (lf 1157564759124213952) (lf 6125057700878335901710) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 303139) (lf 954855489643642920) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 109962706092076) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 1130511269750145062) (lf 7852630117) (lf 7852630117)) (node (lf 3244337) (lf 1098960780235571222) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 7231871364596804927524) (lf 286731)) (node (lf 99517413499013) (lf 1135002773273673774) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 8265006131814288850990) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 16844980280) (lf 7047274567) (lf 7047274567))) (node (node (lf 1188989886728839172) (lf 3449251) (lf 5369282616) (lf 1188989886728839172)) (node (lf 11745452171) (lf 92369446043676) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921869) (lf 109964048269376) (lf 44535388921869) (lf 44535388921869)) (node (lf 1648386740300070958) (lf 17181925464) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 11745239183) (lf 864783498371137576) (lf 17180590160) (lf 11745239183)) (node (lf 31339638579237) (lf 7084333437505344225310) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653068439) (lf 85221278531592) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310192311) (lf 9003056017858387312648) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782145171) (lf 1144026466477916236) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056383) (lf 8265006128515753967656) (lf 2056383) (lf 2056383)) (node (lf 1826975) (lf 1130531059751780372) (lf 1826975) (lf 1826975)) (node (lf 3326217) (lf 6125057704176870785044) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3211601) (lf 882795692824231972) (lf 1597579)) (node (lf 127005875314855) (lf 900825488254632000) (lf 127005875314855) (lf 127005875314855)) (node (lf 7822338331541218279556) (lf 9371954891426951331886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621353597059760200) (lf 107762542051396) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1006739467) (lf 89620802043934) (lf 1108015258624950328) (lf 1006739467)) (node (lf 130303739076749) (lf 98966515908636) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845455) (lf 9371954901322555981888) (lf 16040845455) (lf 16040845455)) (node (lf 17248936173) (lf 1130538762238869612) (lf 17248936173) (lf 17248936173))) (node (node (lf 3422724115) (lf 864785697394393132) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460773) (lf 7822284265248361283614) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827037) (lf 1130538755527983112) (lf 1827037) (lf 1827037)) (node (lf 14020088513050138345532) (lf 8560027917512914272268) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10478164980977407000588) (lf 1144052852273938499) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 117659019165736) (lf 4094009373) (lf 4094009373)) (node (lf 827459) (lf 1062934734277804054) (lf 827459) (lf 827459)) (node (lf 3440925) (lf 882786896194338836) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 1062939679261392932) (lf 11074084997)) (node (lf 31338833174537) (lf 1144026465202847820) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453641) (lf 109963242962996) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 127553751547974) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787531) (lf 1179683) (lf 1107993268392165444) (lf 112709673787531)) (node (lf 91277957943849737030778894) (lf 7527172387765978988572) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 117661435084876) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 1153011673687425032) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147925139) (lf 1144013272338382900) (lf 12147925139) (lf 12147925139)) (node (lf 65424633159703) (lf 123155906297886) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321741) (lf 85221547048972) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106334) (lf 76971720179724) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1302685) (lf 900806796556959774) (lf 1302685) (lf 1302685)) (node (lf 4362592287) (lf 7822230229749414133804) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 1044925283906158628) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 8560027923010472411158) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3342697) (lf 1044926379994955814) (lf 4764852231)) (node (lf 128104447385737) (lf 7379409283991684235292) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490487432) (lf 8265006136212335362102) (lf 13490487432) (lf 13490487432)) (node (lf 16980484325) (lf 138004279394384) (lf 16980484325) (lf 16980484325))) (node (node (lf 7527046286980775231620) (lf 756694358199435294) (lf 135247849717830) (lf 7527046286980775231620)) (node (lf 1369129474180087848) (lf 6346436652957855711262) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 990909030104334484) (lf 9372081019704308629600) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1103514964915290292) (lf 9002893888271801679880) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30238650327059) (lf 1135012667535654947) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542185) (lf 7379481348182792060968) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832738461) (lf 137998239318030) (lf 14832738461) (lf 14832738461)) (node (lf 3219847) (lf 738668409583337486) (lf 3219847) (lf 3219847))) (node (node (lf 1351843) (lf 783720902826508332) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 112161729380396) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 137999850012710) (lf 7852564517) (lf 7852564517)) (node (lf 3391797) (lf 82468741365782) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 8560036937906308562980) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 954862086713409588) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 7896107279136445759534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 138004279394360) (lf 7449927719) (lf 7449927719))) (node (node (lf 11342520455) (lf 3391869) (lf 134148203790392) (lf 11342520455)) (node (lf 1417261) (lf 7084324429206577840156) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 9371864829330008408128) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718439) (lf 1130534363923857512) (lf 17114718439) (lf 17114718439))) (node (node (lf 96217938911367) (lf 918841537642201128) (lf 1108013059601662040) (lf 96217938911367)) (node (lf 64324987412501) (lf 95668115193886) (lf 64324987412501) (lf 64324987412501)) (node (lf 135254360342678) (lf 137997836746760) (lf 135254360342678) (lf 135254360342678)) (node (lf 1144050111280234678) (lf 1153056753664835592) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10134659209) (lf 14228414548) (lf 10134659209) (lf 10134659209)) (node (lf 1400987) (lf 7896107275837910876200) (lf 1400987) (lf 1400987)) (node (lf 53332555800657) (lf 1130538756333289492) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211535) (lf 738671708655091732) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3359063) (lf 1062939679261245476) (lf 872488965)) (node (lf 8486322024707362447522) (lf 1135012668878323776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736550504451858498) (lf 7822239241346715402292) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1621353597059530792) (lf 1044942876092203076) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 9597722763) (lf 107213659177000) (lf 107757508804676) (lf 9597722763)) (node (lf 1062944631225090188) (lf 7822239228152575868956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783528078) (lf 7822338331533634011208) (lf 130856783528078) (lf 130856783528078)) (node (lf 140753462198504) (lf 1108016360619688046) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 14161191059) (lf 11544059948) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675319574676) (lf 9298023791147809767454) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810587) (lf 698139315498287116) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131228) (lf 1062926485121597452) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537312397) (lf 810733704497758236) (lf 10537312397) (lf 10537312397)) (node (lf 12953559213) (lf 9371954888128416448552) (lf 12953559213) (lf 12953559213)) (node (lf 942187) (lf 1107970730551590934) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 1098959680724058132) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 9076861023945032040484) (lf 13221601413)) (node (lf 2751766537) (lf 1144030863249358932) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852101) (lf 112162266251316) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 130852286480454) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743109) (lf 138548129792035) (lf 1071964470836396100) (lf 95117487743109)) (node (lf 105015105872015) (lf 112160655638556) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327403610181) (lf 139651667968076) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781798452) (lf 9002758780282980319240) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537312389) (lf 963877534855512118) (lf 10537312389) (lf 10537312389)) (node (lf 135801968418983) (lf 139648580960286) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369941) (lf 1130531059214909452) (lf 8389369941) (lf 8389369941)) (node (lf 9408965512754617893054) (lf 1062926485121859596) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1286289) (lf 1134993977180651550) (lf 1286289) (lf 1286289)) (node (lf 8523341879) (lf 8264961094718503436332) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 1130533259848810532) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 747680005273993238) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3162479) (lf 1044926379995103270) (lf 9597689991)) (node (lf 1044928033423917192) (lf 8264852999531353325596) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 127556839309448) (lf 109963377180726) (lf 127556839309448) (lf 127556839309448)) (node (lf 16980484269) (lf 138005084799056) (lf 16980484269) (lf 16980484269))) (node (node (lf 25840603750407) (lf 864777994370547742) (lf 130849266401350) (lf 25840603750407)) (node (lf 3691421747) (lf 7379454321087469649950) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653250196) (lf 698136016694919176) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975260759) (lf 1044909887320539144) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10256632915856606773254) (lf 918844280247222307) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1007677) (lf 9371729708147047514152) (lf 1007677) (lf 1007677)) (node (lf 6510338135) (lf 1062934733740933134) (lf 6510338135) (lf 6510338135)) (node (lf 3293443) (lf 9076536752677232869390) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 900814493138354220) (lf 1351717) (lf 1351717)) (node (lf 4362592313) (lf 123156845821996) (lf 4362592313) (lf 4362592313)) (node (lf 15638241477) (lf 1130531060959739942) (lf 15638241477) (lf 15638241477)) (node (lf 3178809) (lf 1098960780235685910) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 882795691481956388) (lf 1335429)) (node (lf 25841275035655) (lf 864791193677463606) (lf 25841275035655) (lf 25841275035655)) (node (lf 112713432342661) (lf 112161863598126) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 138004682096696) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342520453) (lf 3539325) (lf 129749620490296) (lf 11342520453)) (node (lf 3020201997) (lf 94568469331996) (lf 3020201997) (lf 3020201997)) (node (lf 130305886822541) (lf 9298113881832055013440) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 140754334580840) (lf 17114718383) (lf 17114718383))) (node (node (lf 6420178585566483398790) (lf 11274838056) (lf 140753863868504) (lf 6420178585566483398790)) (node (lf 64324987297813) (lf 98966650126366) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348809) (lf 1130531058946473992) (lf 53332287348809) (lf 53332287348809)) (node (lf 1024123) (lf 675616914617319436) (lf 1024123) (lf 1024123))) (node (node (lf 237595) (lf 14362001475) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 7822338313941447966760) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348688) (lf 1130494776001740822) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195157) (lf 747678907909849108) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 90165859713060) (lf 1409392645)) (node (lf 1384489) (lf 1008916277358231624) (lf 1384489) (lf 1384489)) (node (lf 12027736550504384708614) (lf 7822284277342989189172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241481) (lf 1130537660042870852) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624270987) (lf 95668451541038) (lf 1071964470836248644) (lf 13624270987)) (node (lf 1433647) (lf 9371765730346996776988) (lf 1433647) (lf 1433647)) (node (lf 184723389907016) (lf 116561655005256) (lf 184723389907016) (lf 184723389907016)) (node (lf 17181802728) (lf 630578719320277000) (lf 17181802728) (lf 17181802728))) (node (node (lf 1220629) (lf 11678277678) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 112160789856286) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 747682759690207244) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 882782498147827724) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551816850382935736334) (lf 1008892088102420508) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091061) (lf 7084333445201925619756) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 1130494776941264932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 9076861015148939018260) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7231862348606289805445) (lf 3260771) (lf 1044926379994841126) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 16912613500) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 117659824472116) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792429613) (lf 135248185573446) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 95118293049477) (lf 734173611149213724) (lf 9003074065242245660740) (lf 95118293049477)) (node (lf 1071952929991475342) (lf 9371900838335818137628) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632900) (lf 138552693194836) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706483601589) (lf 74772696727560) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14295408773) (lf 1144014371850010678) (lf 14295408773) (lf 14295408773)) (node (lf 1107989974220161190) (lf 7084324435803647606824) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389369885) (lf 1130537656284774412) (lf 8389369885) (lf 8389369885)) (node (lf 17249067201) (lf 6051207674188580175886) (lf 17249067201) (lf 17249067201))) (node (node (lf 1843345) (lf 819747500822282280) (lf 1843345) (lf 1843345)) (node (lf 12953575607) (lf 105564659515436) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 140754334023716) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 9076545764274534137878) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 9003056034351061729318) (lf 11208351879)) (node (lf 3154485291) (lf 6346436651858344083484) (lf 3154485291) (lf 3154485291)) (node (lf 1679563) (lf 9298113876334496874550) (lf 1679563) (lf 1679563)) (node (lf 130307497500845) (lf 138004279394392) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1215997190170861578) (lf 10603749406) (lf 1108013059601662022) (lf 1215997190170861578)) (node (lf 12282405043) (lf 9297915704756752678942) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 1130493675550572552) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798732086116386390102) (lf 1044909887320621064) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 12282159251) (lf 963880284506996808) (lf 12282159251) (lf 12282159251)) (node (lf 1564861) (lf 9297969753449839362088) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 747682760227078164) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 1107963581578133518) (lf 3514795) (lf 3514795))) (node (node (lf 88255274378863047984037892) (lf 1135001673762045996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 139649520484396) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 1130534359494672422) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 1062931982679998486) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p33787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2343c78805104a4a6c824878d109a1fa431181f1010604e47b792951f960d6c11e82bf2532048c17882a31e5504e68188069207e02343c78805104a4a6c82488430f0e224c409862303e2100404180f3252e3f2c1ad823b047a411494c8129027240b401e841909b24a0a09cc35b0c4607c420385f700ae10cc21884d30ace033c292803309f204cc09c87cd09e14a6e200861909fa10f294cc62303e20d6c11d823d208a290294bd03100d240fc046878f100a209494ac40109fe10e2437c86f0fb1498e1a3831d23b6498a949c78501154a464028824a51f21343eb528d8a761282945c2a510214a269428634a50f483c942d1e910c94a0e0ca8f94a5030b24110527d8ba61ba22f6c3ff0bda135c20c5045844e08fc7658441206249f4822903100d2023430a806924ff1e3c4028825241d49f6765903f00d202343c78805104a146427c84fd20921c5c3a4904a8a33100421c45178a2e14e428c527b898e145293cc6c30c02176a93bc19b1f2949d626c8418a4e749b4937d26f02f521662038858a4e3014c0db922290df20144378630a4df495c410526d8c32141421e526ba48e01a4436808b06cb21343c6436386c60e241b2526980960484919526780d602bc00b51df83ce477a932c6e906061bb2931c1e924bd49860f4834904a2088c8fc86368f33222c3cc525f8c2201c4111525d83d204b41a3822324b705ec92cc7d524af21e43d3433d841205a419cc33d07020ce292ac1a10e4215e41ee8743226e070a929c5870a2149460ad856b09e1493e2c6869d0e9d49369268c4707622f22926c3a707420e8c5e9524b8a6a14bc1f5875290ff07bc02a82128de711fc25946ed8de6171437647df90fe1f7a924c4b9096202fc08f52478c1e18d2922c60504351396272854aa48702dc07352418d861baa91fc6c30c021baa91ec3e706b948ee402886e854b224440d920e83ff079c02082a503fd48e63619228a46f059c19b5235816e047a919c0b701d51c6e39287230ecd1c5e38b85cd0e3548c60f8922f8c5208f2916c3e1230148ae20385610ac610d2401c37d101e200a453c8a70feb223c3fa52298c4a1d2438a5227856a0af414580e8a44b1c54389835b0a25488e05b80e8a44306a40d180e8a43f132436748839126220a90ec1f3051600ca90dd20f243347c4046521780d247d290ac3490445484e01385daa4231874907c4010875483620080750879482e17f839ca41307c431385daa40f088c902c80d0f09480e2c284b2a40302243e2c7c523ff224c3c351fd90d21f9e44587e6a3f708848fcc80d10c947de44887e2a3eb100421d91f3811247c640d88910f0947be233844d1a25388671083191b2920d64478834912f005c3e188910ed11df644b877d10a216728f6c3a507f1105e1ff8416a3d7100421b51e99122206a8f3c349170547960f381fea3c31c9c8f051e387fe178c22c8416a3c31b142a551df863217940228200a3bb178c22e8634a3b70dc43e788910fed476614480bd023d475e372873aa3ab061c2c581cc81e316441f8875481db03b400d80f0a3a7159c20d84a2a3a31c942c4870f0ea5473e37086db0bb547361d886610e5d472e4298855101547260cf859d09b606c239ec56d0e79471e391873b0e7a1b0c2fd85daa38b016c217476f802e1dbc3b651c38b3e1d148e0c8a1109d46fe1f78756a37b17dc21651bb8c1618da8dcc5e503fd46de1f5875089c7138c273854aa36b164c0f151b3817a0b4408f51b1860e0e728d7c567094d46b617f835e907f46743fc47758eea20fc29247578e4a1d5a3fdc8790ff546ae20381ef00ba00ca8d4c329065e0e728d3c5670a9545be8d1863480130024000916e8f3f224c3cf4877912221da8d2c3b503c5468e8ce8866a343181402e8430902f213440b516f829645bc292519f907a467644987c48f9b1b0c38c477b8ef61f32060c1a90181466e2638192a33321ac8cbc879107d465618e8c58a327158c8c8c47f0945461610280328f6f46143db518f8d0a0b823c1c7b70f06213c2cf518d8e4a08f431386290ead462e314823aa31307c411e5187823a0b828c2c8a3109d057e0a8815f0065460e08e918185120b828bfc56709dd45f640a879391161e4a3d0c8790f4121ce4458872a2f71b0c374516fa2de1e7a8bcc7230e7945de4498812906f228c41b51758f5a21423eec8990fb945ae8b58b3903b229f28b5c1d322d545ce40b884d0f9545c61db915aa2df224c41e516d8fe2223c3d7516b839e2b323a8c7250ea145a6409889310cd226e3f8888f1135459e14482dca2cb170438a51638efe22728b0c0c30cb2456a8afc6250e2945760f981f50739456e14482b8a2b3120c2a551578e460f0c340873ea2871c7c8a15155a28a0fe28a9c8090f5b22643d6515184060eec15947ef91321fba8a7c4090816152a285c4c50a15453609f86d109e1452e17f914985120eec1ce5147833e157c0d85145a27a20228a1c55f0e5921663008432901b22443e747818f0220323b5c76b10b216fa3f0c87f0fc145060998032a27f131c278513d9132225a89dc8072273228c3db513791521efe42a87be9143228c450513581860ae2899c3bb05691ece45088a3100d1dfe3bf87b2a26327f40648a4aa25f067c2a983a50361168e0d0857b079e070a2d0c5a30a561682896c4850961) (ReplayFast.packedGroup 6 0x1dc400b47698ed2005a3bbc777002d1de63bc80169edf01bc7b7521980ea486292cc453252949160f79244a43f1c9c90f41ff8bd607fa927c725249d484603a9210a3ab06948ea473d8e461cf28efc25d23bd471620391c4a37b101c8de51b380fe46ca09ec1a702791b3e39386ce852b07cc14a474f8e4a1d3a3a9c7250ea51d563928754847307c411c423783e208da0ddc1a30375086e0f7821a843307bc10c421583de085210bc1ef042d08d60f88234885f101c2174435880e10d232bc7290cad1cee391873a8e731c8c39c47378e461cda185c1f50615084e0f78212839b06940e6473f8e461cfa8a1c3b3228510c62038430885b101c216518b8102462a8fdc58d25ad47461f591d081e31c9407851a1880e46828abc56d22ad46ee03780751ecd40c61c8838b06bd10de3078401251210da7e5c4c70a2110ee0be8032857b117493a41398876066409c42238c2207a497b822282733f2c09c807320610ade15b83830579452e29984b6a0931a8435c417781ea05da823c07103d24aac92c925ea08717f494c503f87ce452a3ecc8050fb140b61318632a047094495a41398876066c09c50138a6214427cac5312085206e24184a68f4f09340f491bb059247ea219c47f094d08ee31292e282733e5409c90310c1e408c81f823b20260944951925c847740c409c9023207e11447ca860f080210ec0f8807b25463f2c09684ff24e610f4824881b104218a4448887910761e9c29292ab09a6136c26c833f208e40b411d8601080e01440548432a547066421d525d9f9613fc92e5275808e47748b49274a4c7094493147038e061ea695187a8a5ef47e431a518b83e20d6c8c55273880249ca97ac76f10394bce2a0851a8edb1db40bd52f18b1e4bbe23f84b0a5db137c4288833913220ca93ac3ff0bc649d2975c4ff172d4a1e200928689d3163c0f144e589d2139220cc3ff08314ba60f48222a56b07a430892b4a5cf0efc1ce52e58c1e49fa971c7490e2548be04081f106b648ba94bc5fb252d4b86307920ea5bf045401952dda4b61e1296dd1bb0f1b21b4426878d01194b560f886a104714a1e27f843ca50307a4940443b887640c2765c60f250d10ee765806902721154307840125aa10ea96cc60d0c6548ee3c7923b0c654b5e35591bea5ab04e422a826525a7206c448878501191f3e3e788910f0a0212968c07124b94b3e2b384f0a59b003407e45b78d1616dc38152bfa4a2078a8e1c5792385004e3098012a4ef19243454871912621c225cc47f0a9512d625a853b0971023e127834923b6023a92dc0fd0f2b22443ca51f7854617a424b92ac8ffb47dc178434f869e141492d9218827340c409c903f20461ff480984531d964afc124861d00ea13fc92e9276a0831a2c3ec880510f9216e05680fc8ffb40fc09c904108a6111476592bb20591e2e45187fd06f9004e324870311122234449880510b61ea42df801302f510e63d388790f1504e621c8138a58f04b426c804702954b162c285a8a5831b0c3894439a06210e403d807900c2404c30e90231f96100496252b18b56483a21ccecb2062018421c808120260654811824f1f2a00e482552738a0a0d2c93944399f96408c03090311d9640fc27f82610802023421c878e94430d1c90c461b80e2186c92e44f781462882279c4f30a6213da933c0752561410e2978510847b01d411e808e8edb1ea440288428273410409c90431d9503e630e807503d2100405782c724ce1de43bb876d100a213444988250fae1e5c21e822502ea03e295ec4070865410e81892c10bba4af4963846b20854b2e07e8799103d4b1e81186470c464b1c80952bda57a4afa960d2c1257d4b262a0853b0a214b1e1248b98a583408c818840100e64b04809861d258b0d1c81f84ff087a208c42687d704924862961c39105b54b0681892bd00e610040f88623257608ec816833f258240fa95ec0732046100411f826d202607a430e8347257a088a960c4ff257249da95fc1991f9547de8fb87cea57b1f644028825087a13fc81f52bb8c4609b4235929ca573011c26c812d083205ec40887a391221e8a95bc34b0e054ad61a38222a56715042885299880e015c94c52b1a5364a3c04752af88fe12da047c1e9011d4ab63248662a55704b40bd526d88020d3c9369219251f4a3c41152a98c32483a94cc49f08614a4624e849b0a9547ce2c3854a847b08f43ec504ba3e648427b7c615241d10e69488438827341047b78138a08740b42f490429edf4a647b75043a096410a953c069241d4a56034929a9edf412c7b7435786ae0d641ce50458b56485a7b7d031208a18847b7504580d2410c2f39047207e02343c78805104a4a6c82486c30b5e16ac3c7878d100a213441287d7087a411427c84ff252a404a09cd29902714a963c792a3900a2232950c1f10475221e4488886a53f1e1c043529d8bee191a94cc26120451f3603487cd010d48560f48067011f186c90a408d811a00040474139a082412c09c52978d861ccc374504b8d66412a94ac71906b63f2a941c7ad0f7147fe148839c902747fc40941398272410290cc1e90c3a088a903c1e9068e481c0465045880207a430e8223087a0cfc27c87189edf40c481f80692092486494d4139a062410c09c90131e5701a404687cd8f1e08f64028825242104e68188069207e)) (q (ReplayFast.packedGroup 6 0x3c9c07d8441014a06640cd902508d6407c1a781771f1e405480784d909fe29420bbc0fb0882066480f834f08023c9c0cd902508d618749088225239a2074410882524ae465c3ec817709fe14941248f90a03f03ec79392b5203d40962ca901f814a27aa112d1c9203d05de03681e90332066c8128fcd1f2e0d1c0968047044a05dc3b74a5194a2223c91284eea05f12448f1452589b21492816c4d9082940ae23f84a0a02f0fac1ce4fd5a32e20827e9c5650e6d3f1e2ef862e9f8b17f421a4f9b80e2408a797c8270f553c9e05480fa9e4b15842774f1da3f249e211dc6c304753c6e4328f19a3d248426b3d17710ce18da6b2c86524e932e635086ba996f010c9304c8da5d24a3c21e47978f2e03f251fc2c70441088e11180fc947b014451dc5f7086125f635084b4869f01bc7e291b91f8503ee1a780fb024e2902465d20f250a18da464c4ff25a12246410925725551f461a39272817702ec074434f8272228c07d804b0272066c44885f7257a0d3c218477184da01ec055461b8c424b021a7c5670272224497d819925f212d491284f125764c0c97f834f08960d147c990110c3640ea1a7cf9720a20d3c819459783e2189c9508033060a04f22cad02d204e093480642238f321dc207dc0fb033204e445182231e323dac7af8f7109263db427f8cb903363d7426c8cbd0ace13de27785410945088e0cd8223027203ec4518199096a223c91284ef232213dc819902f1e5a3f347cb840100de010c0578493025a25dc3e844f78336165403584f709fe32e494c8a3d09fe146441092570336028c0ee8b97191a0db495586b11f3513de8158f2909ee3e4a2cacf1d1f8e3e1c27bc49309b232da111c139033203ec45184f700d6066c25a888f244a13bc1119033205e4134796804324c2183c9454223914613dc11184ff147a028c04881df1196189c96a4223833640ac1118f930136136451d44f79e3a3f3c7e48fc70c1e01bc021928b24c10d1627f8501207505e61a3825109ee2e0a07dc19901f63c6497b805102723dc40bc92fd1ee505e67af8d651ace3db4200807309fe183c4be843d103a208492b91970a4e16542cb819b1eba3da4096803f255605e43b783450a4a02c40e284d50f8214b207dc05125fa01440cd80fb111e48942c286f3086210bc30084f08c73219431bc6390b5618da07dc19b25ee01440cc8139096a088c465807b0c4e4c240378401119228f451f80fb09fe41347968f970c1e02bc096803f25ea483a07dc06f1f9e03ec97048cb83363c6c05788cb01463c947e19017202a403413192ea9e4b01bc908881f0f320b1c07e4f1b9e3a3cbc7928f1b1e4e3cb4128834709fe411a465ca3d147e232c7e184ff2029232e0379211104a1f6407d84ff204a408c82640fb903e1e640378f1d1f9a02bc27e80fb1faa3f4c92a87491489088e0cd8fc9206a3ca48108f9300d602bc92f812d007e088c808807b0c4e232c984c0a325a9232e46488cb0fa31dc441884be844707a41a3902304a2088c3e885af0edd4c1e2758858a60b33040ba8c76a6074bec95a844b0492405297bd2f700a24bf62fb843125fa4af2980c59103994bfe30f86c30e321c4c34883eb10a607d41ae434fa02a04b41a752fd8ace12d423f86ad094d4bee810844b20494be67e6844b1f914bde4488138a5c7120c0604dc99b8e37242a5436787220d9a462c1e9118a4ba43bb87d6a5634ac420b52b5a022092481051d7a3ae4082951d16924e947e68fc9274a533407c2498f26a52b49d42f1804710ce45dc20c5289890e12da93cc06d058e184411052758bc618ca939d21124db4a3c90c526b85320c443ed52618926478a8e6c06f239946368c69210a4bf122c2498495205640dc92ec5fd0861489629c85410965481e1f3835ea3af098c81a51cda4221874163918c91232244819844d2099472603791b9a42218741638249231b20943ec8220a05b098c12490169443189c11c48a3914640cc221902e9147115c225902a911f14bc44748998b0a1bca449c7a1002d2246231844b2069223e29984b29117154c8e448798c524892431c61124c1218622a926a90bf093c903485d8bbe40b23d3c6110f4d023e033808e869f01d41a7485583e24632429c40724f1213603a926c909701d4510484983ce46e2423c71f2399203e39191d68363067c0d841bf834206fa0e2c1a103891cc638f873083fb079c0fe41fb83ce07ea100c1e7040106ce0cf81b2836b067c0da41ad833e06b20d7c19f035d10561ff8414838f06840e341c38342070a0e0c1a1038108960f48224887b100421e422183d208823a3c7210e8d1d0e39087428e5b1c7c396443f880210fa397c71f0e5d1d1639087448f83203c3e047b5901e1ed2400c8551001201642a88528ef320143bc479b900a1e6a3c7c8050f1d1fae42687ea8eef21343bb4841909a2102411c84d10451fc644787f08fff22643ff47db91321f6a413c8a3104d1fce45187f28ee721e43b9447d911611f2418c88b10610bf644982fc850f224c14347ed91221fb23b4c8910ed116fe43185be908b21842df482b90be16fa414c85d0b7d14b6425852c904f21142964801909214b23ffc8470a5911f6414847c8fdb209c23e47eb905611f21bec80106f91f6e3ff837c85fb1fac17e47738fda0bf2143c7db050d005e3b980168ee3) (ReplayFast.packedGroup 6 0x1efc153830f038608041a085ad05f91a3634685b10d1d47ce07c8f13224e0b2c0318f1b006e02bc96e91e381f2021478951cd8bde08028d1c615006e485a81ac161066d40b62408656907f0bfc1b04371907e0dc27bbcf770295408e411920e9ee7185403480371e333c649074f1ba15e03e41308f129e3347c40434b63889a18ca524c791019527de24984a516c527a678c90829213010414f91e4918b011c18c8200917b01c41a392e8916b180c10c48b18092111c10091a3248d225e17f83e706c1206629785148ff30eec8ad47f781ba12923bdc161227d18e60c0813c81f31dec82b80f9223644043fb912308a218e411f82690ff2420a31cd11b22021fdc89184510c7220623fbd10122361fdc22591108fef03e43fb877b20ae09bc2fc8639220203e40938f5b015e40d4893861f0c8d20762fc82169033448c8578263173118e6880863901f2029c04a84410ef6415c0278eaf1d5611b48eb9083215e09243fcd1cd0fef04947c14639888211ac891860f0fee3e0c037920f104621b431c86368fef049407c477b81f204943bd8f728f93131c8f9477b81f2049c7c1806b03ce07dc07c8f5b056e010414f80af03363efc09680a3215e095418c8909112d165e2b38432869f01242f882d1063220643bd820085a3136420c41799e3618ca07cc1992202401c0bc8f8300d603e47ad804b223613fc28b82d1069e420c03d87710156448c11f82690c1e114482b843d0bca1f221a7c06b0c3a1fdc318911085a3401c27f8f8300d611041a791230c1e10f441287d905a2420c1268a3e85a30d3c220900709fe3e0c35c869901520b421a7c441200e13fc7c1806b0a32209425a87d90c3e0d3c841826d05a301ec25a823903360afc2cb417981f23d6c0259007223601dc0bc80ab08820b448418071220213fc30e843d0fef20943ec834f869e42ba168c2d122011f56182836085a301dc0bc8345224e03e47ad804b0156110405b900722363abc755807309fe185421e881d22ee1f54891846b23ae188c8709057047217c4024841705a2122c075922307820ad23eac62d0d7105e605481788f934a149234179a23603e47ad8179215d18c627f844b087905e6025900702f2415c11f87c90ff21fdc3fd919d101a21ac31887d5224609b4841921922011f563ea90568c6301dc19f834721061dc44669123224e179430586308f93415c11f87c9067e22c41a3912304da420a458d057047e01dc31685e504e62334893860b0c62219c8ce87d5a3be40b23e4c371063240b20bcc23f016e01dc134826f215e420c89180710c22408c1a387d5101a495c43291dd21c246ac095817b09fe440207cd007223603e47c188b1117a1f24134826f215e420c1b1912302f2118c88847c9917a08fc0619057056e010414f89f7116a438485780510336415c7df812d063227c40fd83390f9218043d092bd09a6052a45ec077018602ac028804f21c2415c15b829f116a2d8412a90ae916b115c88848b1a202446c80380a909fe145c4f488b10c72448a458c0c308d6438488884a50926292231cc263215d03e6462900703363efc096803f03363efc85780990152028422080af00d63abc75588bd20ae18e489191d7220203e4841463984c622d431c88b10ed118e62208638a3af188c2fc91c9a54208e410c903f042d3dd63028218918b40b401f9007025a02bc035911b215e22f482b804f118a02ac03d9101210609247ba48c5a15e401c11f826904de420c1b19123068e184446248bd807e030c0fb81e704aa0a7c18c82b7117a225e44b81faa377181410b47758eea20828dcc12d015e00fc20092f5103d084e0278212a2fb011c1ff812d11264b1a828c587255d40b60cd8fbe9eef1e843e44f758c3a06640cd90af200e23247df4f738332401a78ec6111e3912ae308825304411296252853309553dc630e8075059246327b6c04720593dae52c8a5b1ed314745294f5f8cf21ae27aed19108fe14bc25848cd85b2216e3139188868b0b645104177a54632da07dc3451eda0d140bb80fb088202a47b8885b1eea18540cc8f5f00e613fc40f882124ae01ec0cd8f5d1ed24aac19f834b254218a47bb485b9ee202a4200807b0882189c950833f033606647ae8f5f00e613fc95592571042207c2d5860f25723dcc2358f6a903f01cc9434799909e16721a2c177068a09b403d862312fa08e22cbc06f0a32233440f92250f32216c2cb504787be0ff281ec59d0ffe214281dc4bf105e20b48bb91e9256140d60378f6f05964b2a1a2d035209a0d1407d806f02ee12d4313807b088202a40cd819925423e647e7833f09fe224428c503581f611b425a834502ee189c03780fb0882183c907881f0f320144203807b0152066c0cc8239057e03f405692250b2d409617f83329f9318a411c49e7836e0ce2434c307243d0d1607d8441027240d48eb863710d220c426080a5207a40cc07d80a9033606644f48fc90a3a12d44479225068a279c11d84f0a03f0a442ed501585c20e441478033027a040629c8541096d03fe080800701fd35968f48d64a01f14fc2a484b289d713ac21a4f9186de2862793c58f0399294632a80b9052914960bf803282ef05dc7b8817703323d7c7b380fb1eda18748dd844109fe10f441287d91ed20d3e124884a844b17a405780430546032c8be841682ef))) (q (q (ReplayFast.packedGroup 6 0x107c23b53518af21c840cf85530ffd4d3e26384eea69b0a3c170534b880e102425053498cde19942ed53478dba1b8c2ed53458b9a1704377534388fe4cfc25053418c7611b299fc6010f124af499ec0e103754cee2a0853b0a294ce60e293378f6e167299ac8a122720f7498881c50d0a03cc25d52f38b0e4bcc25d53338dea05b492a4b398af215ec59c5331844e0b7a997c10909694cb61e2873aa60715c4981532b82b20ce2994c60304354c9e114827085c708b413842df85c60e2c16f4847821e1a8417045998a9e1664423531d8d3e4c72989c70f26254c96627836918ed4c8e0ad84eea64340c416e531f87d61c6298ec3ef0ea908de3148236a637133c09e5319877245e298bc5310a29071e2c083dd0dfa071a98ac07f04694c4e0c68360a6230f742c08744a61f053c0ae8032a61b121c060530b8bfe085a82bc13f20ad071e0ba8747226e071a8c7c0f3231d08562ff8214a6130854983c6030bfe1cfa981c3c522f14bfe2ad884691371b5444d52fd8d42043c25b52fb890e041406052f9846248f297bc7070e1a4bd633986690bb54bae1e88742a5cf0eb436a872ca5bb080c1808332a56b035c95a52d58512043c963c6ab258d4b2e14492c787de0b8295cc20306654ad60668032a563080c13852a385fe0cda94cc53b094d4a4e2fe92bca5171bd40b68362a50b13c493fc541094d229e453874286a708741a9489b875a226c396521b8c0210c28f8c2370d4a12d28edc627046d45ce34f83ef05ba01fc170512991421d12891c4cb0279446e15985ff043144461d9855f0cb21cba880c159066d438610190af0e660ad2857c2030669420e2638512a0af1b4419b500780fe00ca7dfc67722f1166644e88050b313e0e33c80dd05713d6e1ee87431e6f44dc0e24f318186196415c489b91360c9278dc33b1e270e4415a4555900222a218ac6fd0e850a9e18a82a6836b0ea42aa80c9029206d2762c16d1d5f1bd41b049e9844e0b6a3e2c0c90cc23b14798825b1e6d1a3e03384530c3a022c8f8843c89cb17c4484449d8bf2126e02782168373003c18d8370826f1f1404640f98092003c8b985ec801b27a424d8f83001a03e47898eaf1d5612bc2568137006a00ec01e803920ae43847df85f909ca4af209bc137220203e47899111089e127478d8088826f00347c189e9220203e47899111089e12b4257849d09361a3c78d8eaf1d561e1c3c29177233a47a4908920f210616ac0f8807f04d6415c85789090076003c8f282011eb644a414b8319016e3efc029930721c2105c24580ef0372453c2a58137006527a624e849b0d1e3c6c7c180f91e2611044f484072202446c89187870f0a46748f49211241e146484185ab09fe07c403f826b200e415c8578909007608047ad8319016e015c8a08fbea247110478d921aa0971bbc37482ff25cd27a607c8f1321c200f424d868f0c86110424e8f1b1f06003475584af095a44448808089242e1e1c2d5861d22ee467420b84192106122c24984d304d63d6c82b90af016e4794100800f118a0a5c18691291f7e1bbc02991e1037203ba3eed2011211127607c849d1e25126e07c8f130936127603491008937440407c8f1313d200d401e90e100723efc01b8f5b0fba415c3478f83001a03e47578eab04f201fc05b840703de00cc09b815123e6127424d84af0a9527a607c8f1322461154307927f13d1233603f88cc93d33c6c07c808b1e251f7607c8f132246440422a860f00d200ec3ee468f8d1e03e4789904b20ae00ec0068f83068a420c0338f1b252644044f4868f81f21a3c789504b81f23c4c825868f8d1e4402825d10101f23c4c8ed8fbf007200347c183452106019c78d904aa3b700348ed80f91e263e0c1a2908300ce3c6c942813313d21e14945808a991b13e419f8c8c93d300347c1834513d146a600d80bd23520862945c03d006e43847ad80b72355476e7c1807d220203e478991db224611549425287807a2182942c00d1f060d1484190071e361f4485751db801a3e0c1a29083220201f480380191e3617e410c830d215e212c1a391da868b01fc1a251dd8c224772940c78f010d49e601c845f05a1498602a821683f70c640fd4f778c0a3dda92fc26b04314726302805d2391496e02c86030662086291dc057085d486e07c808d1e2547e62f28908a3e7181402e8434a25747d40444f839f0600348f991230d6244aa8f9c0f91e2609948f951f586ca21b431b51f381f23c4c031910108aa183c90d51e38fce0bc2756c60f08aa00ec2f28eaca3af0a541ce46558caa0a528e6c5d30b861bba893c5e50c1645bc4844f7780ba4af2756d23b01113aa67bb82009063122c20b400d801a1ae23eecf1b23e9003607c8f1322020034347c4532235003689391011e3600347b89082801b1a3c87091272202185407c8f13001a3c6c7578eab00fe1f7482b803b242d1f7602e85ac8f13016c983468fa24e440430a80f91e263c6c01e92168b5b09ac8eb430f8c2e4a02179c1b70246490a006cf83001a42ba07fc8310f11003607c8f131e36449c0068003223603fc3c2808d08ca444207fc0f91e260b2c031925a801f0c6c8e6400da24e3ab47548f1b059603e478991f300c6478c3c3878510ee1e243f3879501fe03f4007800d0166467417882f30d1a0e8c1fb85810e86229445487dd0fb6) (ReplayFast.packedGroup 6 0x14fc6e34ddd834e06a420380510065371e35684b6959f1a8416e44158a9214fc25984150352152429f81a5024a047c35084b092f3152429f8125096525de0878128902702243c39177208a105a272c53f071a1acc35687551d6a186c75b4415800e139420a85490a7e1f7635684b0882b15240d381a30a6e06a46aa8d1d1cda393c01b844f080201a46e387dd053e373c0f791ab094611c471b8acf12ee25e4062803300b2363494f91770ede050c20a47dd9aaa34747368e4f1b8e01a422780370a92069c0d1853703521f746e781ef2356128c2388e37159e2f944bc803300b2083c6c68c4b0292021c40984148fbb01a422780370fb9371e034844f006e069c0d484931c6e46ac6e787dd84ae41143ee4dc38b023d6a6c8c18d0339359e3598ddc9a631acc6984d4f8112481418747cf80ce1f3c1874cf984c23852272c4e519f234542318d1899f311a42338e689263118449844e599f213926a5c5d30d05351e0348eac89cb346400381a70352139467c8cf31a1246ac67e8259224e34ee69286af1a6133e61328a9ba3ea02322f6c069087913962f6826509ca359c6a18cb71c1917b668284e58bc6069c0d18263153618d415e886710da45dc8ce8365011a33cc67c804309ca10642f68cfd09a634a402c833102d52a6e30782630c6e21b41b2808d1a1d27de32692088f97083c159420d80d2096c04541ff849e022a0fdc5cb0d05021627e868e806b03cc8074007800e07fc0428d21009e374c1c28397057200d471d8d5903f60834738809f13ed07ee12a8e18810b001c0ff80351c7635643e58dd300b238ec54d81fb01092a6e1308e18810b02143c391771b2238ec74092871ed91f2e12b84e50f960d9404681fb88b639c201ac03500ba014402d820d1ba634846c8825703f6021654d8e8080cb01940424a9b811a119473841fb84ae1e1c8ce81fb1c3121d6220808c800f07fc1c283970572001c54d853700a21524254887500a20a8c9b3904095370e141cb82b903fe0a940038a9b10e92fae05780ca953734641518385072e0ae42a48537094e345424a8d3b1536103469b84769537068c54d83850726370c68481f700b633e42118beb02920ccc5e64d3b97ca112c6874d378d6234c243ac5490a6e33cc028804f009a12a410693671a6e351c29b85451aa213bc26c8bea826f111c9234007800e352c00381ff0f8e04dc2278d4e826f00d403480890f0e45dc8ce88751a7617ac09b4875834e06a48d5805924f11f1e1308d42826f08348f28d3a800f1f1c9b987c70a9214dc253800703fe0e141cb82b91c8e0a8c041887517ca04dc238487588ce393a09bc05d1b8e393c12b813723f11f1e2a48537094e001c151808303fe0e141cb82b90f8e21d4227890988ea2f9243ac0690106069c0d48e6d04ca3ab422a813917ca46ac23847c780d212549b38e6d00ba09947568138800f07fc01a88750bd6095c48487cb06ca4dc412b85eb12121f2c1b287c70f260a8c01a8085000e032c9b9c4951c8d4dc60348084a6df4dbc72384651c954dbe22784531cd121d615282a3070a0e5c15c8549034e14dc0d48875235612a49b38bee90eb1ac46ee4225892e089240bc875102e105a6e1cdc300ba014467e4dc39a12013c6e151e3a3c61f1a93ccd471a6e17a493c8d50a53715ec99c516f80ca4aaa820c09b13f13a4631186b8926311a471945d5a08208820ffc1ff054b152429f84b0841b083494d8d58841b0a7c1518dd283ff403c7488385072e0ae48b785490a6e129c0ff823f041a34fc120824d1a7620746aa420d834e06a4151893126ce12548d58ded048204e20ffc1a703520834151893126ce125420391ab1bda391c01981390c3a01d42e481ff08621f0c22082a4841b069c0d481a526de34ec150893126ce101c01985d90b9217442ea890708621a8410680a7023d4dbe6a58d4f034e06a40d281ef235600cc6a393670886245c4bc86a10c8a047c0538470a6db171c0194933879e0fe2498c1a7035224c44998032a6cf4d9c24a84911a8d4d9e6a784971c5d408e811824104ae3402811cdbd049633f2748c385072e0ae48b781a7035237e4748803303de374c12090231c76394c30e8d5903de374c14f8907008217249b38431088222ec90b80a71a414d9e2a48537094d408e1c28397057207bc6e98d59053e152429b840d09524a1c4984e91870a0e5c15c916f1ab2152429b8407095238ec74893671ba53a466fc8e530c3a101c71d80430b8e085c11f90231d2209bc6908449242d408e11f8df91ca601d430e84071c76111c2f190230c3a21b45b18e70a6d318b413c516f8a92069c29b81a903e200cc20385c7095245bc6ac8e3b1ca6010c9b48dd3042e08fc134826b1a423a449b5c4610c1e485a9b4c4071c764d9e14f8933250f124c738516f8a6e152420384a926ce4a1a424c25922de21229b3c5370a92101c25482a112664d9c6a384911a9d4d9e2039366a50f171c2039287054624cc9b3c497092a38ba943cd471a9634ec2f48217047e09a41358cf3250e355294dc2a11a75203e2b483bf101d1dd627e877525354d9606481b2a6c7089c13c536182c20672106c64504ea07bc019820d0bb54d7e2908a408ccf199c33885daa6bb102c289535b8bfa17ec27653598aa2455439753578e52194e329854aa6ab07cc0f882daa6a7)) (q (ReplayFast.packedGroup 6 0xb7417080b7200d34661dd8f13066934561dd82031e2642ba687c55f0365342633c82b89a0313f47b14cf983661ed444f872e99ef01fc91847838f06071265ec69d25dd25e61f7869f0ea124c638d8e7a918b0fc498048138bf627da3eec03d26d517be091927089d7016c27544e58c524a82255c56708fe1f2216cc81f251e22f2152c07b0c5247220bcc1a7035212aa030c07d0325001e0308007054a371a030c5ef00c234541528cf71a3205e427280071a3a118c687847500de183c821920f1aca3422152c0610bde0a946878d1900fe340427280071a2a112c7b88d3a854b01842f78d1902f213940d287dd246a0afc68a82a51a02343c2258786854b1f7416c82a48fbb01842f7812302f11f1e3e38e4b1c8e115c71447c78f8e38cc2258e2e8f8f11142218e688bdf25e40038d370bde026427287dd082a0e3403d839700ee0b6c46288131ae61f1c04b89e28f8f1f1c22684631c95231604b89dc90271f7420a80070d5a204a3eecd370fb9217e0cc85148fbb1f74003478780ea1e1a418c0490be24792409c5490a7e01dc25d47dd834606a407387cd8cf203a2030c0070a9214fc3ee806085b306a40d282d900fe047a3c6c02924250b4690082d08f0f18748c642d18be22312030c00700c20b44220904312620b4403080070882410c71b845f1cf912ae0f7805500650b4625580610f1a38dc01e84e5000e068c0d48e4f00d20b446e782af00aa03bc245881285a301a43c68e370f9a014c6c685f100d200f427280890f0e45dc1688e7c8f9b1e3471b85f1007a13940d181a9011237e43c3829722ee20c4077478d800e410c0418474895713943c684e50c6d0186272841500c2403c03f807d0f9a33e465e84ab1a7e37a46ce80370c1e02243c291e9103e37c2255c4e5082a403c03f87cd19f232f403e80610c2212ac01b885f1a7112ae20a806109ca02243c2880d09560b2420a84e500fe01f46924cbd882a01846aa8df51d2a00dc6a747cd800e1abc20a900f00fa01fc0308e630f9a00dc6aa8d391a7e1154307885f90be350a3e6c415201e01fc00386af1cc6348465e87cd1be93486307845509ca485a67ec5e3082d33e665e8e4f08ce391a65ec45508a639f23e3cded058e35c2272c007197a1f1c272823f02f234744c9825919f932f63e38a2784ca33e23e3c6ad047e289c4c984e502f21f1c1308e1c8f8f139411f8a27132605e465e936f0f8d32f61308e088f8f1854272823f144e264c0bc87c7006e10540308f18932701544c94a2789ca34c412b8d6694174b340bd49938bfe0abc10b44e58332066c6908d37047e32f4272846b132601ec6b5807b0bdf068c0d484150bde48824c9c53f0a8a144c6ac82490a8a14dc27781a7035235fc6f88de913263792272c23f1a6e32f429f838d072615144bc877101560d7403b85131ab209246f88de909fe35a42f9823f072e0e141c6839305b609546de8219066e1b445138a0b06960b2c2724d598492367265ecd59197a1dc403d8d6b824e105265ecde112f232f26acce111b0636840d3853f0a6e15140d4846b09de38142898e091327136427f8995132602640194cbd9b4201c40f48e111b0614fc2a280ab00ee35ac2898e0909fe187465e90431c1a350c22591b8997b38446c185370a8a13bc70284d9088a32f2690cd211a6f006402584149a4334dc70a823f1a4209246fa4d37847e3484131824d1bc134860f8807b1bba1054093861988da02aa2f7c67901cd001e0038e7080c717bc18f8ea8806b0e5c1c281a3035203a407680550569001e03180071ab200d41cb8385056a049c13340639a6e35dc6908063006a374c01d82571b6202243c387851c3246748f4800f1d4a394c90b8f6f0a32186475084f91d5608ec7584dfd856a099a6fcc5f1009236de90091e49a6f00d40038d59072e0e1415a812304cf15240d18537035203b40738057094100d60038d590a92069c29b81a900aa00d46fc82671a6e46ac71d84a12442394c80781211a4200f43e64d378a9214fc25980771a4200d46fc8e5304ce092c79547d381e612ca133ce5308963a0201ac5490a7e00d403f84b2811b099c04640358a9214fc25980071ab206a402a85370a92069c8d584a102464882003c0c3006a35dc6db8d371a4200d46bb80c3000e019c10e807d0fa536de6fc807f082934de01a8d77018634da6d8c4651d0136be2c081c49a6f01dc0034d298c5e45a465b4d259cae36c46fe868f1d0933ee2af83b30e5d33ce0ba86fd1b6d2d6e89d83f8921344c44e04853834606940f1484d87ea078a3fec10902511f9e22791a28fa737e46d78e531c3239c430e844f10bd05e620a806100320e5c1c28cf3006a33dc03f81790fa60ae469082a31a6e34041cb838d1a4a0b741648b5b047e08823e9cd3102f1088616487fd061d05e620a803519ee343c03f8d010c3a01f467d8cf3004e347412682210592349468a844d109a05dc6968d090c4a1f4c32688531a5217840bc47d39a1e347468a844d19e615241cb83850a6e0ae469084a705461254484422199ee01fc68e827900fe340412680611a1e187411087d30fce3adc69080191d6a0bc25b6c35d04920d1c5b648939126052a5adc81d20462d6a75bc2a305e13ad614b829f261633f2347c4ff0d1d3ab602782b29cdb183c93a4d739ae60b1c6fa4dc78a92) (q (ReplayFast.packedGroup 6 0x47ec314913aa26f0f7489b53ff85fe0d729eec0c327b933e61d9855f19f11cc644f87308f9b1f3415953fd833209c29fdd2451e4d1d2e38c874b21054fe668382631a3d452e297914aa7ef1ac425a53f58dd20cd29f9c63d0bb54fc63108756a3b3476491a82b8a7df161c25853ed87220aca9f5c58723194fa6314807f04714f9e3108714a7cb12ac0c953e38afe0f7418a817527014f8609f819ca7bf418c76c825b20394f763bf8d0ea797037c9e54f3187663cc29edc04b05654f6637a8746a7af01f48ec513785120b6c8b380f30d0a44dc6d753d5a2764f4e31182dca7a301ec7e453cf85c20b6c313807b25414f360cd8332a7970eec0db80d123720cca9e4c3e10d4246029e3c4410c694f1613d827300f648c242dc07b10b544de89b9310a787136c39653c18512461a71bc6731c6d461e1f69186a77f0e441994f198ad63c629dec58707d61c3c9d753bb8ab6125439753b981ca15bc21953b7a44a144a11bc237046a020428b52858ace4a12099c30102660cca9dac39106754ece1d3872ca7631c3c3ab53af8d3a1d5a934c22b0c7a49a416f53ad8dea370a8c3c6a1230d4e3e342938ea757058419c53a98dea1a143a353a784060ada353c6a7237d4e9633c82b68d531aa496f84b4a7471cfc9d09346a4d349a413c53a1852246ea8c6d18d0a254e7e242939d8d46195a39ac735229e4d1a9cdd14f238d4e661048332a72f082419c522187de1a9c16e86291e39484e91092131e394e563728e62a6df1a749b753938b1a4aba9c8c15d06651cf633a873ca71f03cc957538d8b1a1a74258538b832606729c4ceb511554e1e0c585169aa70e241c88d52a70b05b41ae53839ae64e0689b81c29d8b35cc76281c2a6ff07d48dc537d8d3e03c29b9c3d126e5463e988918f1b5d35660c38d58a6f74b340f15379892e422294cc52f2531460e35591829e6344f43d683bb0abe35c4687872f07223cc29bbc15923454dd6394828d07394dce44a889f0877359475a4183830610ea9b8c0770155468e07291a2a6df16343aa417d82fa448a922c119248949462639250a6d7030c8d753678abe1cba9b2c3d903894b7e08d92dea6b3069c1809148a65b157c1d9932d0361045e18186c31be1044608b8110a67f083c0ae8338a67b058c99e51f1a62a47c2996d16322854c4e5d9836d19054c061079222a5ef48d400c9232a50f4bd494385da9ca70eec1548e52a5cf1ba419b415382a6058c01952cd830a35627b1c5671ec53b2e3228ecaa53f106c25252878c7e1ae293cc3391b9e13ca91bc3bd246d49de26e9294a4eb05b40ce5271879a0f3c58a525f87760e4419382b2a48b044c0195221a45e215403f88c4a427233442a8081039948161c88383072e407a900c39107060cd2088c111006547e610580a904f5477620484baa3930c0c36751c3866a0cdc02c821695ab156c2af8ad4a3070fbc8c151c18776059c2b581bb055e0ce28ddc4850cad46e618080329ce3159c20d8e7109d946a644a91390389468e2b781ba9e271c34789518d8a8212c289dc2dd224e0b82133c5370a92099c253501fa2ba407c1ce4b23879e0f2c5915041879a4102893c07f254144066e7833aa15f1a742c683eb25ee1d5a82bc43508ed41168ec923522a141061e58c06a0470c0c1ce50078b8a170438c42bb85760cea7e3c39d22ba0a342ed4f73881212c27b7c05708693db636485da9ec7106c2504f5b817a0a52795c20f056d3c762c883f10ead3c660b381ba9e271c1c2ed4ecb844e02a413c4eb78796455275ac78107f13ac634f8eab8c8a1ae2754c57f03893a961e781c49d430f04072915a9d2b0fa41ce4e85840634941994e4b8c8a392a740c1750afe070a73ec3bb0406349419d4e718a821282734c20b04f5398e20d84f29caf082c2ed42bb87220aea729c1b70665393e34986990bb5392e0548e47840609ea71dc587096d38de1dd82111c670a2415a4e2f8d2a1a6c2ed4e29835246a270ec4431d95386639091c285b3187416c42a584d20a923e7c24b0f9d38561d3935883ff019c0ff420d88a60832458c5f111612d8e3078b6282ef11640bb4e1188b23c726b3c6011acd142e2bb850a9c1b182c7e34e0987d64c4a171c09705c538162639322807300e40324df9877a44026fac25123b937c61dd90ae947f113c7b9463180e618c2036c06d147d1dce0f6877285fb07b417e428783d60a1a23ec40308f91fae20187ea8fdb100c3f64d8d875e36326b9c5811ae50c561eb83149bdb16149574de98b0a350a687c3b31a1d37962b184328aaf155c9734de18bf2497a6e9c615059649da6acc58f1ab113ae30084ea9b9f01748dd4dc78ae24cb224ec26f093928f62358a3c9b6301749224da187ba44e445085811ae6070c6cec6f502da14526c6c55d26c9360e2ae83f922a64d920b2c165037535fe2c08895227222840e28d7785964c426b9c3dd0e8535c61d9855f0f5a44f40d89057228535ae1df81610dca0cda6b4c22724790c562be83149acf10b42b7933e9acb160489c88a103860d2c3a14d5987da04740e64d558af216726a9c3011a4135462bb85530b39353e6a98d510a95350e2b185a89a7f0dfc15a4893815e00fc4494d3b81e6071269cc59d23821d0a285c51d0a1527a61f389e89a6f16441f887529a631a740784d2587220e0410182b49a43) (ReplayFast.packedGroup 6 0x153c2a68ccca9ef15ec2bb8b48a203147464e4525839e0ef40d1869d0b1a1c9417f83eb073a45743ab87070e1a544c78c856b229e1494880937529fd44062c6869d096e068c2c687250ad6453c1de83eb05fe0e7478c80b90d3a1d5c8ae8541090a3c4c14a86e726624402292c2ff073a02e48ae812329ee0d74a45807d0a49544e34e858d07d61d5c3ac82ff077a0564a855511aa1e2bc6a888af105ce2bbaa88c2e905d62c0aa87c57b079e4ce2a86c24b0441542e19b86c325cd54260e492450602448a973d42925cd53fe1de81a302ce3c642b582a9229e0cec37385da93df20142d049dda9fe27bc17589dcaa0f1d6434e86410d66176c3748485276a195aa82c645237916662bb8598aa07297c52592ff13f9141e2bb8506aa031d7c51a54ff85ce0ba44ed54d785ca27d20b5d49925063a02012c025003205aa5a9c47f01ba46ba43fc3d1079e2d4a10acdcf042a21fc252536787661eb489e8d0f26ce030ca6b54fd82b606eaa7dc22f04f153e621884f29c0b15ac70242d1807a0b42a7bd1b306ad53c6a6c94f10bb5018603094f58056009408f4f6da29e3db42a554f386de32aaa78c78d005e047aa77c37f0e7553b6104809f04e153ae365830a94ef067c0d08a768cab05fc32a51a38782468a0b2c56b0782037c0b2549f87ce527a192c2f7064953a62c38da0a9cf0e9c39754e580ae48caa71c4cd0a950d461608350a88317042ff9440a7070f9c11383dd0b0235a49c1835ea9c30f0c1ce54dfa9221ee2a6ec207056d536e30086eea7e719049f9432587560c92825c60120950c961929498a9b300b4013811ea9af196415b54d58d8e1baaa69c58d0bb63c4c3528756a4f71c3c93d54d1a2c22022a67c6cd099e0c2aa66c369292952761f083b7293952e665594b91905532e183835e86470bdc19154c9844e0f9c8b3538987a24e22a63c8ab0e89521ea438c82a98b1c9c184839ca31f44e4450918ea98752648b18556a983061479348ab876622aaa5fc205297b027c13d48ab914a22ac75ad4911d6952ee0f781f104e50c960a48324a28f012c0744317912a1eac1d59147062e450aa5cc36918c152de054819ca96b191435f477984e61de413c54b3a47213c2a58c6c30e294ec61f593b0a95f15b433a8432a86f15b433a847f286d52b63ac8d30a9570f742c08daf038603cc0b694a993d20e446b454a78d424cc2a48c3b32921165e06185968cab0c146b442d585aa1952994c0f313d11de6027932886a71bd41a94141828205143bc54a18bfe5282a52c23105b5528e182839ca943013c10c549fa27222847628391231d52761449161114a1ee48c7549b8bf20adaa4cc3ab0ab205240d8489b8abe052444d5497901252561e583f8a2c30ecc2af87ad227a45828c7c3dd231d524e14494929d030f547405493a8021aac8b351619a1e45843974f758f5a06c23f8c05d1ee90c863d787f1064152463d6913d228e0c748a1516d87c20ff2192d16d06491cc62af83b30e62343a45ac2b9056a015445a548f805a007c074548d8b2a523412c82571dc1523612a8594a91701540298332a6fb1d649be5489990633b4a43c6fd19c950f6a1e8806a90b191413d54839c5e354aa40c2ff28f951fe1df8021268e0cdc02c8334a8fb06dc930547b80425152a3cc61b066d51de017802101cd4e4610493909acb0f5c6b287aaa8eb16041ee81c2a8e70efc37285690e7d51c61ee8d649b5f0f746d744a98ace12a42a084f4a8df51540278332a8db1a849575101877a059c88084f4a8d7408c2ed54698b220474a33c47f0d5612daa32c5f90bea0ce29dbc587276d174e34280f305bd172e2e985cb0e31518e2639461883645faa2fc6290e314e269c48744a8bb0a3c986545b83e607c416e54598b121d5aa2bc3bd1e32059c9304f37a6220f742c08f36a8ab0ccca148216a8a718f435c545184560b7aa18d4310e8947fe39491fe869b0f5c2c08d73069a070a811c7272045513e02980550671513617082db0c4e4a8232ac0bd0ca94cf62b783bd2679512e32286bca733133c2a54163877a058c9cc498983de07d419a4987930e26240195261a85249841994ec58b020f7489c88a11d8950a61998603066d32f62c68cbca46f11fc25b869328513a5617f8e949caf059c91b83390606395aa24c47f284d511e3df837ca88b0a743ed5443866a17fc8e1544184e609ec03d9188a87f15b433a873ea87b22846b9539782ba4e5aa1dc0a90c8a09e22cbc6590b2d50e63119188a86f10cc2508057248550d691a8019248545168a29142a867159c25054318efe22a2a17c79d029550b60ca83328e631ed4398542387ca508aa15cf5b0739475e2a380bf090a475aa14c4b70d32176c33394278c021282a12c5430a6a13baa11c75f26dd5086101932aa83f19dc71953f18c3e4fc2a0ed15307f1506e91a80192445506631d86b8a82f01dc03d82daa82b163c8a752f983124be2a09c39106520ad2a08c3e10ec60ff29edc3bb041e4f6aa07c58d0eaa1d4c3518f12a81b0eec371867d0e714e0e37a816d2705139628b807b09c9502e32c86b8a8130984132824b20bd3b4e1248ed2a80f1a1498854058766451aa01c6790d754e0697a9377a376176a788c1e307764dda69dc3dd0b024e049884d1d8afe34ea682cf1104b23b3a513ca271a3a098c68254018d56))))) (q (q (q (ReplayFast.packedGroup 6 0xaa666686b92a0a18f4320918927ea4ac413885db0412472407786d10b32546459594f72a76548ca8e81c5097a1ee489e8bed0e5a2fa208bc74d2aa20cec70a8105021214943ac858d0d3a3dcc3af8725022e19643598007225a2814092827a822f049434e86b90c8218f4a828109021e16347b9832d10aa44b408b87050bb607bc13841178b1a12c42a4810f02122154082810d1ee61c6413882a9022e03cc66685992a3253dc5959523079e54740e284bd0f7244f45f38beda5fe0b9c60d4b2baa32307c1738be50a3e2fb22ccd5212a8e37c45958b31160a2cdc25e85989be3552c58680c905ce3d047618f4f08b62c42196c64122f618f42c6869d1ee60bfc3838df1096244b4909854923ae3c4c196955383e209c2aa8c33b1c2a029caa2554f8f5a3632aa6cb0d05ce2c5aaa5ca6905ce299aaa3cb0716260b9c59655458c8a11dc8f9827aaa83439488284551df947c62c691f11f920fac3ab4a0583de17fc50286829e370eec78d52b3a56612c2154c5d900aa03bc01983bb0552531270ac33b0d3a550435c95452a92196400381050212043c2c68f730eb2048c092912d2a8e1a0c1dd954b23e23852aa3c5c90bfe17eca9f8033029e0ce270ac69d067616343ac810d021e042408295412a8a048c09284b10a8244b435c8659000e03cc7b987250d060eecaa58e150b9a174431586e90e9a281490082b2940b0eec155820f140938561dd95490cb2001c3ac8ccd0ebe55341c583c90e9a0acc28881ef25ea472436887cf2a3253dc70a951d038a1ee489e93b32a8e2ee270acb552a2e38523e7d5212a2e1f3aaa6c3bb0e4a1d5c8ae917b25ea408c1559200aa971c941f5915d215d55262fe842caa8f0ba460d554586765504aa24f6f8bfa3dbaaa2c12508e9550619d869d0eb21accaa091bd020a04242c68f7302460494aa285c90bf254fc019814f28c9551632385cd27e21ba41c4837f07160ae48e1554186761a7431d863f2a81545e59a951715f955060878109021a04942c684b10a8244b411c8f7308de10d400e801f0bb65504aa28193293555163829252aa875484578caf115e955061f58707299554fe0ae805e961f4a6c587553d83c604744ee553b874a0e8c1d38aa08f6f1edc0e1433b8d3a0cec25a55398af64cdc0e15537809e4dc280bc72505fe405aa9ad00722f554ce0e4819caa630574a9849e5897a2792a98c14f248954be30086e885770eec02b805b057527264e489cc86771a742c692ef067554b610885f51a3154ae3598641257a1292485c90712160b9c48753b5a202329219dc75f0a4a0cec8da52978bb6516ca785287829e057496f46c9a3e61274237433b8a4a163434e8f730e4a06941f88f1d0d920eec8ae833b0e161c1497a912d0d72176c2fc85f5244e0adc15a805327690cee36492870b1a0cec08c81130d3a3dcc258854107e21c940d283bb22ba3c740e481170d724a5c99f803329cb0c04a724117a00e4fc438c81170c8d1b26943858d0676047434e811902261d647b9952b0d91484e2ed86e903de0ce2364c3f124263c742e590070d061ae49f886470e32176418186c929da00cc0c194e5829e04f2943c69d1e3a0fc40d2833b0b1a3dcc39294e507764574a96870b0e0a44b4943552d87761d6434e8f1d200e0fc42c681c92a5a1c649f8951b086a11b2a96c3032936066ca8554e58d3a1634a72952ba7de1504a8fc1870a25539619d811d0d3a3c742e58759200e1a0c35c875f0c8a2772a4dc46f033a057421a433b8ebe149419d91b4a6eb01f403f93fe86771a742c683eb0eae1c3438382ff1ee614940d2949b01da488ca4783bb26ea014c10792f51e26547c19d549b834a1a742c683eb0eae1c3438382ff1ee61c94a7283bb26ea457497a8f1329361ae2a72c11d29c954a617389fc968315442a78b408a4b14948a755018aa24ecaa72d501265727f41738a0ca29f1a7425a45258a4a073c34e94d7077a3c6409181a30b1a1c942b5914f02ce4cac0b294e507de4d648ae92dea9cb541c91a54d78b1a12c2995c54108fe5394277452583ae14928dcd15d140b46e41ce49e1a6be294a292c159077a1d64a94852504064cac1998d250ce64992292c5250d3a54a4965875f146a283417489ea93bb277450294d713c154a60ac858d0d3a149495783bd0eb212dc2998487037603aca93d48b289e49942fd951f8bea1ae2a49c5cd0b821ba29fac1ef03ea4fd2a00c67927711496a00852503461d64392951f07de524c8a48e3704064994995551f83ae547a60dcc21097a306aa90d5212535547e0e781590d3a1634a8f55258b263daaa91cb490a3a2d12a90d50f07b20f54601551fa492541e03e807703394fd62ec85c927e92c3ea888af595ea2c3c1728b04a803075ca0083ef039e0ef434e858d02b2541a4e4c9c705ce2722a8ec57b079e1e0aa8dc0a108e9546664e8521191d545e1b68b24a803075ca00551596b60712a89c3d92535500634e858d077a1c940d1915d0a4a073c0ac951307220c0418194012a2a3dcc96f55158d3a1634a83ccbd25ee06ec854c53309613cd61738b0c96bf185c96849e193c22d7a3e7d05d2152422c79a8edf00861f3a4f0c2e513c1500634e858d0eae006c0108019023e0b74a0086290412027ca83827aaa27056434e858d0eae0ef43ac950aa9ff4d7c4fd4ccd8aa2) (ReplayFast.packedGroup 6 0x6ec91992f724d2008400f93970e664e8a521c593014e1d9c0e9806101e607642d0cccd224e2c047a985a1138e3a4450045a19b1a1eb43da8851113e168497f84bd14853d4e4e88e91149d2c064e28e9113612bbe58085790b3a213c42891390f5a3d4c6d781b1075e2bba3e2c7c508fe4d7c9f79524a6bf164c05380610f8a50dc3b383b503b250549af86b327733b7c4f5535f88fe42a425353378a9e15345235127aa0653fc9af889d137a291c3bf8d8c9ea72a4c6d78a649d230f7494d47c58f8a1d8c2c9953d077e05640e7857103764984a40923325ee0e241c8944f05ba44ec3998e9093cb06349ff49db8b1e3dcca9847c58b26029c3b383b507f6074c3e286b903f649f4a21839105fe449c89d874b261652344f547c58b26029c3b3806103b2074c1fd83b527721acc99b839105fe276c9ea874b103a27944f194ff26be270452387c514a9279609c89e516ce3b76150829f1ea5279612a82571db9278e4f289e2aa27468421691c50c020ce276fcedf04c2098c7834edf9dbe09948525437877e15b4a1b943f0cea4d0aa0ad527248549f62fd927d0d054ee6a93923293b73f1484d91071dfa3d3c13082a313b54cde917864723861734374522f8bea17e419a4fc5a66e2902569c6b30942229e2fb92bc89d31bf46524355914e0d52030d50900c10f8e5008a1105ce28e215dc5530a9e153456941af80ba0aea030c3e300c206bc23886b91ebe3f120d7c4e90ec601841f180a70d6618ec31f93b9140a0eec85480f307f6074c917847f094e12c49f780c30a7a14fc2ba9415224e459c8ec9507027e544caab95231b5e1ee43d681af15764f8c57055578b3a213c42891390f5a36bc0d78a78aa2755542ce884f10a244e43d681af14fa2b947408abea82b0eec81f937523b14ee60ec84e896032ddca898b0089d301841dd83e32152029c2c987670cee1cfc371941508e210d423f93b909d212c2a0ac593014e1d9c1dd867721521cfc36e86e30e3618eca0995572ab2505405b902b01d150561dd82b90ff20e2c1cb828d16565054a7855598776101c21a847f096214fc595838b056a07bc9c05557877642a439f86e3277248baa09c3bb2825018623a83e300c2490c85486b30c7e10cc917c43508dd354e7b9937e80c30f8c053859300c211c40ec8767245e1ae2030c6b307c60ef48548159037648cc23f934b09624fbc2c79481033a515403081f51aa55556674851d19c10f8e23a83e3041e0eec35982b7277f0ad402993be87c711d42c980a7003e008485486b30c7618fc1f193a10bb6554c1818767076a11bc02d805d06650f8e00f802121521d2c0d2858f096244b42ed83032aa61d9c1da83e323ad554e00f80212aa30efcaa5d3470e7d42a629790a8a81315e469c4ee183c6072ca99915d2a613b56a048ed5049a098c7684ed5a8123b541248ee0aa2315b425053058a6247226a5c5c51a9548be3378675086914962b886770cea48cc0dd427583461d9c38d85710a9505a69178510814f1a7425a869d0b1a4bbc053411783de07c413a40a78a4a049408b8169014e163434e8f7302c212c489685410a662fb427884ef04f61b9c36f863d2609029e05395098c8a11d290fd21f138d5106359863d0c824e8494b538583de554a9bcc20904f5487e4d88d8d13a1149634e8169022e14943af921ea66f12f452553058862007c2ed521f8b1a3dcc392859303c607240d283f1023a05849b0809f2a1207d42ec85c90ba22cac4639213917e0b9c45d4be9a91603ba596c51f260905a634e81690969243e477950f121d2c165968b051b1a29b2154c0d9006505a63ac869d02d21634258847f022e0aa42a08533225a2fa435c935b0d062fb41dd8123056605849df449b8bfe126a31cc3010c7107ee2e081fa97d30aa434e858d022e12c42a0853308fe2fa432393f107120dfc5f6816106652dd63dc8b698f5a2152154c16905522c3e0528474855305a4092863b022e1a740b4858d09622fa435987590a4a11fc56c85490a661504896810f1c2a042408680f31ee61d7c091816109e21b4436f85db03de07d415b8b0f24a6144c3a6816d23ae0e7c1544b0f88fe1524587921303392c3e0f981f515b20fac80b835d073e05b4154caf10af607043dc913d05521cb44b84af5961e0f2457a93852a850aa69d982a916ea0b9c5b442a985d20aa257ad51115ea15ec99b81c0a427163438c81930eae00c41c5937682d314943af859302d2078a8f8c2b7056a489c1c8948a97db46845f6509f8dce0cd256cc5510aa6153c56c4fc78dbe487a78ec389243d385603f91f0949b15442a78a4c9837373c5f6c4ef066213b25f4c5330a821b9c2fb84ec8e97006c00c811e82d31a7425a81170e962fa4a9b937102d2012c3af811d17da0eec4ee4bed8ebe0ccc1c882b313b92fa656e81168e971d2c08b4b2b87763f1a3a5c69d023204748f8858d1ee63c741f881c902c22b74050950927fe17642e8874a95bb0584a9941178b1a1a749778116940b15442a9854d15b926069bc909e90ab32545ef8d8d1591166629084bd19950cee4c08521132d0cb656884bd15ad045e08b914e85532dcc60882eb178d045e19d81250d3a163408b875707d60f241bf9551067638540828109021e04340798f730a4a1d643af84b1225a150428882a90d66510413d82030d05)) (q (ReplayFast.packedGroup 6 0x3c9e2ed828d270133361dd91f08307074c030858f255e477448883bb014e164c3b386770976121c0e78183199a0ada78cd2651e31060e0f7820f03053c6677592691e0d3b7e2a0853309e1244603089110d5e12d2729c3af036138a61df873e983744a44274aef8af24baa56ec3e9298127761c4837f066906468ed823907d2064479349db8606393a0c1c3bf0a66121c39f818306620672488c061014e164c48893850fa21a6434981d30b1e06943b3871b111e02f61df80bc9223074c488492980ce218a488c7d10d4227723e8c06109691d2e1df86930d3211fc2b6943f2a225124aa992bc817b1cd439f406180c21ac405e8e47068a1aa676a89ea8b43244405f89288a4b07bc97b427587760ad498082b8838f09d43b341678ae21cfa05ec0bd00c21a4c34c86a10d621abc053947305aa12b42c98767076a0fec0e9816708ea14941339433084e1d2a0b3c6e70dbe53c205ec06105aa12bc34986990d421ac4357868501e6029c0b383b50ec60fec35481d9140a50d42d082670866129481185310a6a53c405e8e690c0a1804466915f06723b5409f8aef0a225554a918b89038e2eba2d0c0f308ea16823a5d02329e11aa60e9816780c212bc3498699095a1a8435780a70b261d9c1df816729b2078c13ac2750ae2102caa541678b26029c3b383bf0e36018416a86a10d621f444668f5c817f0f4470c406180c202fc23083bb014e164c3b3874b051238dc1f082dd02ce11fc33c8f5f28660ad4311841b13b5059e0308add0b2602fc23080a70ece1d2c08d83e102ce05841448e3707761aa43598c1b05660ccc91182ff0602015c854819d233613ba60dc659000e05841078475086213cca1283292291059ea2d828905ba0eec0d181671b06059460d86b3055e391c9e583330b9e3c6260dc6b9056a290c2d6474b817e164c0308461014e1d9c60d86b30ce619e456e83fb1ca6506c0b08e470e960eec0ce950708ea4f5c08f8431056613cca128e289ca7164c03080bf08c2029c3b383fb18361acc56e94d91b06470491a86df005201f403f937525ea18ac9f58716983702fc0308add077647640b09506948714f42a384b08a4b058419c8133a34213ca05ec2ff26ea047c0d480bd073902fe56e8061014e164c09980bf0a4a078c1da876307f6058408a811b0d721964003819d148611fc2b38c1b06023b7a60dc333096214e429e8c1b073a46cc13c4d539b9e128a521c659000e07ec52182ff06023c640c9827b0b0e08246a94a43a3fe50a434145258d72360c72986e50cea290a05fc593014e01840998add0a4a078c1da83fb017d3a562a8855315d102fe0b094f50d721964003819d2a0e047c05e80bf1d2a3b7c1ce853d09613b7e1ca82ff27c93a560b086b908ea1d2c92e8e948a4b1d2c35c83bd02ce1494729c1d90ecd04ce2c980a700c21acca398767026611fc2b38433286610a40ec92428267164c05380610d6651cc3b383fb076a2b7476f811b27423d4c7e380ed082a394c0b0811b26c241148d9826b044e408c09981932882161c7b9504585ba09c41c891a1066e1b7ca20840b215213ba729c16128ca394c32386230c4242a416e91ad07220ccc5f6919b03393f1ea2d81671b06519452192330dbe0084a4585db07224f4a7a9c63b0c7e3aac78c91c30dbe0584a3d92969e330e4417f913a9dbf018456e874b02c2519476f86450862058474a4edf80c22b742c9816128ca1acca39874b014e1d9c1da945507220c0c8dd94f10c7610c474ad0a92a0e13bc29c924897c30ecc5f04e53803a0c040aa945495bb2b740304d83877a3c626b3c46103a61d9a666c0e9041e4efa569c3031f8d1f460d28e948f8b0ebc6c144618cee51ca16bd3f904c2099470b40618f8a018416b84610cf23d7c1dd83fb25e254b43e8828922ce0ad431189db8406191a3e8cf5f08fe1d2c8548ad288c30b5c0ec80612a261f141dd876327ea0fec3e8811b022a0a2435489db22a20acc3598415041e408c23095250b0e3dcc943937f25cd1f466b387d12a4a161c666807d23191f466b382d70ec61f1403080a70fa133362c392488fa3544c66683bb0fa2476482286b308c11f46a8980f300fa01fc3e844619dbe278c8828efd218a11845cc47d19ca63bf4862909b1ff241cc872844904c21f42729cf53097a29026b3c1d305ad276ea9380e885af1f141dd8061014e164c3b3867705ae11fc2b6943f2a22129c37180572579273e2bc859e8d530eec08a82890ff20ad402a80e885af1f142c989db03c605641dd80a70ece15c40dd80df00c219dc39f8d6728261b8c0d1871b01e6394c199950721c20e740f791d905ae1ae405386470c42173c35486392a4a273c872907321363bf4862910d069209242249272939f4cdc4e7533f8776083c99f941306654e8e38a851a93b7164c38d87c5077606940e5915d13b54d7e1d281b2a4cb4994869844921e54bde0f982b4a4d3111c77a526588aa118485c4f5d84f227724edc9db2a653b862ff868296033ddc2524a45949e12f452249cf9ea612f44e7950f145d290ea2792328f8b018405385930f8a290ca1b8767076a50dc0ec9415160208249c893972a7e18049324b01aa561ae49498f5c8c73133c31c4a4394861c8c1df87630b261f1458081e3034a163c7b98ee09d2326cc17389b496030efc0ac81cf0ae2) (ReplayFast.packedGroup 6 0x10541e4839c817b01840eb8061005e048c0c186b1005e0d1476a82d500c211d425781050212043407986930d321a8435780a70b2610540ee87670e3651cc3a582bb017a0bfc31c82390676243a11cc3bf0e6a51fc9b691c2817b164c3b39473077e1c6c23a83f30c56408c8ae9229202602f2017c18300c2029c2c9812903ba075c11c86b104f608243508e4714a239a413c81170d261a6435787670e36099c1168639005e03bc8d5847f2a2100be1df802f035255442ed934706ae4c12133c6af28e61a64350918904ce1d2c2cc423980c2060c0ee86930d321a8435886af014e164c3b382391daa242c1df8525124225ea0c8c3bf0a4a1a4c34c81909217060c35880610d5e1a8434c86930b260774053876704723b541df891108fe5444a1f840712164d1a488c061030604a435080a703a21ac435786990d26164c0ee876704723b54a3981d70d0a0aec061891108ea2eb4a8c8b67151e15e41d183d1286206ca303c3bf17d203bc1c48606847307c411c802912f7223caa84607877e008400f80572aa601549a385370c0e51aa2d0c915122e12f42d0491195e215ec2ce884f10a222843d69311174a2a4c6c68b6a83234d1c0c848eba5fe2a5a3e7c3af17c11b2609184a487f70fec4bf851d12f518e60a7817f033918ae5d395428b33008c00c80ee87f7147c2908994865750740d941838b26029c60b876700c20cac0c183fb031a4faa1fdc0610b26029c60b87670656060c17f84b50212048c20a83bf0e360fec33b82b705721ae4107838b0b5a0d74818819528f10fee0308593014e305c3b381d717860cac0c182ff096a04240918415020a043c07982bb03a20efc31586b90c724e14aa29391215238a430d83fb033a0ccc0b6817f04d600cc8d683c912023d742cc898287f70bfc09f814f032a00cc1b083c907f518e62c98767077e03cc17f922f2386186c31c86c908de13ac199463985fe191c311836315ea05b49da8ba717823d72315c0f30576164c3b383bf0e3619943998f5b1312510c19b9397073a04fc0a783c900660fee48093b52aaa548c4758daf250644ba195c6750ada10cc09184b4846f0ba4547418380c2164c0538c170ece075c5e18ccd03a208dc35981830c7a4e14aa29505096a03cc0848105024646249d3827129da0cac2c38f7300660cc60a7863886570aec8548e29066206740b6832b2a323d742cc8c1905ce2f9a195c2bb2a422cd46f89546830708dc3598bc300c2075c15d80a7182e33340e8832b27ee03cc0919315056e47cc3e7846f03ae0aec0e885930ece0feca8c8ba72aaa548ca8e8c0505d2115c0c1432b846e1acc60b806103a2029c2c98767199a0fcc1df832b0b0e3dcc1fd93ef0c7618fc13385491222475a1fdc3fb215238a21fdc5870bea191c31092b2865708dc3598bc300c2075c15d8c1703a2029c2c98767199a0efc1fd863b0c7e12d4084832b1c52470c2978f7312210cae1df862b06020cac9c5462b8d9250b4a4d43fbaa2612d40798123262a1f3ca8c8ba72a462f04a8e4237982e01840e880a70b261d9c0eb8bc3199a0fcc1df871b0d72196433287330cee001c11b8279272e12d408481051eb646242e791b8846f164c0538767077e1ae439989890cde19dc33282bb23860c0c1fd8587046e3dcc25a8ed50bb603cc31586f51776370c57843fb8d7219dc23a84b501e64c541fd9542999b043c25a4bc380c2164c0538c170ece0584372856909e613c42658101021204148d5833897830ba41758bc3097a2f02480cb4d2672240260bc1dd00c13016602905904963b6a602c2611da52d362bc857b0aee2d325f6c53d0965279e300843493b715e42bd89d8916f458c97f47d19ae2343c1c891348f1b0f3c8f645738af60f7469c43fb9daa2e9a133d3f708e908ee2c38512830730149f18c1680c3359c133818300c215cc1fd87d10d5e3d4c0ec888f0f1a11fc37984a10b0e08ec0b087891eee346211dc47f0d5e1284253805726961a4c34c819d032208eca2492bc8f1b48944478ccd17da391c4f093b88ae7359c13383bb00c2029c72384b50d5e1a8434c86930a4a223c2c987672aa200a411c8ed5116d099e1338593014e01840c184b50d5e51cc349869902c206743b383fb0476161c263818d111e52cc288423b911e489427884ef0dce1b7c11d84070f1a48242ed91ad0062064a133c7d10d5e359c0c180a70b26279c0f183b50ec60fec9fa847504ce15ca354c5870de5099e35782670d321a8403089db28ee294481180e71c9e39a411c86a881cf008c00c80e693b7223c2194573a24e164c2b980ed13b5279e34986990d5e0ef40ec81590ece15c4714955303761b8c36e847513ce03ac016802f1c9d3d76a91955529ee0f743dbc7b70b3d3d4e23a8d678d621f42488c1f51221279e1de847f0ade4d0c25084331eee279a5c8c49f1edd276e2198fc513fa441c1518f4e92230e4418193768527153c2a68b9e838f0a4c32b41918776149468c83370422276a0c1c911014e164c6b381830d62018435086991222391c0c88ed51ea60eec35785250d26163c0d280a70b26074c38d8767038e14cc05e41c78d261a6435086af0d0a029c2c98767038e1d2c15d89e317762dcc5c883cd1c313d4e0c186b108e92e9e5d38b950a3a2e5a5d3c5210a3e2e9a5d6cb9d0a422eb20d7c1af085d))) (q (q (ReplayFast.packedGroup 6 0x17e4323861f0c42188c25d838f072a0d7c4ef8e6112ae382a4efc9df1a2e112c68d49df889e114c735495d811625744c985470a6a12824aec08b0a8e14d46a98399070e3422464c8c90976232e68f8e5108a62572464c4bb110347bc68b84551c9112ee44080770a7a00a439485470e4e07bc46588c91ca217e425d85da9193220403c8da900f637ac048808b071e0e544648251068e0d744ef48cb910202441c7807900f6022c1ca88cb08a223241ae8df304a236ac1a389de9197220403b853d00f201ec045854711962d8c25dc61f09752d8e1c7839905b635d46fb82c71b5a37dc1c7839516da385a465c88100521ca439381ef1c52176c2fc8e39088a39fa440c4410116013c0558399070e2204442c885119639342218e6a9197115c2228e48910b38b4718844b1c6922066e78f8323411e1644088850ed61e4c00880ca8a3305042df423d9cde115c73f41ff88be39fa045c519011607fc135823d1a2639442348e4c8a33146404581ff04d608fc54d8e508bdb00f48174519811608f4689408b83fe09ac11e823f0116347c30785191a3618dc43291e90bda343471486291a5e13f48f545ed847a022c68b81ff04d608f40458d1f0bc61464307823f16c605dc433886519ea45dc8f48d210bda17fc69145ed8c1e1ca439192e11a4200046918cfd055e323228cc1ff04d608f40458d1f08a2346a045c1ff04d6232c2f6823f25a6022c7148609254d022e03488cb03fe09ac71c803d0a3208fc045451980d21e148f4851925523a7228cc069117a13e428c4c8d89161a0a465c4550c1e01a411f88ca86b71c9c392862906b61c7245ec7270e4a18a438945ed88a639fa0ffc23d03fe09e2134c7270e4a1c4c38a84f9067e32320ffc63d03de17e445e8db904d208f439487271c52176c2f68e2d007a07fc22d8e4883ff08fc39387251b3e37ac73092150fae0d940ff45ed8bda112432289829b3f1c4c0c68714991b49b457a45ed847e1c9c3928de70c3a323472187130e2a13e419f8db324324a3c2f64c8d9bce08fc90a87d71046496471a48bd9b3e36e411e8d1f117a38a46468d0c917b340c1cc838f072a188430f835f1a5e0b7445e8d26991b10346898d031c0234bc6d9861d00ea08fc39387250e26323438a4e019a26340c11f834924e6344c2218d169b7336e47038e291b3e18f470b4db9847a09e411e8d071c1611246f1823f1b723dc470f4db98d62389a6cfc23d26d1257673f84551a3509a611e82790c7a09a24abc399071e0b746f588bd1cb11a3e72284491a6509a60f78395071e0d7411e82790bf209a439487271c52176c1ca838f06ba08fc4ab8d071bc6368c7098e0b0d1e381a4abc53d0a86146c4ae8d9f1bd637cc70084fd0696255a4aecdb312ba3b4c6dc495d868e2572347c03d0d1d3b3e37e8e251c020d1c6dc4db39b66346c72684491c6936ce6d98d0d08a638b26d9c44508be344a134c7290e4e14f439286210e3a4d742ed423d847a09a4187c30f1c9a118c72448c99c26114470548bd86920b24604430f88a211347354269833209bc1348df71c2e36b411f8e510c3a066c73f88c91b1d08f61378269061e08fc11e880d1c2e37dc45e81991b5922f64258e50861f08f48f4880d04d208fc1c7839503320d747678611061e22f4709881f1c150c3e393853d0e4a150c6d18ed31b7236a428980750e3a0c3c3128db29da736ac9338da89d9f09a40cc823d23d2367c7088deb00e6483a3c3cdef00ea392211ec86504d209bc11f86371c2e37dc728823d04de09a411f88650c6e37dc728878704de3a7472882691bee08fc393872505923a5c939833f22bd38a6394872703de101c30285da9c23183c3088dea9be31abc7224db78bc6178471f4d7f854247926b3c2a11e59351e03d804f04d202aa69cc601131104de2f181369a43110c24885e9241e000420b4d199aaa472ca4a4ccd9012202c60dc7ad227a201460bc88b2285301623f91a697870a8412b8db685b3090c16c483d8db2220c41e4bc197822f0c77d4c0380b62f86028819c975b4f7c12782431d9d2b5656a8bac9787430c22f90fa97832f04786844921b52f0622284531de12b5656a90db0886443a56ac44b15a92eb686190fb08ae2b525d3c0670496022257ac61d2419205e24b8043102e47da578d08f088a422256ad0d1088a43c254bc2a11061294609f84f2932b150429984ec8a7314e42d4459ba2ea166a4c4c561227d25fe17f903492f70c0ca41491187721d8c39e490f87de1d42485c5531381240635294d68cd719ac81647cf8cf61b8439f474b875606c239ac3db28111c6e0b093948c7315ac991462b84be351a106c03b0419181e1268e108baf0e943e7417d82a205f22d0c55115a9166608a945c895f0e5c0038659070a0ae21fdd35520290f26a2d8d208677160499a432b888640ea16ac3d71805099e1d2832a8473069ca624191879a35fa0c1c5791836167208bc3350f120cca086c3b10e5902f61d781b2805f060c358802f017a391c1a28ed507761abc292806103ae11d408281090d0a029c2c981dd0ece51cc3a582bb0b424c3c0c840bd80c2075c0c186b1005e11d425781050212043407982d5017a045c13c827b119a082417f863903ba00cc2eb840b0d261a6435886af014e164c3b3871b10f20efca39874b0a22181c15d83fb1202) (ReplayFast.packedGroup 6 0x2240218609011607a430f86251d2637dc4c9824b008e485a0f4c043011607a46fd8dff132628fc6a041e98086000c302808b1b9e12ec394872703de092c7b88ea31d2e248433c91a08113135c68f4037897607a401b8d031a4e09347b840378086022c25d806904ca08948fa8089006e093c4c98c8c849f3dc46ae42258086022c6fd8dff13261f9c6a041e98c5a010c0018e29011612ec31281e900d209941128dfb1326011c8954225800601a471486250086093c03484bb044a2e9a127c62d0976022c0238993001a218c70d422589764b92023c4bb006e011a0f4c0031c52189425d8d031a5e01d44318d0682ef135c71440838a261c5a021c6590085011e6ab8d411ac624a46a24043800638a426b80030c0a101c39381ef1c9e1ae201ec0672a19000e021808303d2257400184bb011638b401e8e5108e2011c72a89931a9a124c1328b92808f000c716803d1ca207a4021808308e2257425d808b0a8e14f424885ed172645dc12988671bd613647068e58807b010c0018e2d007a07a425d80471caa17a42488417102a21cc1128297255a05dc72c4225800638b40f480471caa1244021803d097617a420b8811101a17e404587290e4e07bc40e80210bb618843118e611bd6093c70540438006010c52181778d62399a023c0030d66399a021c0031a2607a40018e2d1ca2010c72a8491009e257425d808b072a150c0f780471a9a05dc6f5824d0c0e245c6b78077065505de521808b09b9011e2f18817044a05dc72c83451add010e0018e2d0bc607a44ae84bb0116264c0238d4d052e010c2498cb7102a45dc3c9886717d635bc0bb83451cb2182c31741779bd6384412681768657048405b9223006605340cc813c842f066c6c441e980063922023c7290e463b82001c00303d239bc02382631c1d07a652180030d6239ea001c217008e12ec0458a4306561ab435881e90922000c6bc83451c06092471341e983d20d146fd82491c350cae10b808b0656124424986191d26264c6ab46199486085c19584930df10cae521808b0c660cac4c98d570cb6186469a432b8c66290c10b80470976022c3b58e931aae000c6ba83451bee092c68f812108da54da001c5e900de12fc195882f105a000c438917723d21e5469080fd0b620b94331476b948618cc37cc5470a7a12cc30cc04701160d1437c80550ed6099430c8d028ed70934023461980ee048430c46f9849a350232dc5470a7a1f4a319c65b042e257425d80c307320e1c15c86331d260a8c2368be48cb7085c52184bb0d5e3a7c319c60f0bc634a226ec5470a7a136210bca4303d2022c1a28de7008e092470341e98a8e2fb2023c95d0976022c02381e91b0e496c10b8e390c1e36dc26e8d490c6621948f4865b0bde35b232dc06f25c1137606182170116011c0f48d8700b212ec26e829705464c2c71e44dd87320e1c722846d14862d8435782b883d3011c0f48e3d1be2290a0f4c13f008e257425d808b0e521c9c391872503de196410b8e390c1e177c319886509ba24545cd8b930cc22d8435c865b16da482472181e91bcd196e25d808b0a6a1c8c2a18603042213d45b18e3e89bb085c23644d9868a12ca0f4d1e9101a10040f4921915ea1be437e876b177a196c5d24217808e085a26bc61f1485085e72281378d62290a023c95d0116218467e80470bf204dc09f84bb011607bc10b94250e4e1c8c3744217827e1ca439385350a8613d473b84d709ba246467a404790c204dc023813f12ba12ec04585350a86085c30184f509b2183c48d92771ced246e81791691cd913667378e99092213745cf421790c217a409b80470976085c3078633252a219c26c9177205e39aa10bc8610bd204dc023895d0976022c39381ef1cde12445c98917082e11c440a804f10e6085c14b92ad1c9e3a5a430c13709762184739891b1cde183c94a84d91cd521864ab8137027e509425d808b10c218b42368b9509b213747444861826e04fca12895d0976022c68b8d0909ba2e5448c846d10c2022c394872703de264c2ff8cf51aad345e0458493173e13747538a430d5a3a6238ed2091485186e3928e930c36003209bc08b0a6a150c38e925b09da04da684c08b1d4e264c6af4cfd89222e8a67ac63b0bb5248631d89210bb5135e5ca84d71cd504de09b871d0116496c73b8e6b09ae2ea248dc6b31cf504de045871d24b6246c248813710c21ab452148618bf212ec04587290e4e07bc75388610bb6188c30f8dfb191b3dc475148619232135c74141378926124404584bb08da2e542088413033621846ab8cf500d2387409b48618116264c74988611a45246e045895d17451c766c58d850976022c1c38723072a07bca12871d0c0617e4a148d9508da2d8a38ec53d0a861c742888d9709fa2eba38ec91b09fe1c746bd861d2316360248dc7290e4e14f42a1891b0a26462c6c08c8d15ea363c411886d1be9323631082689237246c5cb85db0c4211b238ec7270e4a13e427f8d7b2316360403a920f24e6208c19f886d0e3a37d43108d8e92af180c4ab400989fa00243ba4b858336363a5b7c8770d152db68f487290e4e24542ed86292422379a5b1cb9b172a1b545bd49df9c2e1bd429e838f072a150c6d6851b06c214141a58b84849f093c90a495781161c9c391925b284a1ba2464c2c916dd12ee46484410116)) (q (ReplayFast.packedGroup 6 0x176c3118e67010a380a047c7d71d7a0b646998e271d1e1a3c0018ddf03e2380c1a4808f12aa0c6422f8d990f1239123ebc9150d1f399c01087d703e20b6471380031bbe1ca41cc8727070e0e5448b8e9f0c46176c2fa85f70be648bc75d868f1d660ad418d82a11795245e0018ddf05b218ac69947d7867e389c0018ddf05b234cc12d8e031cce48643eb8365041a3a3a48ac7270e4a4f9a16cc2d91c061c9c29e87250a86245443c8510922b3a3c7338915122e0d6c75e84fd1981245e7338e8f1c4e000c6ef83870a7a0e542a18dbb0a2613fc0cd8d9906660c646264915804207c4394872708a2111474f8e450c4617dc2ed42d99d1e000c6ef8e27033236ec73382d9089639ea46ac5c10e2522de1c783950dea0d7c8f348a3898e13b244dc02105720ad405b9184910b00841f3828905fe40fc9ac81a9095e522c0199375294921f61c8838306650aa601080cf055112ee01085ff13ed125e01081790829124e24984971e9e12447a04497892a125c8624493a20e3d5c24990d4804312ec010898290e70e841b48d188a171bd4285486f8aa635548e588608b6344e445085a30b624baa435d50f10c70b2c0c14861874a135a1aac2f706a920fe1ef883e81b7036c15945958b2a095412c824120bd212e08782de905f1df439747c787321f1a40ed00d04963b2240bc0f3253520561da9046902303cc79b47fb824610523f3c0f30fa7030c09447c780060ad23e1c3af054606ca3dbc00307320e1c15a459b8b3652623d3d1cb07f11e6e053936e8f27028c9584787a7fa0d723bac3c30cee1ce23b5c3c31f7d1c761bf936e8df3056c8d146638ad2196e3b18677263118de3b1880e8c670f140dd46278d0a03cc30bc6f525e5182e34e86ba8c0f1414800458b8b16547a2f8d1530361173e17f83df06b9171e1e894088b6305b4204c6f50a2d101e428913d0aad09b60b685a2843309bc10c422585ee226a037c5830a2500de1f09166804316c401b85cf0896171c1368407044a1ac435990cb219218540108125024e3dec79f806f1ba60b2c057802990fa1e6c07e4021806e173c22585c704da101c220822515e21024014802101561dc411f81990336419c7f68faf0be24b422e7c4070b8e110411285b1006e09b484384090052008435890bf0c1602ac3b8823f0332066c8328feb1f5a17c45af45c7806e11042e785c7088a117422b86070c8e439a2f8c0370a3e268a2eac5eb1afd16c62038ad484db101c13690bb08c642da136c4510896431a01bc225080e18dc11f80370c2e09b42f8906915aa185c35886b30b62175486a461b8aca160c2d445f1806e110c2f89107080e189c30b45f1806e089431b84070c2e09b422190730be209bc30d823f152e1f0c406884b03323fe22f8d08b0886426a2eac6490c2a17522f1cf590a0a3c8a01bc4072172089431b803720da09b43194037a122178c31b9033043a08fc1398407217217c402490fb0d621acc87b90f505920a848f180368bc7101c85c8637044a09bc87986110bc6424411f81991fe221bc7cd46378882173c2e38647080e185c20390b90c6743cc22c90e48c4f1acc56a461b880e228c09c4619853e3d5a30bc617218a111c8824617889a110c86945b1a212110c86b45a7a4ca114c234845f2175169622284511dd9089611284070b4a3bac77a84431df9169620385b1080e431422490e4881715ec1ea87b688131024203840b15aa169c2d288850f8e152a2eac07505921752303c225080e2b5485b845d21ce09bc136908f027241ac02485f10c0e43ac16486170d6643a4324803716de1f0a303c407216e117487386b115a9089611284070c0d182e09293f68c0f17b4773844b1dd117b622b84451de516c622d844f2171089622f8224882f105ca02452985fe0eec95c44dd916e363226cc1eb03da1f6a26bc3d107f112ee203846f014a235220cc3b30f5a44f49dd8d0e882f458c67d43738da204fc996432b8cb2093e0618cf8844b101c2328453216d08862f58bc280db01b42d8866283d31b944bf417789de486c278408ba34203746e740898092106201bc2a104aa4792001c7270e52022c25d8003080e373c3028e29006e39ac707817709a647cc0448e6f03d248247af41e99bde098c724878724ce1e9c73c86251ce905de01b8e6b000638a425d81771cde18843118e490f0e1dd473c4177806e39ac707808b00061fc418684bb04c618dc43587fb232e0dcc29483f50b2624c2044c1770005011e40f8da2806f000c71480370c4a290a01bc08b0a7a150c02380370a222eba01bc0371485019e1d9915519f500de01b80031c52189c021404780061814203872703de019c727804680cf1a1452140479cb23ae427e8e86808709341318de2806f00dc001804308d639fc7288e290c0a101c25d87290e4e385c023871d1bed010e02180031c52022c3f88dcf097646847bb80670cf23952033c16109a60c341c3853d072a150c19b80670c42144433c861b1b26002474140679c2e363c73f80471bee18a40048e9c808f09249338f711d3a189474b4037806e344c01b80031c52181420384bb0e521c9c023862324120b5c72892db1cb1011e01b808b0006373c14b8e29008e39447058deb0c3e098403382211cb1011e31682d709762a6a01bc7290006101c39386050e3a12ec0018e29006e) (q (ReplayFast.packedGroup 6 0x18b61ee9139114236bc3a280f30d0a37b2315c3950e460e1c00183330de118362c684850d4612da304c719202e1c4a2f2c057172210d4300873e804300844bd45db80422caa21bc0211e4d0fee010955087af00849bf43c9804246e20a9c02102a50e3e01094d286d7008491b435b8042395a1aac0211c9d0d3e010940e8693008496f430f80424912088c02102210bce010901e85a3008490242bd80423c4a13bc021215d098e01083c882f300840bc4259804227da11ac021102508be01092f484430084717415f8042057a10cc0212691085e0108666841b00849a3420180424ad20ffc02107f507f6010921c832f008490440f98042473a044c021238d020e01085da8067008401940498f0a1b62023c04f0431010e2a88579105d010602982f2807701442174009808e000c39383870e460e5400486010f120ccc37540098042011c0418003072a0e1c19a8c4f00d2016c02181f10076002404091408013020c0018395070e0cd46278725198e002429e838f0a86010428a8361198231dc37e836b1c49010629e872500861c9c2a1887880770084023808300060e541c38335189e01a402d813f0e4633143928cc7001208fc02181f10a7a0e3c2a18023005606549fd8b3b001e166401d88bd1b421eaca0281b715a100ee1c780830a7a1c9466383950a8614541b08cc127c631da007cfc906c208d2004c043001e00ec2a18547000614f429a8dc90082020c00486f50a223302004c0210086003c01d85430a8e000c29e85351b920104004808303e21ca43938ddb0c52176c2ee84368083000c27c84fd09fe376c1ad8d9a807700840048043008e020c0f880030e521c9c1c3853d0e4a0e542a185e5008218043c485db0666182431486350a22219c8ce803b16f6314c6268201045e011461a86fd1b2d00ee01080090bca010c04187270e5207c402380410c02176c3c48629001e00ec02484fd086d012670583191b1100ee01d8e248083008400485e50086003c023808303e2087400187290e4e0e1c29e8725072a150c19a80410bfa176c30486290c6a14444328cc11732331c62791e90afa08bc0ff881f18ee13f41eb83548083000c1ca8387066a020c0208e1b1d4e0c6c6274041801217940078083008207fc034860f248e219443691e906ca207c02481951b45012618d820d1b6a065c695404180060e541c3833501060a843e38bca801f011c04180090006151c29e85350a86373470985e504ba39349238867233a477c6c587891d12088400781fd0082353c8218048808f020c00480471c6a000c6e68e1304ba179439387231c9a22c4923830d0442219c8bb919d011220c426986f10bf601261508e82808f020c021800904c617940238e071c5a0974307924710ce2194436919d23d20d948ef881f041a361c6d381971a19011e0248e0b04b2183c2f287dd248e0af468388651b0a065c8f4804680931794393853d0e4a150c12e80f9042e09dc3ee8e5b05a201242f287270e4645dc8ce808910620804269830d0de217ec1508e5484ef17943918d131a5622c4923830d10ce45dc04484d30dd9085e12e8277042d0b4643392d910f2398210bc34f042d09de12e834f01f2179439385350e46150c4589247061a219c8bb808909a6066c6ca823d0de217ec13b42638006151c29e85350a8637146e4860f0006370413187dd057a33fc0cd8d7c84ef364c6cb860d0691020e1878008808700240418881001218b4001808304ee010c5cc40838332020c00442698c224b42041c38f072a0d74001862d04e6010c29e87250a86020c28a826917762e245d786fd1d16118c73c40838a7a1c942a1808284d31c945ce838f072a0d745c1853d0a8614547678b96847b1bb491f84ee8443384c18d8e8883ff396c18d8e0a810b2f3c55680c918a900260428008826f381c18d8e3e811f00849c293f2810b04dc0424069800601a46e08dd9063a35f2034ce2106360c7c6c2403b8006376c18c8d968013000c1c38395001200eca5d827300f601a404783330042000c6e88399070e0e542a181990146027c6d6813d006607fc6ab82b3053e27c20ffc0ad1cfe363c0018dd103ce02dc6ba806b22fa38e42f490431d260a844f8408f83360022034c009000637440478e16807700240018dd11c2e095401d8069011e2dea034c069001100ee00480031ba2385c034803b011f0c645c2406980060e1c1ca93cc8077000c6e88e1704aa00ec11e8e388013000c6e88e1704aa0e1c1ca8d1f04f6002419a8e9906362dec01d81ff1c7100ee0018dd10bd22d74150829f0c5500260018dd11a3e09ec70b82551ca2232c0348913011e002471c82d11b1e00ec74e819513bd00ee01080031ba200ec39487270c52176c2fd82211d25023e0018dd11c2e09541cc838f1bee22dc74e82690c4a023c74b4009804207c40018dd11c2e1ca439383870e460e543c486010666363c2ed86f1063218a42698e9d001239fa315cd5720863a4a16cc0030c560b646eb462b85420a7c6ad45e980060e641c382b320861f1a1a4c5e900920a8442442d9854634f212dc6210e25023e16e88c8810b021474f82d91a66000c6ef862b1ccd021671380031bbe0b646998387072a3a3c0428ebb066a0c6c62784531ccd021601087d71d7a0b646998e271d1e000c6ef825b00761ca439385f5011e) (ReplayFast.packedGroup 6 0x44f43a2868505ba0fb417788f907ef156ca73427590ba196415f83f7115e22ec40888a5227a17fc49182ef04e922ee42e88af0af222ec0ed88fa917707cc8c348af924a24141f68274902307c40f987450d0a0b741f688fc8bff539c2ad898c88ab07cc0f78455126e217446c88db074e17fc8c388ae88ab07cc0f780db08aa0e94473445583de07cc06d810b1022237c49b885d120603a4192890526ce23ec45288090af24bac45186f508aa23ca408c1ef03e6036c96a85ff03de20444768933126e20249b389ac81b70f0406d481183e207bc1b6824904aa0dbc4af8dbf1b7a40fc4a745ff83e207bc408892106fe092412a85250b2a1acc80e45ef83e217bc49785ff120e0ba445d892b02162174478893b11c6204449083e706da24b2490c9211265238e0eb88e2902307c40f982dd05b61a1440849559aee36ba471c3a3074a238a40ec55d04cd090640e824104ae3b4249bc3c3283d24c63ac936e925325641b48946923b0e942ae81b091470ecc1b683f88a93147c6a84519a62e16a20f2c5590be103a62e485d90a321bac0f288e7134a03a4996813f1312265ca61894681d3239c0f28519134a17242ec86eb0b06007c0f7802d0a92158426388a3131204fca0287b5113e33ec32c891d126e0adc2928385070e4a440ef80e8923b0bac456c5ff1239146628c85ec83cb07943ae88ac921b4d9c3dc48ad8ba21764927931f26dd169e486890706bf0eec1af451986fe0eec0ef87c724250d7e0fa81ef066a0dcc19941e591ce17442ec8713125226a41e8899d0afa0d7c2be89a50abe22b41e883a503ca075447e89331102019c48c85f104ce201c0b681730bce44e445085a7038a35cc9888947015e1bec37b86490a310d7e4d281f103ea0d8c1af816d06fe0fa42f688fd128e537c0e1492991ce26a44988861100e2284494493192b223441b68393123924a64ce831512b1248640391391142174a48dc369074e3adc39645a783e207d40f793ff06fe169a48cd14507f1245e1d289128ba736bc2e99310922715ec2a983f904ce201c0619139038a03cc09448cb8aa21672085c1f103e60fb408548c98af21d1245bc5650ec24b1242ec3ef0f8d1f362f7896a8f8f07c40f98ace8c6715c4319477ba87a218208fc11f09691d96450878b058a1d122ffc39311a10b2616582c91ef117be0ee88d08bdb07d40f785a7866605849fa45a58aee167a2a4c9a50a92251a085c10b05b5152636a899689430edc00f81f303de00b43e6852488ab07c40fa92068727028c9c2437186d24d9ca4b43278b0615842d44325879e0f4448242ef92060fb44a042d986320dc48ef42af8e1e47ea13ac1f103e652ec35682dc84b30dfc1ae41b78cca06dc3aa852f0a7645e41c18656836f0dfc1c591790a66195a0bcc2bd236d055638586a480c30da419240538dca1dea020c2272359008615f83f5052e0084257804107c24d6414483b50726522c13183fd00a60cdc19982030d6205e4a0b81ef110a48e40db8a2728521aac91c8685034614fc2a281a500c22eec91c853f0a8a06940aa8af30dfa144457c41b7944e001c6968e9b1cba388c22a860f10ba47f417741558d0a14fc2a28d3b293a05b428d81b719e605545c541b79762055636e822080c32a4c5328a851a764f8c0b6851b1515008602083e105120ed48ae914902aa00840db815507c2010414483b52046014c9ac83fd055e0ce42fd825902461abc13193db00c10966170825905b50086899821100aa00820dbc15501860f8414483b5204601048ae935907fa1d8c3b28e37044248b4131812301be038ca27827514ba26fc36886590e610556020903f07c2452414483b522a20acc107815507ae0454a264155876a0a2415983e100821fe42ff902322ba0884916807f006d014e1448041076a0f84029925f095e0e72029c04107c24d6414483b507fa014c13186b10512055489983b507c20104193839d02f214dc0db85490942505c108805308ea058495e41b787c20a240aa9133076a0104193839d0bde403a0aac0410cb2001c81f83e1036e0a240aa85c10cfe17bc16d82d92542077444945358b4e3c642f685a51dcd0b660aa85f30336391a0aac3e1008219640039149076a4574029802080830ed41ca87230e4e000c19a80410f8e17ec37483b5072a000c19983e107320104159948b07fa055445b404183ba0ed41ca800306660cd439483990a8e1c9c29a83e105b206dc02080ed05c20b6c0cb8235284d0b661da839500060ccc19a80090e4e1c8c0cd81610dd248bc2fd91f905ae0b645b348b780060e643e382b30d5e098a458c2ff110a1c9c00187c7046a0cd2449c023003203a2440cb5b038519ae148866a829b15c40a681ba90f34edc25a886782da1a1469d48658bea45ea424c5770d1d20be38587050105207e2a98d54902715c434080e508651f763408ea08efb15e42a6877d0aad12ee144918105b6456c25d82b2805300a434545f1874a17c4430474fa272168a352c5890e9d1a8e3d6913d280a453439642ad8d4a1a8c04142ab85560ab41ce47d781420264019449b9b9e126c25247858672373c25446f18c4a45e432680888db30a2469f916685fb08d432686db0d0504c6098834105fa1e940bd468f8a9a1672333d4051126343a316c5810c5918d63d588951a1e33ec06186591bc9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10d42fe816691cb11ac87948e390622682470d4050abe3cba3fdc2ff270518d623f87c9098e06a40d386350316420a31ac15f006610a4277462d8c5a18d2160c4ab058204243fd48df88fe158c33a8761295e544439b805710b1236e45f88d98a0235ca468c7611a85231e321924e8f9b0bfc704424f88361f343688e71132a196412791d2884b08ec9f593b7099a133c358846d06aa109418748c38a6208ea45fc1a1080a100c29687c1038522ee96493ee91670e9c49948b18c8613c4300934e915f1a7485448ad879e16ec2da88a50f7220246b981c3256e24ca44dc7b91b5d2216052819c90bb120c0af483981e621e2418c1df11a520bea4c89988a13101420081750a1220e43e08e80902316349d74207840e190413d41cd8dbe020a088c11103991fa61f3822705ba0e449c147d7a27222844aa47cf8cee1d649814639880610143ff44f78836159c0ad863909ee132c069864d08dd1f362b3932d228604fc44e93dd09ed1f1e660852119b11e9e4ee93fe8f0f318466d86d519d51d4e33c91708e8f1a7433b86ba8de3140427e8fe08db303cca8e467f8b0a4bba09bcfe11fd213f47f1401f803e04da158c01f056105e600f81788c9b007c3eb42ad803e0ab2321c01f105d18ae00f86f08bff007c44245ef803e226a154c01f05510d7e00f835e87f7007c1fd45ed803e3db20a9c01f02a50d3e00f834e86d7007c1b5435b803e0d6a1aac01f06a90b4600f82d08693007c1a4430f803e0c3a088c01f02210af600f82bc8733007c1cc4277803e09da117c01f045d088600f82208bb7007c6ee415f803e057a10cc01f0431085e00f8216841b007c1064201803e080207cc01f01f1022600f80888107007c04140338066007e00f87cc8a7f3d8c2a0946084ab092412a8ec6803f22b4175801e80c7136c0228062871b0e3429f87548bab2eb48319029048a3b92121c243210114f68569063048e40a225dc69d272510de45091390b0210dc0e14455a2722284a3a8437a51635ca1fbc2071c650e7e114811b05bd0e1e35e864d0d7d0d96096806b0ed1088e03580af04450c1e182931a85db175415091e280c704b403142d7899230120b3c3c502cd08d62fa85f30e6d06b6096834b02f504de0d38201095d036e1e88579298d02363f884a480d31edc39483e723020a2416d8727032e17cc1c384bb00d2049c16b406987ce4d541c387270976460414482db0f6e08d432c800301b6176c2f689e9011a030c29e813700d206540e68aff19f22992046c38707ce1c9c25d80c30f6e1ca48c0828905b6065c33f85fd0be608d432c800301b61c949aa85db04620c1c34285ed13d2023409b83a100d204fc0ca83610dea06b45de8cf9152506b61e785810e8e22943d6913d035a2a1c1fb8a90826f2dfc67c8a82811b0a2400180db0e4a0a5c15f808d17022dfc541949d16f102360018137024e0bb43f287e9233a0d94418839f086e115409c845901190c1e1f38381060a0c1c10084ba8bdb0f9c14482db04621c8c1e185ed0402069ca5145ed87861c8c1f38289095e46c425d45db877622c22e4c5890b91176607993b68ba305b469d41f183e2075c4f544a18e4e18aa155c003055504de09b84a08b93063493d45ad8c8647e2152c0030549169e00185ac836f1d640db41e9877e07a2295c56d0f9d14962fa924085930e2c16440478bf2011a250c0031b8911560018cfe886f000c6e8439f800637021ccc72327350e4e27c8b2c871f0ef4a3e437182ba4cfa0d7d549035d0d7e1aa8436869f0fac1c743258be654b2168c3eb069d0b261cc82d08583403c25542b18b1220bc3a94275898e08ea0fac3c503e71d6439e41f18aa62a3a0f7d49f150103a63d3859c81cb0c140bf923c806303749d2401f8bde00c400f402d85923e141639084803f00b42f781f303de039429282b722660e7c1e183c112d6251c06188e701d224fc1e682e911a2037400f81f5033e030c0f881ef0e3e343c3d587b5113e450c189831b0f160b0416181231ecd039601685ef12d603941bf81f303de0acc06186590cee23440f981ef01b6239c67c894105d207d2085c72329c1039632c867701ca24fc33b81ef03e6036c174810b03eb0e4c491410b879a239c1d2819f0cb207c40f7871f19f6019c44a889d0efe0d7ca02894706220c643c582c1058a4074357901881cb001c2e885c903e207cc2ec81f503de03941ce85db0782251c47388bf05d2236445982ef0f0e230a072c009117e0ba44598645297500b62f7802d01ca231c08588f503e207cc0f782b104ea0aca158c1ef03e6036c47283250cb2030c1588cf9283e25c2192c10b11ea07c4292827586fe44dc42e897281cb17bc018c1dd03b21282016c5ef03e207bc22a80e5021600b449b885d064a0e4c49188ef0b4e249448688ab0ba500b60f781f301b60e4c470402787de0e7200fc01f004e00c40168267103a154c4c340e581ca09d2177c3a506e109d60f881ef04ea19e435086d884eb07bc0f9948f05660dfc3e340e583de0f0407283a7074224dc2f6894a81cb07cc0f783c105660394292865908aa24dc42e82750f8e0f9c17785ed12510bbe0f88933124220244c789ad227a0fda13ac85d0cb207cc13a85ff07a20bbc1fc852b101244f4a739187120517fe0e7890485df0afc0f881f307a20fe440388091142) (ReplayFast.packedGroup 6 0x143bb45b5800a1dba2d7c6791971163e6f29293232515561f5875d26dd14b633c929e8a1f0a241f681a50e4a164496b869f24420e748b386cb06ae1c62284d0230c11141e2a98ae289c3458442844df85fe35c2202c5710cb50d463dc87bb0fb61fd41a844038cee163c0d291570ada11fca8891e10c020d5497844018eea19dca0686dd06aa0d7c31d86b4869b0f7439081a1227222841a6878a87ff22a407987bf1b5d0e3614483e7207e44dc81187b7046608ba1bdc3b928210de62af87ab112a1f0c67d43778aba0f7440e8d6526bd0dd61c58ec4850f1ee44528d7328ea1bd40b6883e80cb1d8c40a4005920e0012024c4c70b1500463d5884f112a343c9dd859e800b001447f400b814604a2002c01111c615ec1bc8553033e1014201800b00ca1c7c1d9852d100218e43da889d10a2450c397888b000a508c4b1400b80161c7c032400b86f2067c201840511c6154c2bd8801113a002c02486d122860192005c379033e238c2bd85530806101429687b5001604fc470874b02c22532032c00b134d012676f938d002100161bc819f0806101447185530af6200444e91430c7221442cf852d0f6a06cc24a81b10f0216f42dd80050b6a16bc2dc83cf00920fe2008c00b11c615ec2aa83790aa6067c2028403135e1c7c1d988e10a5a200431c813f0f6a227442881b322861cbc2cf80c327761b44445865913224a144cd400b80ca002c263856900220ddc2c4801526b60a1c1ba86a502aa0e321bac62b0a210a1e2c4837f070a1d549ab82b0802b162426385690e461cdc8bc86e106fe0e1415886530ea900462aa87591355002e1bc8011002a002c1d28286802b00441e782868017004403288e30af606f41bc8553035620c41ff840106ea0a1c1fa81e306f60294005801502da143c45f8e2b08ea17dc1bb86430e9244b200ac8e306f2154c41881ab037a00441ba828707ea0dec0f180a5002a021e9f081b0802b238c2bd80650f5644e42ec81c4801706f41bc81ab106200441ba828707ea078c03284f911c615ec2a9819f080a100c00587ab0f5a44e4413880903860fe400a80868017238c1bc8553036204fc4188379035606f40088375050e0fd40f1837b014a49d4005437b89be0dea043c4df09f20ffc7208087024e13846b0400b80220dd426f81bd06f206ac418828707ea078c03284f911c615ec2aa85530b760ffc00580050b6a168c45f87b90f5a06cc2708e411b4a1bfc0cc888d2502342a270c0c309f213840cc8051014a4cec949842f0ada129a270c08709bf238c2908998810f021c1bdc5550eb22612043c5550b76002c00285b50802110472f8d11010e4a9437f40158aaa16ec00a800b0b6a0d2c47d86fe850f0a1c4b6437586f2238c2a9857b0b3a21443d681b1027e54e40b68011037a06ac418828703c61d6447183790aa6167442888330aaa0ffc202897513360dd427084df12a21b441df92a312c20db449380a303390a1e2aa875b03ba2372008c8e30af60de42a9819f06f6100c202852d0f6a1e043e0806509f214244b683a5079e0fe42d1935f225e0714143880305320042143c5bb0016141a008c011001616e416182870f2d14260ee88d28a0f0c4409843e58c0210b21bdc4011cc90dde2aa89aa80cb019447188db11c6267c2aa89ab0af60de42a9819f080a100c283852d06ee0dec1c483e507d625b44ad890306d235ac4a44507933e15544d587c11d02256c1f583778aaa24c44d54065933e1b5c269837911c6154c47683770af6167442887ad03620deca9c884f106e15542dd8015000a10142da84010a12141c3808889111a1e7c3c7814b1356185c4b6837506de247c03288d30146344236bc37911c6154c47683770af6167442887ad036220cc42788370e5615542dd84050b6a10044cf85090a0e1c04444879f110620bc1bc88e30aa616ec1ff8015000a10142d7814b0dae137a30bc75b1d19155630b855503a623fa2aac8e30af20de42a9840508064d44390819f207a1ee445293111b5e51d46b9868501e605b437a92f30aaa267a024c31d0f86012230bc9070c2e23fc471840508060de49a888a515de154c390819f0af240f41d2855511ea1ea4456461791c615e41bc8553080a100c9a88721033e40f43dc88a511ee4c442aa8daf28ea35cc342896701e605b430b490783a2234a41ac6d112fd1ebe2b480f90e6d13864718379293205243d7883509c1241626394e891c30de40cf840508062382481c3a502ea15fc44047578eb253bc9b7464f88fe474a1ccc3eb0e0e1d5a1c6c7250eaa0e341bf83990a96193c8bc41b78d2206da2f2c42708520ab42f292ae8c6b159c31a48fd88fe4fba47dc7a902f522ee3a287430d0a1bd445d414d878a18cc0a681570065038606980e1006523e62fa85f302cd23d600a800b080a100c0d083cf104e22fc403817b06960fe246dc99f0a3a26622aac405080606842aa83dd11b522b6202840303421ffc45644e187fe10142a684e0895712ac23f872700123d8c10b841b2681231e3ac93030cca19bc46348f38d2e0552478c3ef0f3523be3ac91d091db101420181a10af640f2474c3f123a90de647481d711a50dd620284030b3a0de4427837706ea209a2f2c5e518090de6202840301d20de41bd903c91cf08b401945e589960c3a275c3c50ae21794319805b09d6)) (q (ReplayFast.packedGroup 6 0x1a849e48349006e1ae408d81a70b4d08e6009879f07c20a241db8035047206340ec8667128e08bc41993c88473004c3cf80350ebe1a8411c922c84cb09944e94035800e00d4257495b8c421af24acc4c712af063411d416982d208ea4a8c8510daf44f436b479f8026074c4a8879e8c4f05b43134951a846004a125c24920c6092c772424984c209224a0c051086924c67dc82511f3d1b5e88886d68e131c24a654265939652644d8425784ca095c82a426984a209a2495c67929691ede4a08516895b190404142b3a2f21ce42b4934484730f8414483b70a8e0e7411c853327dd08e60ec83b700420a241f0892b0b0e152c25680370472488c00e94eb0a2108e608d81150b0e00841f08289076e0acc3db83491262060411c822b2745251e11989468f6f007410287b690670a241db8832806b196401a494faa1620fa4a6c52f251904f61c8813d03f9252e31092c8868b0d1470a49498b8a45924a3c71106c5233646682789283133438a44ef90fa4542026c051009a13ba49fc079210518d62c3863492771c2404143078b9a46220c7c18f060d24de35882788bdf07f42f74833a2e220cc15a453d80a2279a121c53d0486094412e901c8487090c82a493185120edc88d9170925f1ee489c87ad227a213c60b492d840648048a8424984923b62495c543299e0e722a3c54727dd24962a8854f18411a960db864301061a5c352491f875a0eac565459b8aa614842cd48fb8766229460d88a88027004c51a40538ad2014a212c41f2a7d072e2c4931c830f0584a31401391f6164c0098425123e078c0c381cb0dea242c4f0892492530db49c441878b26004c0c381e2924f0eec74249258b8e298247dc593002623ec0f149238c4211d20d7c42d0c0206ba0c3c1870a2d247e02481e2921b161c7e5415587761a74053879b02aa1a941c4870506be084484f458b87a20f2c59441cb9ab2061c725858b276e4fac28b93e9099a072c4f2915e920f15b41fd48ff8d3a23f247dc3f10f36109247ccad10a422b6a47bc70f06c523d62a88553159523b62a9854d1585238e6508c4929322b3246dcc6719c65264576488398ca236c6704867a9222142212c0130b26078c02484249003190435c44259002004c212840310e51eee1c093ec884b004c2c9842503c51e7e2c389d514c21e7c43387ba906701549114425910652b441981870b161094298876a9067004c4f082bb14c220cc6aa48e194a62376a4c89c091b7526457548838026164c0f188db002634c49e088830fea22942bc8a0d146a0f3445d48db8b26004c0f185930ece1a740c393ea91a7214442b87810ea91fd63fa8a56917f44e445088ad9b5e4e3c98848899112294a441c7ad227a22344e18a552932286a439c9c114a6286442ed4c314bd20ce42887ad1066294a41cc9bb29322852419c9c1102b526450c48018b26004c0f147f5938a2874a618a628f933ddc15b47a9834e4e62112c3690449009e3928289004d004e00981cf0b120f043d4869d0f3d055e1e080330eee055c0dd47838af61e0a3e0d2250a35059632280a908e9037e6228cb10daa3272009ca610026037c0b284c70ae21c8c0d187c9090e20aa3dbc30b0b9a4a8206fc013280213ac3db80df13c21fd40e789d513c21f0426686ef11f211b23fac57102b220040c580990339037ea009337146a004c6aa884f039e037c40a8a290fea28343eb89d4902b355419f881514320e8421d40df946a500499b85c70dea037c009443b87a2213c21d88568bb307140c685d8881320e46e14013a802102444184092802293427c89e1039e276c439859d109e214442b9139227a1e044ea8a6128ea01ac4509311146a004c52f4409878210242b581651c0a056c9288601037603440c08833247e53549c3931b0eed20ce0b283c10ad6056c0dd80d1106510260e789d514c222fc42e8a61081222b242eca6102da2174a3a48bf839e22b437a93871f2a2002456c9d524aa05b43dd4801878205641988800903314c440c488d9432155c529488994be1b5450c48839c0a059490d925090e7276c2ce884f22722754a878daf1471217652987b9227a297c2ab8a1890670cc441943ed8aa2153452a42d587a20f6c16a411187da0442422c04d0c6520ce32681810339037e0ac863301a2037c0c085169063080c04b9326905f153c2a68cca9057060411d48298742533240acb1f10e62c920c0c18b030120060dd877781a21dda3fac3c103460a241f386670cee24dc0b386030ddd1f4633b915a8f83161c11d93330a210ffe43c83ff11751eee28b86f50bb2370a009c8a11ae644e42d1950129ce22cc36085e728e2004a3dbc67702cd1ea6144858907de1a7c96b93b10e0a1c2c89d822f07ee0d7a0c0c18100651e7e924818b27d51e5e15e89788f1f089ca6540e7a53e3d8c29f80e710b91c763ac871d03e51dde06f80328edf0d24170476982f61d6e92b80168cdb19f433680828eab0e9ca48893286af0d5c365945e8e6f52444304701875606ca37fc41f09491796392859105ae17922dfc75f263916e62dc85be8daf1eb43e846678e4e46c232dc2032265194e09e803286cb08440414005800a0d92111c005044518e60028666828300140a04017800a005a30bc0050ed1004e00280128c13001441445bf800a21122dec0050b7d16ee002882a8b73) (ReplayFast.packedGroup 6 0x320c5a78cdb1856072c0b58ce486cf0d9c630470987ce028c11393630fd21c24320822086cf074431281d715c632ac6768ae7169e336c61589df0b0215643a587ab06ce2bc61758bb295c71e5c6154ad599560ac61588cd088ef191423b8db104f518961738caa857b19d454040f18eb206dc69b80f10c4a1eba0bcc759036e05e415e4acf85d60b9c5b8436787ba44e44508daf28ea03cc0b6933127520d9a540c2a915012ab614c878a95370bd47574a978852128a543c6d1272d2a0625284a70852120c0194a43825a051c111476982861da24fbc7d3036525e61fa886892eb163408794669137320c7408ce490d327dc630467b8cf6241a1b3c3e706cd01661e28571260e01623f7c67703a22c7458a8a4305c7196c101892705c60a2c4f84323856201844d587471856318467689dd123a1574174813f018613bc5d9428d9c8e0a3436e808e80c30c34158889b29720c8c4d580610d491a463488b4e80c31dd4368876b0ad20e8433b87470d761a14030858127110186642806119b90c8e186889b29720ac40eb86a50eb241041d083c30cee06f4573881d10d2030c4038809056e0ae43d687ef03ee09f4a4c8323069a320a191cc8519ba0c8c2b486d112c1226e15889ab12f207445a7876b0ad21dd433b83c312ea226c5408c2f05d22eda4bac76b0ad20c343ba91cd0cee25d2540c30d0146081c37786c3249633b24bcc2b1135625e43524a65962a290e1748afa92f30f0c33b89791137226c61582e91765226e39083cf033e0e840518a43185627742ae891d01860c4415c812904fa03cc3ed889a94870f3c0de881d10d2030c4038375057125e63ac8cec85632fdc1588a430d4a26ac064897906ee320a4bcc9ab1b1a1eac89c89791d0233b43ef8ce492f336343d59139079e32143ac897905d62e1a4bcd31d0aea0714079869b258e0e0c044c1b712f24c74297808894870ac45218a5d97ee26ac0e88b4f1b1a0bac3d58bb3227252aa521c79719d926ae0eb8ae68d4b07445a742b198560b9c5fb4015836e1d6400a86a50562190c36d8f1c857b06dc3ac87af01f219bc15e821891631d6447988b08b4f06dc3ac89ab24961c342d3496b821200ca244c489029e25aa51fc0c3027e13ba1bac39106e9289e146939e93f3024401949f7a9e62eca244c289091127c60a7815d006520c60b693e0891320c42444015898e00524f3c091033913be10184ee8e670a2c97d4037877e0e241c583370e6600da434c93307f20f3458a42bd857a21a24efcc610292336a3cfc79f02951dce0f581ed0f15005e3b980169167043c71d44f18ac213c21c6d4d111650dce1dd838c86570dcc195865a8d470ecc351492d8cb2019a1b9c20322a224b41b9887c93bb1f5c3d549db83f23cca4e9d549237a1afa4e5cd8d293e1eaa4dfc21922f126be1db94108f2f1d643cb455d8aba4d7a31cc12d0c71009e0d183c1004d26b62a894e693571d640db85b902f317040bc45a78e0e0af410c85a682f31a5c0bc49a98e420f6c39a88030dee1bec2dd469181e21a5c3488d370cee1dd44d487af0d8626ac377415382a606ea3cbc1b70d3e4c743cb852f0cde08d435b4975a49626ac15e4263877215a498c873b0cde199436d897501f1015602a8262935717d435f49a98eb21dd40db8d3701e2189410647cb8e4a0fbc9ac828907764b1c8b98103003e08043e583c8934f0fac3cd49a5851e260a4d1cb7705ce2daa4d0c6d12a01267e1c88383066d16ee3b985ba933b27d46c689ba93374bfc5154999a5fe270a4cbd34d006513a62748c70932b0c5459240958212025409449938d7a1ae433b876693230c54535498fa27200424c6c379074e4dcc1a6829b19f5261e08e897c802b15a49ad8014930b19043414353a37e0d4c16f469b8d3651424c1c3e7241525c634d897086cf089c1b389e892f72a5497f8abc8fbf1d640e547c18b12190c96b441388262b323d8c10f294d00461d9854f00211cc6087897c8c570f640e281c301e605b425a888f0c561f02153c3b10cc21c7c6c680c90f561ec4398878b0fbe0a9a4bac35512e125cea118aea92e318ec35e433b914244e42c3833b28ea35cc2a08d9c92db08348e4407d898e1a742c393ef096a22bc896807c92070f5448148018ce62002352c7590d4917960d285e48f1f0f9c3c7496b87764b72424c51d10911d1e3ac874685af1c9c16b458b879e162a3e8c3c30fa1259e0098a5880830f9c0204919874a2462440c3cf110116c62bc85b092c70ecc66648a38796228a16cc25d05b10bf62fd82fc837309740dc45ff877617fa4b0c3c30cee1cfa03ec48700f9257e1e683cf162d25761e683d1079e2c6248fc01313f123ae2a888ea91631d640db88b091d70e9c07448b1877e16e410685310e7219bc10c8643239121162a983a501d1189e45287b91ae64c44a3a86271b5d20ce1ee883280fb161c13a807d02be22c428847c18b0e1f02419c587227222840e281c301e605b425a92250d0a4f6428d45b9877e083439d44139b1a2f8a208c413082216e23d0c0f309691e7e3d080168ea723ac56545a7877e1b8c39c4489840245420e3c489038d12be0a9863280b3086c02c80550c650ff60258844847354ec48f924c81c7175c0d94037a3760832009c013076e1e7c1f083fd00261e7c11c83b7051219e415a875301c6))) (q (q (ReplayFast.packedGroup 6 0x30444478907154e28343ba8bc7077617646128161030e30a428f8c190dae083e44287b904d9061e0d68775178e17646128907154e28341d3893d0af615440c38c19041e307c00884bd227254742cf88570f6a18e42d1420f866205841dd8f83006219e42b3828b041e2a040c089e6830f0584506857b030e307c008913904da22122ecc907154e0eec44783cf0af614742908963185230647258b730dae228c3dc85d918111dd60d68907154e223c26e8c1f0eea309412780091832147c31a8c288eeb28344478521183202943ba490783ae2832447c3a7079e15ec0d085510e3e16744758851100a1eb489e9501135a1b444478aa710961f0c5e3488f877a05646fc92a305ea30241be836d05362dcca108bc690970eec2bd881d8aa225442ce463980d618e40d841ad835a1e7e0ee8a0c835b0c8c0d68b1718621e7c614851d184a1bf40f48c3327c630223cfcc111162014c2bd8c251866148460c8a0d03ae0294553879f181206340ce813f225e1f5641987aa8f3f075c55380a5184a1534619893d12ba1d44403878d0eea0db45e3806116e51d462bd913928e2168c0e282670be205bc3a8477585d654245b941ad864606b458b877518611e1601f879e8eeb304461487750a9e153460f840318491dd61e7857b0342543ca9c806b02ea30242d381e91866309439094090306131437d903d016a192c01441ad86462c5c618857b09f2014c458893d1822309461983cf0a9a50242ce950f2a72214403587ad141a075c5538845225e4d7c09681ad028e02bc3ad4769875e02f406281b1007e1da23b5c18d0e22145a3a8c03f04451cf630b8a488d9b0efc39e430b8d9a0c2a37fc85110911bf63ac880e8d9f082c84f432383a20c8a363cca50a3e323a191c32303a628d2349c51d15b5109e21392ee8d231bf4514467da27a1eb41d98d0f280a1cbc061813f0cb21e1232dc3bb09bd04be1ed872104fe0ebc2a9819f1aa2060c39a8043109e214442b86870dfa197c3c587ad09b226a409781b08647074419145ef81ba19e4580803088070efc20143718f5a44f41b844278d3211fc16b8355042e109ca1945cd840600c229bc2a90dfd146e3b3940288071b94a1f4323864628321b8c7c313590c8e50c83232a52073c2018677077e0ba41b89227040627aa1cec5530a9e2b5a1bacbf10a422f9a1a2c5530a9a2b6a191c1cf14be54a417483bb12ce27044f58e4b0dae29044288548811b037433c808d00610b560bf87d484a719649b54245848a3b34829825320350ace03f84b4851b007400c819284bf0f1c1ce4245848a091c12f8ed6848b41fc1228f0e840b3bfcaa084511de508061a284b482cf035c795400f801e0d72043c67d0dc2059a01ec0870cee0dd40ee8731007a32aa0fec1fd03cb02443fe410b8cee0cc41008109265e223c349869907f500f601e875103a2021c53280618cee196c051828d1a2900f639881d100c232ac01e8323183a0ba45d040619666018459e408f8106023ca7d403d810e00f43ba86770d7e19041e182b30ab2473404186c70d861a443a0876b0a6e14c40e881d70b9a0b541f9810b0516081406181e4840b52e415b82050a36521c668800d2146125479c45cd8b9a048c44745cd856e0ae41028de1206101860308b1c8ab319dc2b4889b12c21b843f741e5a972156201ec1e529721a4416a80870146075c33b82070fde226c01e80c30ab332ac573881d04ce1564664403d810e19dc05182070fde17340f294b903a21a443a083c3052e0adc15c8733025208141c880f3021217bc8c484d1126e1b3ca58851b290e3b8c858803d20c1146e2c381810a351b3e348884b0d9d079605180870cee081c3f781e5113715a436d89608fdf0d7c1aa945283cb226c09181d103ca12d434287ee83cb079459947ef83ae1a4498888a50f5a1d443f7489b810e028c0e886770d220f0c15b82b9025208141c8838b01e604242f7817f06c2212e37a8dc3169d1fbe64d8c4329322b1a3d7c0a329411a4634887af03ba32ba3d7c747010d0dd606e83748d23021c21b8ced07ea021c3ac876b0a5e4c74348875186463342348c0870eb21a4221bc0dd0d020dd62b6843283cb0fd40438b3d00c21fba043cbf703a21d444888cab1356212c5a780870f5e0ebc0f282e7185507960f283bf0ea250fc36e86e30cea088433586b9120e18f431193131241021e0f287510cea51cc0c68375010e0b9c611408783ca1d440c68375075e1ebc1df8559010e2b3a1bac3bf287e1b7437186750442251c3358906810f063417f833107a2028c9c883750f56021a1bad13906ea10dc6d7822d01e60aa4971803290971ebc5a7884b290e35cc45487bf1135212e3d781e505ce30ac3fd8af08f5f07941df875103e633b23a8c1dd15a91ad6044862905bd0ac645287b912a9086e350884a83cb2fdc63081dd03a232ac10d94b903ca075c158862515ce2d3c67687230ef618d4a4346258cea1d640db81f30f5e0dfc34b87510c421ad210dc1d104350af62b482bc843707940bc83a90ad218946558b4f185633b42c08a5d19a219d410d8979110224840b6823102a22a021b3c1032699086e05182270caa4d8c1388a810c82006410d4259870209620a8c30502a2448a0f2c1dd18c207446558ae306ce52e40eb8ae719b633b44ef81e495c718943ac83671356) (ReplayFast.packedGroup 6 0x4a8c81294290d86000c179c49705e523261de91a49163147c28e8cbe911731fc18a8ce2884b0824212474981420672360c413192d19ee18a8a288c93153442484c525d918264ce8a308b870bac4fe45bb92f62ad223ec1a10b3a213c89c885107ba060ca048daf28ea136432486130dee140c304903d016a11f2285cabb095e1fec54744af95762bac1578ae0890705b428543c98c2644f48a186c1227a1c7c1d98cfb228613643c585e70c9216ea16dcab30a5a2f52060c28f0206120c06780c084f709e413d8229092e0b6c13c803307ae0f2411591ff059213444b6435b87de1d24382835a823717042e1867a822b045408d84ae8f6f3dd44284775889e43ca373c53124fd0d6e164913a84af095c68242db813a4de20cbc69b077a1a5c16d82e10d2a065c373835a8d9f3fe428290e48d2f0e4436782c887f70efc33a943f0ada1b8c36e82210cd61ae431e83fa8a5b0ebc2a981b0895f12bc1eb838e8a3708cc96045139a1e02f44ff44c38f6e144a25cc3b522d90b361df8675287e1b8c36e82210cd60b7c35c862304190a1e2b3847f021204141548a97006508be392858d097107f634b864682d30374296409582d202540ee8a5882d302540b481dd06461764085822f03b2508c00983d90af60a1c4ff89b314020ecc0089139114207140e18d7311920b340b686f5069a07f2195cd8d13310a1e4e084dd14bd08be009810b03b21d8c45881cd891603b453089c1039a27f20fec83f13e507360648d8d1e761eac3d69471050e28a20b4c09503ba073404a942314960e6c0ec89110026161c4e08a610c4e1eb489e8a5f280a343c67d9143027e030c32c86d10866129419c85311b9e3ddc0b4943a839b0254191810a82cf026c4fc410b83ba275204ac10b14b21764191809502ce2d242bd81fd03ae29240e68ae119ce00443eb8ce8839b07f43cd838b15c2339c19581cc83fb292403081cd85d22eba0b3c10b194902560858095199d05563eb8010821705540b385d90af60c8c2c9810b0a9e07340fe851b045e1d9c2618669002224bc17487d70b3e2eec25e8e4b198d19a667889dd05d2157448e8a3f1771130e2a783d90af606845748aeb0e3e06444d686270cb21aec3428d3b1c3205b424687ff098608ea315c3d90c56212c4358cf08c570f644358aea8a3715ec8da851b0c560b9c5ff8bfd153e2414008462b87b215ec44581c50b4603cc0b693b68a37153c3e680a70d3a493c99792310a36108c1738be70b9b12f43d0951c8a370f642bd877483fb0cc41df851b03fa259a28dc053116254a428d85cd05ce0dd22e6c8b1077e0f642bd80a5005e18ac3df88a905ce22ec5ff451b85d215ec2a7859d05ce21443d683d9253603cc4358aa316d6157405187d287ff15ec2ce884f0fae0f8a0e6c51b03ae54a2085c15502ce176404a85cd02160ffc48f896702c20ba45d18203124e028c7238207275619a431e81cc923f23cc2ec43ff8af617641ec891f07fe335a48fc22f0f9a15ec2ec8a4b07b2029c34e924f265e48c43bac88b038a03cc016410b86621dd408588f385ce2fba3bac2e7123d17360eb8a4a8b2f0ecc3ba4167812a17640aa857b02ce165c64a8ac909ba00445ef822f0fae32ca2cbc167066232c41df88b1196628d431387ad03fa2152200c02f0801146e0eb896682cf075c51a41558646176404a851b02ce165c5a089210b9a23cc79a896714f224bc211815516762d5c25e89ce925f0eec4a849079012202c20c89ee91e702541918b3e8b9b24840b38f350b9a2d142908b3b0f53392c2e8c2e915f9173653c828b045e15e45ab422f814e1a7492788f30d761c1411741e585ce2c1a0b3c59716a9042e33b816702161ccc0f280328b2f241c1df83311e6a07f633b810b02ce07f415c451b86462cd2283c7ad227a343c2cb8cfa84a70ecc49740958f5217342ec893714b2279c0eb8507012a11fc65e8ce715c233a40c889dd29ce094c68740958a0e29642c98a4314920eec33c8f8301ba059c39989a912aa10cc04a89f10f36146c29895550d0a174409e4a4985ce2fca521c3d9253621ac07984bb19d1279e52c83bf0d9a50fc37186dd295e00bc1aa8121096924f631d8474926f1ea465248cd919a1af23d4c5cd0bb224dc1b587a906620e6c49e83d90af6222c0e280f30d51277e6708521198d272650283d910d626ae1738bfe911754ec2bd87b922721eb489e884f05ce2ff4a808a9f11162fc249bc5d90b9a0f6447f857b0d5223f40798685038a1efc454931119651ea61988587077a15bc0ac81bb126e03821b5c47f0b0e1c8c1df86cd0cea15b4a579511287e00bc3d480570dba0dac03b80b7006526a61c5837f1f06259a2e6c3230b9a17624aac5ef12cd24dea8386f28b9b24dc52c8b3105d20b9c57c85cd161124de1cd8331126e24f64b3826d0bdd24de79a8b349243075c483c0131391228e2a9854d14e5141e2a88506911f075c52c413182621e2a40ec895113a44e43bf81c3106250123bac57b2a724a6c2ce877510a1108e2638587014a11bc211882b0f6b121c08284b28f3f5464198826d814a1aa42378109020a09b21cdc4ab073618d23bac7ad0c711b5e03587688bb3061c600428b877620720d6c553079e15ec427885122721eb40d6426d883e00ca0d6c5a3038a44bc521935e830f1e7c0d68323162e)) (q (ReplayFast.packedGroup 6 0xd32020c3e7090500164c38005161a001454f800517e20c3415f8a05000a01040e5834104520f3c2bd88fb0af62ffc45d8114868327f40ee8bde839701040028a05153e0c341ca82bf17be08a44fe839517be0f3c1d9869f07de15ec1ba80a5103a1cbc32c81150d721f342c493f103950b7e1d987ad227a4f0c0d84229879e0ecc38f857b03421674a87953910a21eb426c81ad0c7101065fe8005930e08a453c8229000a28144c3804109ba0b7c478835b1aaa2d0c1a088ca85370a6c42843418aea11fc97e42df8452170a020c3af033e08a40028a05130e275c0ee8b3711e22d643908d550b8e21bc1e8884f10a21bd417587ad15fe02f40208299164e0d0c3c5429b8f5a44f416f4229800a28141148ae909d20774564857b0b3a214489e83b10e5e1c7c427913903420f3ca8788eb0b460bac14d80f302da2a3c3c594a906822aea274c9c104530014502857b0b3a214489e87ad075e08a416fc7c30e5d005e2bd859d10a2213c0d09539253613643c5806b002d08a6502800514be142c2bd859d10a21eb4729813f075e213c89c83cf2a1e168c17580f302da08a416f8c87293e52a45de42df887633c2114c3ef0d3e13a4963836705be0e441c1899f10fa248411492e70d8a0824329450b83ba32c2274c2ff2a724a6c0b680f3112e4b1c1c1950a86b7214489e83b10e5e1eb43e14005930e001453c8005130e2d540028987168a137429089d503ba0d6c2908593166a2d5c59d87670af20f4447d87450d0a0bac212c6bd0c8a2bf21add523167e2cec052835a800b23c4002857b140a164c47c869313822ba40ee876715920ec4575842505d6142a212d3730e5e196435f86bb0c8a1a144948a8e86b71f342c492d70e0a248c10b81cb8b124b5c0e5869f06b504c6350847f11650016478800514be07746588cdf079e0ebc28e852119e2339c66280a5122604c466a80c913960ddc6434131814a0cc40608131033a06340c58181190e0aa41b68425177104c609f912f0b621eaa002c8f10af6164c26e800502621d9c19484e9079e0de489c88a1038a03cc28989df131a527c63e4513814a04a40618cf90cb21aeca038ce089d3324c3cf93b482630774529400589ba23c41d7857b03420c3428e852111f6094c4b18005065213a41e783790b460fe40e2806b05d604c440e80a501462e62274ccb32a324ed464a8d731b5e029419886f501e64e1c1548128800b07741f089e1000a54945308a4b0ba602a43228331262236bc9a982290d0a03cc4cb41ed8af6258c129871f075e06841e783790b460fe40e2806b026203cc44e92c70efe09f43c581ed06821da21adceb10d7218fc1ad44b38b0e12ca098c71f075e450c67d86d3053604c225cc879196512864f894288907089c4f243958ebe12e214ec2ff0082120c6b44115853a2fca032c065000a1c8c1df8293072a0564319926107120e449e783fd02290e5600283bf130e50448da42f59aa2212454e429385fe1282002c00505260312002ca5f00ca0bd40b08293000a296451a83b528de0e5493c86d1130e27f44ea857b0662242c0868895113a20142cf82d38c6a0b4c2c389050b7e2912002c9fd05ea001428f8a5f1382290426e824f14950bd6002806513c20bd4a9244738aa2154c55042f586620b4e2c380a10c9a0d242cc86f301d90a7628e8bf0800b0a4c00280c583b228d2002c29300ca261c186890b053a134c0b082f50af6167442887ad08e60ed4a3782ff05a6235c4ff89c31456144c29683d5018a031ca9c929b02de0014a1742d3861a05841da946f05fe242c2bd859d10a244f426982d3121626cc4f988b907aa165a239c90b0af61674428913d0f5a26ec51b860909d2450a17ac1611216275c4d889c7139a13741da89d128de0e5417a88511aa215ca17ad13d0cfa1b44239429d92160a4c03282bf146a0ed42e1857b1382167442888570f5a144c14e88d713fe295429680c7028604fca3782ff14560f54a9c822325350a764e0890b0f5a144c89e81a10e3e0ecc6b88cfb05ea0bfc4fe829d10060f5451445c3930e27522b9c63514b10b4e169810c89d7261c58644e98da219f2250c19328dd11ce8a1810d14cd102e17589ea8653261c8da42d38da249e2149c5c313d5095e6368c750a9a13a42b941fb82ea22020a6c51d17510206950862308e901960fd8593130e2324a0881e302b2164c4c388c903f650440f180650c660e3c181802f1b8e4c0c194821904ae1752032c1fb0b26261c464806502b250440f1406583f6164c4c388c9033a05b4032808100a600bc8b686cd03c613ac14986331b8e4c0c1c786e30dba08641c4839104420b743118bc108e62e0c57b89e30815020604080658e46232417f92f912a20194930814d03c5092eaaa95230a3a4f8c63e41fb8942164c4c381e302b20674478876705a6214c0c589eb0d42161c12581fb2541095e311825683f7188c97781fb0d6d214e2c9898703c605640ce82d301032324146945507120c0404042d385a612862c98987119224da169c2ff07ce164c4c388c911e2214c0f181591bf2515ca14945509421ba4a85933d1306532c6a582d30b2625563b386ba83270bfc97c895113e10206146819328aa541c04092c292435154490833692a306a44d24937805e45b2490d49300324a8248fc3e705fe225c97c923d0466) (q (ReplayFast.packedGroup 6 0x3dac6a8884f1d8a2982002c3d909f20454a9c817513e5000e00189870236075c53c810300a6042c1d28553000a000c4c380e116aa2d2426e8b3f020e0a6c6a840e18206014c0018005130e2d5426e839b167d014e08d810b07ea000c002898703d2014c5868b250796038420195170f8a2cfa085c003130e042a0a5c50710a1046e00185c2820f147c5aa824f1675040e00184ea81df03bc4bb40eb8fa64d7a072c0a326c1000e398800280cb225444e91390efe0192070c03701461c8c1df880f28e61bf46b586af0d6619bc38b838906ce09ea069c24f192903160e281c300d604b40a5879d0c2e254c0ba8964818315441e7857b06f201043a740658386010689c871f034207143b98638806f0bfc113865525f253b40198103051e27a2001c041000a058403280370006030452c80c501a603842a88a5e81c30f3c2bd859d0a3e27f452f80e103861ee489e950125fe1b445258e63148103860b694b70725034e06283cf006e030452c800502c2019400183bd008215ec4278851227244f474081c501e61a6c06992c70e2e2b4c0cb83891bf21b44a808a2a818b031401b40c1800a00dc6c1816100ca000c2638e0524a2030402b80eb24660a3c34d92c72962494a01bc9870b2621344c3859303c601040728a5900ca0e5401b85510aa62bb43fd93e3157900de1ca83e1076a01040728a5913fa01942bd800502c200dc44a8a5f021a0ec4368872f27560cdc4cf865904160c0c11086b904d60b7201bc1612272038401b8e81191103964c3859303c6010474a83b5000a131c07289fd00ca15ec0b0859f02360ec40838895021a1cbc368865927560cdc27992cf04160c0c8d082211d55046e0208a5e820f0ed48b68331000a1a84017854705a503964fe80650af6213c4289139227a039452c8e81006e31c40328041000a05841ca80e1020e0194020800502c20ed41ca80e114c60434368897f1459039642789fd00ca01040028161130e164c0f1839501c20394083c55114c5039600284c710a244f44278065008205841ca80e114c64bfc08686d1259e293a070c3e1076a228489c918f0ba608ac069403785fe0f9c113865525f20d74a76803302da0a3c99481c080070ef401b80032049034e34b86df133d010600286e502c2019419e8d6b2756267c1c483030602082c02040898a3e2b42020c2210edd00fe5938b59062a2d2a01bc3bd05fe19544a892f902c600ca002c00503ae170c00281d700ca00dc2a8854d105e0fec66f403791e200dc0028a59007e01041e7857b02b20ef4044859d2a72213c0b688a1123e19ec5164041879e05d4a929538807f001403281d9006e29642bd93b50b3a213c89c88371d0223c49da82570ff60a746504037806e1534529403780ca001401b80c113c219142d680a901c2415a01bc065007e034c1e7857b000a1674a87953901e600dc428913d00ca01041d186a111e24144072899b144500de0b68159006d039621d8a6081c30824a5e40d3818a001201bc69b01a61a841cf802f006e0ff40ff40d38ae24c0c33285b881830cc40ac83bd267a15bc0dd80d301c2060406040898112261c0328a590ff6092a060c0970339022600281d714c100fe00281d713f9001606084eb018200fc54f811506ea00141bd819317be2f644fe83cf074a0294489836d16ce1a84114403f8182001454f83bf011215ec2a9859d10a21eb4427913906f60efc01f8bdf0b4644bc072816d027e13a45ec403f8af6154c2ce88510f5a213c89c837b09f22f7ca8785a3225e4d7c072806b025a00fc057817b0f4a24d42da40e5874a10ec5ff40c1818203944c38a7881cb261c06088a3000a0a4c07289870526548c19887df0326162c4ea8107167e2d5c6c685790f56228445d4107877e19d408d856d287e0b3436e810704420aa433586b9094e252c10640e5930e23c4072832883270efc391819325461b7417f9429204a4be41f3818d128e0bca194cb57103e21443d68d8d167d03964c388f1077e1c8c33a811b287e1b74110866b041a0dac5a6859d0652214417f92f90326254481282330f5a039405e91ab01861292194c37b0b1621141fd951685270dec59a410b82162cd2060c0c10e622702114c02f289503060608229000a0efc0448ce1052631f43fd82eb17510a4e11480c1000a0efc044832919c1022634f8759121e256c04440c18452001415f8483035a14742908329018232043fd82eb175d030628583bf0e4603040c6870903260a4c0ce40c1866215ec63b80c1068231ea285c0650ff628a2194c721079e0ebc2a9837b03420afc0e587ab100e02f46c6893301860a641b683290a1603cc6e18daf0686511a285c129059a028c5d141ad8e420f3c1d785530af606842ce885109b206b2241c3bf09061474285955513be298419880a501820bacaa28bba8a171d643ef808912e21f1a241c5530af60efc2ce950f10a203cc3d68d8d06b6120a274c2ff07ce4a8c44b851b06b9120e1668cd686b71a7c3ac86b5121d0d063ea8d8c845308a4002837b130e164c1a09519276a078c198837b0af603043ea8854818319d416680c1020e14dc019434187ba154c1bd857b0b3a4a6c42880f30f5a0b3442a4229800a08a41bd8cb28453154c2bd83bf03e61f7c1ca93b50b3a21443d68d8d192907ae9db8ae48397154c1e7875103d6) (ReplayFast.packedGroup 6 0x2044a56859115ba23a44629007032a490476f84b681e3074c08681cf034a12ac086856700920fc42c881a5000651a42f2822f05ae132c07883c710221c9425d816320561c3410b40f1809203c408641638b9653aca15411188520442078c67501e10126086816303a2012452c416383a607440e18163146a28a4966932a8387261c19141c1905228b20d3cac9032f041c55d419387521c841e8926b09ad058e5308107146904be28f8a40822b3fec88684ff21dd04360e7810d03a2294a086c1d103a628d40e8932b1ab207440018a59109221443d6810d03a620e2086c1d114b2212442887ad021a0c8ca4c8e90821b074452c884910a244f43d6810d000620544db855726fa270a086c11503a604340e88a0902c627ea08acd59022a04340e881d3146504560e88a59022a04340e88a0905ce27ea08ac10d03a2000c52b8a17020e4b34512410d83a2043409781930af2065ca4c87ab0f5a22844288849022a29640e988bb07b630420cbc1d3000628520c9c1d3147104be08681d1025e0c8ca4c87ab0f5a2284428884914b2064c1e885791175064e1fa83e2825f04340e892cd025e04520c3c3d10e420e940cf884f10a2215c45087ad0f022bbc0d9886106862ab2097c0031092213c42888a10f5a52640978315142504bea4c8a1c821b074408681d31375043608681d11d2104360e8810d022b356452c410d83a607440018849109e215c4508781259a0454086811b959a0c54559411595620c54554410d905226e2083c3150f6620a2081c369157503de17382e914fd038614380d3834e132c11740c590a21eb41738b04808332d49f18c72802f010c32f847c800b0f64a9c8171253603d439080170e69000e002830d00060c8c0c3804113aa07741738b3480830c340708005818a010474a800480830c340018103030e075c08d4005861a000c04a8041020603140c3800509f203dc08382e715921b1c26e80d2820f0b9c65840f7861a000c04a80410a3e03140c383d9000a05842698577153e2ff40978be70da227f473184f3014a2fbc210801122721f5c740802f17fe0b445ec4041820603141868003030e01042a880f703ae27fc1738a3681ef010408180c5061a000c0c388f505ce11ca020c103018a0c34001818707b2001404a85770b3a54e44288175227a01041de81d701ee0b9c51b8a1f106a043207bc9f313ea27fc4d0897e80830c3400180950aee167442887ad030e0f64a9c8171109e4a6c07b80f50206031400284d3020e0b9c56485d70082394c05e896f0f09041e1ec830d153e175c02081b1036624e43c2410383ba0314002830d03b2000c04a81031d2a147c1da818707b205842698577022a25fc368812f020e2702097cbfd153e0ecc0329142822b076474a851f13fa041c55d93e312e5041e1ec84d30aee0ebc52f8a4100ca1cbc26e86590a7e292a081c1d902060774485410383ba0c340018095030e0f64a9c816d076a00140ec80c509a613e4081897f107e173c31494232581040e1ec953902ea28ac08188c10b2d03161868003030e001404a8115025e075c08380c503260b9c0f484f90d8e31c438d8b751d01064e1868003012a00140f48bd927c61bf45ff4107861a04bc0eb81150006061c2a98ac9018f0b9c54f40c5861a001409781d7022a07a4001818707b2134c04a857709f24a6c2ce953901ea213c428817522721eb408382e715660b6c05e80c70189041e002812f03ae07a40838a94825f045418680030236061a08ac637000b0c340018005025e075c08a818703260b9c5644193800a04bc0eb8a9e82c70b9c519412f861a000c0c38115023727f41738a34822b0774002810b83b22702081c3d92a7205d44dc4005861a000c1918005030e040c173816316690016002830d0006025427c8187022a042c17381dd2769042e08a830d0006061c08583d9000a154c04a953902ea0b9c0ee8c710236269c659411b85ce04bc658411582160c34001818707b2154c04a84f9022a54e40ba816317b2269c08a81ab13922f7a085c30d0006061c04a84f90216046c0b182e72769058e0ee80048237046c19f810b075e0c34001818704fe0f6400285530356025494d8d512a7203d442881710f5a02f417380c3018e07742d381630e42502400bc6f7002d058ea5786c08237042c002830d000602540c3811b0a3a07741738c9c8237042c1868003030e0f640028553012a13e494d8d512a7203cc42881750f5a363417381dd18d612ec12b410b861a000c0c383d9000a154c0d5809509f2045417a929b10a203cc3d681070b4e07745ef935f10d60ba406181290146268a083c30d000602540c383d90aa654e40ba8bd8800b0c340018323000a2752081c30d01c3000c1918b0c800b00142a9830d0006025427c818707b2038417f89fd2a4a3544a9c885102da1eb472982e7027e28d41da894e81c30f642a984f92a4a014ea9c81751451001618680030646275400285a70aa60c34001809509f2061c029952507fd014e1868003012a00142d382ff07be014a002c3bf03560c34001809509f20c8c00295231aa2213c42888a10f5a26544ec81f3243d00162a9830d0006025427c818707b2001407095252a7205d41738a1e81c31d8c4889423061a000c0c383d90aa606ac04a84f90646092c0e6953902ea288a029c4f90b26))))) (q (q (q (ReplayFast.packedGroup 6 0x50e25e80bfaa3a0b2c05f40c591e6307a012c97d009203040128163018a3cd42ec8b1916062c442bc84bd028503160128a6f14ce29a453e84bd018a273a0b1c04903ca2c4a0a1c59f10a2215c3c087ad26be44bc0cf8d8d03262d0a060c4bb000a25f40e48143018203de052841b08dd03061cd83a50aa601244ae856702c626ac4ee886b26be030ca5784330016196406082e717ea064439740c193ba15ec28f810d01820b9c1b78b6081830e94269800318a2030407b4163873601244ae8c331852154c60c851f03061a1425a414392fa031a09ac5490a022bbc66340418082093c28f8c9127c631a208ec189033904361d288810a021dea07bcbd3049e2f2a012c5530a9e29c2002c003004a040c00280f715862f6c08681630f5644e4450914f194221e4a3a8d730a023262086d1010d52326207bc005004a040c001851d021a047407b87ab0e62453c25c8c0d0fae32a208ec47f09663292086c0251591001601281030af623b4001859d10a21eb489e8005187e2b0c5ed83ab0e02058c061800b171a08540fc87c30e5e413c33a8c9e800b0094081857b11da167442887ad109e000c00280f715820434552914f0fae104a086c025000a000c081857b11da167442887ad01ee2b0489e8753109e228489c810d08260f74a3a9311281205b434286f525e62b14a4f811a800b0094081857b11da167442887ad109e22840d08003159252645e4852d075e02f40a180c3000a176413f83d9097652bc4718c4726221cd41a683c8800b000c01281030af623b42ce88510f5a213c024800512ea3122081c049166903de0b1817c819f44e4450808591b251d2012c1c9004a021405980cf17e203c61d28553079e15eca4c81490f561eb44ee85f12272072c428836f0b46071442482f100d607343f140cf97e25264a6187ad10122144414884917fe2f645f988ef17f902ce0018bd0810b009404280cf016603c41738c2501ee332c4e58c7c81fb168c0e280fd0e8503c60818ce1021a337c26e8cca8167036406780f10166040e1738c2481ef0b9c07b40b3874a154c05987ab03660bac061800b175102ce1d283cf0af644e445085a30e8614041e7857b227207142d182bf016503f628080b281ef0e9441481cb100d03c606784bb19c103661d28553079e15ec0d08003108a54e42ce816d109e21443d681b1036604fc1888319053206743c580a30426372a067c3a5079e15eca4c94c30f561eb489c880910a20b9c17585a3038a20a442480b3019e30cc60480d91851033e0678bbb0f62322206cc8ef1861033e0868ce7055e321a042c0250aa60f3c00180f1019e25140428c550aba137417387ab18b617640868c5d0ea2272c61b40cf8006033c290851d01ee03f417385530af6167c2ec80d91b1a03244e587ad06ee189c61c40d9874a154c62580d9014a1eac4fb40f78386000c07b8c6481e300940018c5905ce000c067851d0a42122c1d285530af6176407b80f101fa167c06c87ab0366030c1758129014602945bd40d9874a44e40e580d881fb1c841d28553079e15ec0d0884f10a2061c89c87730f5a168c36b81c481ef154c0f6810d18c503c60018c64819f0e942a983cf0af654e42ce82e7035a0bac0b688510bb21eb489e81b10f8604fc397819d01462e040868b7e804b2a7c0128ada809b0da40fd402585ce07bc1d180252272201c427893305d620a44248aa703de033c026818d020500960f785a302da0094403884f05d620a44248aa7019f4edc026ca8b0f622ae2012caa70fe6168c0b6857b079e07140f783a3004a013442480b303d61a7c25782f706d216341a940b3914201ac0d087210e8a1d0c30980b30f16033c1a682fb0e0502ce1408283005101362d1816d0746214442b913d0f0224cc1758829023a0134a548102804b2a7c1a28adb0af600942cf859d03de122c1e788490a4212fc4168877110e02cc403889505ce20a42ab80f115d603643df88a90e8a1d0c30985b681b30f3c2bd85a303d20712059c57b004a1674290848b0b3e12fc41687a3109207bc1d183cf2272168c0e2816d00d602cc13f80cf097607aa067c1a10e420d343c582f902f502ce035848b097e20b443b8795074607a407e80cf01660d343464025909e44e42d182e702da0092067c8a126222a9c575810d15d21b5448d84ae804b07bc001884f10ae03dc3c082eb105201340518aeb0252067406780d9004a00cc09a8aa727062aea0f7c003155d07a603584bf105a07363ca87a3141507260248b0d05ce25f458b41c385ce17620d2c16317b605f6a4c8bc882c736342968c93029230f208ec11d018f031c553411d821a16eca548a8e821b4b1c1c1835a81ef214442b913d0f0220a417380f10aae2b6a078cabb154e1e5c5744005914244e44768003163630fc5558bc912864c446d794750a5a02f41d78685025a051c111905104fe31041a68004809b2a4c07b81ef150901260e981cf00921a74a5680f103a2043400180ed078e070c0e493eb07e220440e481190226057ca56804d0e920c3c0be81510612401c38c92411dbe2402026c3f1102204740e481190226057c34e94ad0b221c940d2816302a20c3c85484b1039a15040264163a00e058c920801d29f1073634e88110e4a00740b1870d0e0e42a4258912d0106150421584f50c06017a0e1c69d07e2) (ReplayFast.packedGroup 6 0x1c7c1e7857b03420e84a8e859f0586214442b87db227a1e049d983131265054628e864882770f9c9904041917a0102069c56701a504d61e78134821704243544005852e001204ac30d0129039e09d830a819b033439940e3879a21aa02cc3d306a101061c88356802f0544002c163000a01640858a5f09ba292a002c0590082042c1d7855301c6005c00281d9000624440738671049e05f409f804d03621eaca11839b14b2033c678417d9cc6518426486ea82c7005c00280e30ec6098a00bc05914820104085805901c600140be942309ba15ec1d785531496298400b816282fb01640c3817d14bd061e02c8a5f0216016400280e303b2000c1dc8763122215a498480ed143227ac89889da82fb0014071800307721d8c48885690e764c6436d82190c7a1de417e86bc82170164085800482f33b7409c416387362962071c0e302a301644fe4103875603aa07cc0f32759038e02c8a53000a0764071800300b203e450c8557113a1dfc46e40f9943621744e140e3800a076402080590206001448880f90a3a296452589c1036a1eaca1180e281f3040c1d480f88083016402041038006286207cc9c101d715340a4804c81c345ac3be8a7a81bf45ac4c88a74818f031c1518d66818f1864827405983ba0012026c57b0f6e167200ad18f0f31001600280151469012664e840f191d001600a89fd00b2000c02680e10a9e005402480051432031c404913d25fe297a002c04d000a231c02480e10a9e016402680150006286406380e3100d031e1758829265627ac514818d1d9603ac7e286d8804b15e4012404d800a223c070854f0746001400185770092075c50c804d01be04bca9480c681c3016400a8a4a81bf0f3c2bd950f2a72167407982eb02da215c3c080ea818f28a45068ecb081500a639083cf03422124262851d109e209c435950f0306171ca9c847908f601ac3098028818b15dc51b8a2f0aa2147c2ce40bd8c961a2c3f5887a80b3005451a8059002a27f202cc0050346031c25580c700b201242bd8015000a296405e80c50c4a297a063c0590092005400280bd11fe54942bd859d03ea0fb205ec3cf0af6213c42b91390f02168c0e2816d01e60bac075405980920054002800300b2068c05e84ab0af622340708894817b15ec52c80c7017a031606f88ca80b300140d1805909560312075c003143227ac41480ea818b0164024857b002a001452c80bd14c2037c175859d03e203149f183cf0af6168c0e2816d01e603ae51494a9265502f605e884e818b1efc454867b018a4caa06fc4f7025d01660248015000a031c06f805881c715ec070c83314c1037e427833b14c101662bd82eb14a6000c3478a5f13c227ac02c80a92909031e52c80c7017b0b9c05e40c7909e212452940bd9142298433d949f141902ce203884880930054020c04913a900961e880e8802b075c002c0eb008202cc00280f3021e040c2bd8015004a2da45df87b926c9005606f800501e602cc0638041021e040c05e857b0ad200540bc81b70eb21d5c5ef924f01f205f43108b0f0d8d037e081800501e6031c02080b3196636bc3dc87ad192a36345ef40bd8af6000c0d287ab227207141ec8c10808301248da80c70aa602cc00280f3021e040c2bd80bd0ace0e6c14380e101ee034c09a81c525361ee40208507194d02f62bd810f0aa603cc00180bd19661c7411c815101be058c6588c0b0e5a0f648d440bd81e6000c05e823901c502f607980bc820702cc081417d8aa64a6c2ce83d510a2553c63540e38aa6067c001872107ba36bc94d87b922721eb489e80e302fa52645ed8c9f062e5114397417d987e0b7c62340bd8ada19d42a983dd1b5e370c94d87b90dea4ed45ef87ad017a030c96484a682c75264a6187ab182644e49b241518af630fc62385d904a64d92070c56d01c21c8c31a80f3021e03f409a86c7253504d61ee83d9182903f60828109050e057c20d84cb22fd03ae02491b4818f2b24059c0490b26078c06383a50aa6067c00280f3000603f42bd83cf2a3a07143dc91390f7e1eb440388a9225e1e34059810f01d604d43aa949910520c445e38bfd17e22f640bc8bff0e424c4416287da826b2f342ec84bd05d22f2c5ae80a508ed03ae3d68d8d05ce307a059c57b01e60f3c0e287b90f5a44bc09f9139100e541c3df810f01d602cc3aa949910522ff45f88bd901ee0af2075c5530f5a4d7c06183cf074a1e34897819f000603ac17382990f860a7c2ec831106fa04d433a8c30826b12946d88dd481fb03f4087800481ef05fc0a840eb8aa60dc2063c049236a001408780c681b32af42ab8ab6818b4c4434287e8800b01242c9800503c503061278a40800b453c0024025959232c426e8c94800b0094002897d02062b246598c9517be36343d59139114236bc98882cb18210016024802516720014060839b17be03dc2a986c70b3a21443d68507017a030ca578cb08183009456440178e42147c00b4025a29e25f40608025014a03f4062854f018e036417380eb17fd036606c8bc681d7277407540fd80925532012c97d01820094062816301fa26ac173854f13ba4d7c061800b017e12f41748b6081fb2f1c6198d8d0f561eb489c88a110a2189c2d1881f026a30a206cc5d9074a15ec024895d1b1a03643d59139114203f46194163954e0b9c2a78aa31532)) (q (ReplayFast.packedGroup 6 0x23c04a8e4b0c560ba40a6408f874a154c6328c63017e27740c893bb26bd01360168047014a022405383d9074a005c211804d011e19a40b08f31041d023e2bd8c6518c6317c0678010805315ec2a9840100c2319462c80e3017e2774014935f225e317c24784d526a2189a002c02d008e02940448017014e0f6448b857b0aa601941b78369000a1d1c34e808b190e2e2467d8645281500161868047002e164c047802d008e02940448017014e0f6448b836906de03342c9800500c203a43b380af19ae2e8ca25868501b500160168047014a022400b80a707b2245c1b7800502662eea002c02d008e02940448017014e0f6448b836f000a03c45d481338c8a081ca5f905681d300b402380a50112005c05383d9122e0da41b785530af601941d280cd033e108c030804d015e1c7c0b1949119f600443dc848d0562168c41384fb19d102be5dc8c870c8a03dc13c94bf11cd029e05381dd1821029e00b85d9008e03340168089014a00141e7891706de0da45b98c090c8a022c13c94bf186608b4078803301ee3092044c1dd03a22c5c0448017008e07443d48b348113074458b8b35079a050c044802d074a005c02381d10aa61d1c0458b55164a0234112882906d22d14404826700fa05a489e8b49167e4eec2d24089802e050c02381d1162e164c044808f886e1d9c0244089805a005c02381d1166a2d5c2bc8089019a02940538061011e548c06b812303024eda053cb57166a164c3b38b5501b61a141748424811f018433b82b723e611ba046c3ab10a23ad442b4089879a00b41d58553033e1674074884f10a21eb43a5831103120222026c553009a20c4a9c408b8d3a163413b8399144e1ae431f834e80cb225444e91390efe07143f38700803b00740be40618cee15a444d89610dc20d7c1aa9418809324ac0464047802e012496a80610af600b402380490aa6005c0ee8c19191e0f641d28747198a023c627809510961474458806502c2539c8a186590da2345478d84f31dbe468404591ae811f011c00b8049005a1d1c66281dd191e0e941ec857b061a058c2c6869d032632ec20c87b910120ba40e28933173203cc047932480c3011c0e88b3a808f012400b92d503ba01240168017008e02540e885770a3e15244278851227201840538e811e62269c64340a785162d52023c049002e00b42a980471822074459a83d90d3a064c64a84bd0f421e0a023c049002e00b42a98133008e1a740c985cd18ad023e306808e808f012409980a7079e15ec01683a5002e154c0028155034a4ef402381ad10520da4404880b1102099ca8a89170f5a2014035816f015e028c3a5859f011a051425e898b0e7906b66438163032612f463d4047879e15ec0168553002e3024618836911a60bbc48b859f0146011c22b84630fe242320d2c04902aa147c00b8c2919ce058c25e8193199d05561e7857b005a0e9400b85532a1e1674074858d0d3a03cc469836f06d218345dc8c87011f028c1038399011d04ce02480a70266050e0e88b1e8267005c024802d0aa6050c28f852102aa06940e88b55164a2d1448d82ef1052131c36888090f5a1a8c3a58567027e04ca0d2c1d1169105560e88b490b922d120a1c049005a005c0a181d116aa2c94414890703262cfa0a1c02d03a2257c5aa94c3168a17245a485770a92219c475406180c206b2053c747002d00562bc8553002902260e88b5680931cc40ee8049198e01240e88089005a005c2bc8193167630646628155197502260248cc70092074400b802d1676306464782e9173227740308559225e313c0a48cbe80931cc40ee80170326074401685530092050c0448b5719e2335c632857b014d02262ec8579011206dc0da40898af22d54044828b163d050e024801703260744016814316ae32cc6198cf119ae12f40b141438b261d9c2bc8143026a069460881b5992a055465841a58aa6069434286bb0cb206d425e8cd5183e0644a7341b58af2154c05f859f11a630c20d2c55301b6386425e8cd4828715e42a98b3f097a167c42888570f02050a024c0170326074433b81a50bb201240da8c6500c20ba45dd41b5805a06dc0da4049988a325404a9473097a22c40d78049218906de2ec8553017e038c25e851f012a315a0dac5d9002e2cd458f80610ba1069600b819303a200b40d28b57196630cc66b857b097a166c67082e90ab22eea0d2c01703a2064c01685530af2069409a81b510a2189c2cf8549097a333a0dac721005a0eac00b86770786064c2a9819f0f5a1c043a580c305720adc13e91a10fb60c440da8c95097a26020dac579005a0eac18680170b264e2448b8685008e264a0d2c579166a2c5c59f84bd0b362d14174855915f9050e59a873716a9029e25e892f0b3d022628f8095163d00b60eb81dd159200b40529509002e050c96a8237154d00b60a1869d002e1d1c96a8193034a2a9c01680890f36029c3c983eb249e33dc25a408995d206dc557402d954e0f3c56c869d040206d40538095005a022440b41b595d206d40dbc32d02c506b61e186770eb21ce435f86bb0bea07f20a1c1dd15921cc40a180a5035906d61748a82835b2a9c1749509151d050e575801703260e7439881a5002e064c5688ad702862a9a0d2c1d114f1064e33c8b530bdd06261ed87210ec9061e066896a82fb133c41541638aa2) (q (ReplayFast.packedGroup 6 0x29c002801712ce014c0448322814f1cac002801712ce26ec0608507049e2144062408f8132014c1918029011e1cac1ed8005002e259c013859313821d9c06d808d0d0a207c174812f289627aa047c029011e02641ed8005002e259c2bc8053137628c400888a10e860c5437a8a1f07d22b740c280f70232044c1b0830f02be0e041c8819d228e3ab2047c005002e259c029832301660eb404c83db0af2023c52389bd020e00440cf88ab144a06243a183e9030a2a6a014c005002e259c04c80530646242c0538a35020e15e44e08a5f145219dc44d83c30ad22b7407b873f061e1b841af8029103e04bc31d951a8053067c1d083db109e214442b87ad0f021d2c01483f8814f001400b80a712cd023e002808e815f009c002872b0fe902660028102812b009c52b89c500bb0174a4c408b83a6014a042c1cf00a70014029406180c229b432d8b2080c32c6c0598b2e80a727545068053011601840818a5f1216005c4b384d31382233c04a8a4b0296021204ac3b30e420f642bd81a1002244e445080cf28ea36bc3a287431aa2010c2cb817301ea1a2434386f710a2197407885bc8117018402980950116249400b83c10ad6056c0dd80d112ce15ec0138a1127c6280c07b8777023a193403d8a0708aa147c3cc409580b2005c0ec805300c21be41e0804d01a2056c526810327c628d451480bf01ee3f143bb864d023901860308a0c80fb198c00b4061802e018402989670cc61184081857b1216270450c8a3501c604342ac80ae80c328340298103078a005c045804d010e226c075801712ce4f8c0ec8a29146a0d7c07b80e30eee04bc04c893c80a70184029807d0bb2282450794c3136901f6029806100fa281400b80e912cd01f62bd80270fea295c4e28a6300060eec04a825310923a0442884df14590186029804114b2018408881d900f904462ec8a090166283a03ec04107da54940718a3480c3010452c83ed004e295c5088a63002e02cc424851d07b20f0450e88512a72056489e8175145a076495189a11471014e2c98053122201840f1406b804e154c2a68ade80c301f4029c01712ce014c03580610bb101ae00b8967057601ac074c3d91ed2218c94d406b87b2005c33b83c312ce009c52b89c50a3a03a4a9c8a1d02ea28b417189ed05d228e43b1904680a7010452c8571002e10144b086d10206009c09a8041266e549494d95392812060c5068a4b14a6233c03581710df61bdc34380f500a5040e0138a6081e31eb41d5874b09b20502030ca0901d226d2029c41102a1009e01380f100060eec002801300a6143c191405381e223c407880032846164c0028f11000a2754081806100a60e9c2a880270bb20f3407880050006259c2bb8a2902ea54e4440812f06da392c4f54053804e176403083cd0206001452f89d501e2000c002801312ce164c37e80eb1ed6014a081c9a701e300140138a1881d7153c52540e98a3a040a060ca37016628ca057c36f13d5029e529805d11c1023e5648c9d002e52644b3805d8f5a1bfa013c05d295a009a02ec005002e009c3e7805c81171be400b407d9026005a02ed423236901060098016805f20e45194027802e0014009807d005e0f0401381a307de0102017c07d000a01840178017051201740098a590aee292c4e0801122724b1c0798ea523062752017c06100fa017400280170026296405983ad0aa22704529802f13aa16440428851011a1eb489e83cb0e9606cc397872d145204fc06186590da2061407b8111095102162bb8551010900be059802e80fb01f40e78061000a023c02e8017002629642bb85511496270450683cd011a16742cf812f0832022c40488291451023e030805d000a005c0098a59011302cc2bb85511382283452983cd011a02162ce824f025d01f6030805d000a005c0098a59016601f4529856b02b60c34a1180050166294c38f859313aa28340238a29271a0fac4088541047a4afa03ec06100ba001400b801314b201f402e80170026296438f89d5141a058c0238fc5011628a203ec0b313aa2704017c8cf14a600bc0604061a846001451a405d800a297a020d1fb0d5601048b3405992ce005a026c56b29f901261d5830d03ee1fc452883210e95011e740817503420e841b482f700b1007600e826c805f0f3c2a9851f0a92234c2cb402d90a2215c04687ad0f0252644148c7e80530c440c440058e62077400b8047011215ec01680a5000a00a46228095080200bc658804d19661a740459403009231c2026c0171e6222943dc8851010a3542014c005002e011c044857b005a00a43a3808b196231c4a618c9d00fa05a46528049992a263c7404029800a005c0538047011215ec0168cb30052018465887d702d2004464a4029875632740759499276a0cec3d54005802e022405383d9008e02940168917000a00a43a3869d0116013461d804906da315c5be86451ebd013634e83d90af6154c00b8e4b005e080435d82490cb22ee440e94e68093022405383d90af600b46318c3b002244e42d181c51d0205b407993b718bd00a6002802d002e029c02380cd011206f405285530b2600a40268679006203740b4843708661fdc3fe81290ece14c402e803301e60124a72882b2a1e02540bf824a809b005c62b8e4b05d22e8a014c017014e011c0168089014a154c0d58029009a) (ReplayFast.packedGroup 6 0x14e2be8721033e157c1bc84dd22722284a3a8daf1ae64c4437d8503104e02d405e40478006011c0ef8ae700061a940018ce500a600f46758c6100aa334417389751855015600183cf033e363415382e70f5609f461592c722723472029c00319da15f401e87670d4a000c1e8803d19d60154630404d89ba0b9c618404780060184001805d00b201340ef8ae717ee33b400186a5000633ac1e7804718561a7c96580f31d521ee489c88070ea9011e0018ceb0e3e011c641800307d633ac408869d04ee1c1c38686b906be17e440093670082014a02ec00300b901860ef8ce480bb077c630405980061d0402681df0ece00845738ceb0d4a000c672857d07a2015645593110d0a157c35d865900ce33ec02080a300c9014e404878c809b000c0ef803c808716241f792d705ba0a44321402f800600ba020c00310d100fe0018cc2806b0acc8c4402f8f0e1bb4859402d800630aa014c5850a95009e0018bf6804b000c67540218006318200bc69114c1005600194888027076c008c00314b5001665580038052004400193c100220014001802900420102008c0051432001400880250052005c00a810314be52740e989d4802300540128593004e1d9c0098029002e040c2d78053002e15dc0148a4b14be004406793c113a900960458005004a026451a8053020e28a2012c0050026014c00b83c300523da42b48961113602143708220802b01344e04013800a009400a8029004e005c0298013051200bc6a8884f114200d402183e1005a463c01f404380a600bc6a8884f114200d418a8851008652444378a1e8087014c0178d51109e228401a8315190d00d601780531aa2213c4509139002e004c0138035005a322c740803e806b00bc0298d5110ae1e0401381c1147100be02985770052005c144804d006a010c1f0802f0aa2167442788a1231e0c540e98a6a808700d40298577009a010c2a8859d109e228418a8aba80872b2c0838abc806b014c2bb804d004e2afc57685510b3a213c42b91390f023a04414916a805b00a44b383b709c2354200ac09500520f9c012801700a60a241db81d3005a35444289161006a00544eb4035804e298a016c02903a6014c2bb804d005a00bc2a8859d109e527c53c402f809a270a016c04d004e2baa012c02500fa00b401a8029002e014c0218553005d010e029804d034d00d601a8017004a198c00b83c3004a15a4014804322ae14ac36d82210109010e00b802d004a15a402183d107860134014839d010e060a021c04d159100b601680358052005c2a98053005f354442887ad0e02030c3e8402d809a009c4e24025809a00a4013802f140a009401a85790b3a213c428885711421eb43c0802d0756014c3809499062a030c44580170086524432c886122e231b2016c04d005e281401a85790b3a214489e884f1142009406c831500a50096026802f140a00d42bc859d10a21eb402a9499075600a400b8059005a0f440128183011a0dbc34294c91755016601480170512013450285790b3a21441f383b7002a45840e98b46805b005c026802f140a00d42bc859d10a21eb402a805329320eac89e872100520cfc016848b193e010c8a185e708fa4b340304055806a00bc0268a050052005c029805507420f44012818306de1a14a6480a680ab013450285790b3a213c01480551586527c0e98a7280ab013401480270efa2b2ca4f81d301c100d6017804d004e00d40298d5110a21eb44414035809a009c56f8aed0166014a017c02d006a00bc029804d0052016402e855300aa207a02ec107009a00a455b854d1092015642887ad00a9016601480590aa601746a8884f10a222843d683150e0231b40618089002d01660358059109d01ae026884912222b0a02cc029002e0a2427c804d004e228408d83e1231e074c06f402f80a600a401684f9005e0252020c04d236900d602c804d00d615dc2ce88510f5a009c441402f8772009c00b828922ae1a049a288b507ee4b043c786ee805b01340148041057600d452c85770b3a213c42888a10f5a44f40478315002e00bc1d083d1004a060c1b78685015e532401680d8815f029c02e808d1755029e0268a8901662a42017c029006a013415d804114b215dc2ce88510f5a023c00b8289109e228418a913d004e00bc1f080a7076e03648c79161007f074c01f402f809a00ba053c7ad011e0134014949f03a60992047c04d004e02bc46d4035809a0aec014808f0af2167442887ad00a6029c1e885c703061bd4342803500ab005c3e880c30e02065a01ac029027608cc1f3801705aa0f0c14480350cce19b415c80550569029e00b8029135e28d204ac04d0052164c9bd408f809a0254029408b802e26bc01440898d0245c2043c68501090136002804d00a600a400b81cf0346040c4ea8a1927c60dcc514404d810e00a400b81cf00a627541e0810327c628a41f380890ad6013407b80d102ae08c489b408994a602cc52f4087800a021c39181a30052005c02987dd02060224427808b08c22862045cf69266e3552044c029114219ec81f8a18810f02241868029002e0f142b8867712c2226c04382890fde22d2044c00500a6040c1868a531092213c45080290d420f142b880170cf6021633b89610512532445a4029800a00a45064053800a0162014c08b010a014c191808f0052)))) (q (q (ReplayFast.packedGroup 6 0x6c6227803e835b113401f41a7889600fa0d0c449007d067e223803e832f111401f4189888600fa0bec463007d016602c818880871a7c0214041a4760102023c3f5008d00ae015817c830b17dc0c240898b1202220bac55f0d4503c603585ec81c7115c01f40bf81c602fc17280f081d705d40ac82e901d5016602c8ffd0a0a445a0c9d10321f23fdc28b850114b101b615085eb058e0bc43f287e310e2203403641899fe643cc28090fe830f075c00e418383ae004a0bfc4d1044102763739299094e1454240893a81270274049803281bb03742b2801082e7000c00841718ce2085c03594e282df05bc79482a11e9505be14f82a3206d021623a8085007d05762388535007d054e207803e82a30ef40a9414f8b06234201fca4103be00fa09ec5310a7104ae2c1851881cf039c12f41179eee045a088c4311a7210ba084c69b010d03f60ee801081ef1d8430d40b1804a029601e8010813703340f14085810a029404d80b11de9036606c8bb881bf171446a40dd8aca00f206ccba90daa2df2014c56308fe00a2068c0e101d6036426e80d081af18f425640d38e5605cc99640cd83aa032e0e88010816b47145f0842e816302942268f06814b021404d846308963bda04dc46708ca1dd2042c2052a8211a422990e680d341b483d85051fb1016e378909880b313f427f9004809b015c51d4041aa921f2201cc563205500de20a8497072e0e1400386591bf9007e008801f0f62060a00fc01103a2018417f92f9006e1f2c00f837300c900de0088037019e00d617580268063034c02c402f8bee17f435f401d829a001402e804d004d000e0eb805d03a200c496a81ad000600bc1dd801d007a0e9401a889d113e1dfc3c083f9007204fc02d90250422010202dd2d5005e0eec0ad80a304064ac472383250c464624084833306060ab425a4039a80a054201ac03d004a00c40178039035a0e940e892d50006450c67d86d10cb234540ad803507f100e6018802f007a0bfc1f588110e0e1c3401c802480830fac408870d0e0e0d7a01cc3bb228633ec3688659066a289c1b2403183ba001401e802503a201840188064806b3cc4404403183a2075c017805d00620e940b883bb00720bfc01a815b07f21dec403833b002900d6066830102ce0bfc72392b11a4a188c3568034807335c445287b9262236bc165802c806300bc1dd810f09120e340ad80690bfd00be0ee8005033e03340ee81d7008e00c427c81d1003a00f42d083a7010a05cc37693b3113e1e0404d833f277a1d9c0178f1500820984103805b031a00e4805405b832e3f04871805b086900e601c843922dd026e0b1816907f102160ee81d7008e0e9c0e880cd04ea05b40c6818102c605a406b83f90252201c0799139037e018203ec2e90281015635c86bf0d3a1d9a018c16701360604267809b0122066c093931b027a1eec1c087af057100760c9805501ba075c06680a5003a07740948047006101560c480cd01ba01f40c980fd021201541dd803d083e0f5c97380cd01ba01f40848193083e00cc01e83bb00aa0f5c0ee888502fe0cdc00e803109de1b0c0ad8679086622bc00a8767216901f6094819902ce4894a724055819a05740a78167030e04a2018c0dd03a200c42b3864f050e46442f480f701a60b04099807d016900c608481d7021e07440b78113020a03cc0c48031024200f404281d701be0ecc2af80bf07b21c7c14b848b02223ddc8d5801d0256046c02a857f098a3aa410187b90f7a038c3d687ff0fc206c40d980b1028e032c3c887ed0c2e192c142821f059d065e0cb81a1007a00940eb81dd00ba105c0da814d0cb213740d38026836b06b40eb805d265a50143d587ad10121e340da84170cb21b440a6802d09ba0ba40138d15019d06d636881d703ba103401e804702e6131c27984ed032a14bc40c8da102d21c3c0324151923a05420d6c1dd0009069e01e86a125aa25520d0c40d032e075c0ee819f0342037ca0284170f56196489c88a1094a253409188ad097602d20d0c40d033e075c02e81a10312105c32c894d094a048ca0281a728da05620d3c9dd0976029a0d0c1a1034b0b9c01641a1882e19642528123129a51b20cfc03d0049065e0e880608313037433c84a4830b11ac02892bc8007000c9384183800625e20bac003159d00f6001803c82e7000c3c34171800621fa0b7c00314ed05a600194b882c7000c591415b80064c4a0acc0031789055e0018b1482ab000c61641518006334a0a6c00319a1052e0018522828b000c2934143800613020a0c003180d04d60018c788267000c637412f8006320a090c003193504760018cda8237000c651411980063392089c003166504460018968821b000c621410780062f5a081c00317f103d60018b0a81e3000c5ee40eb80062d92074c00315f5038e0018b8e81c3000c5da40df80062b1a06dc003176d03660018a8c81a3000c5d040cf80062eca062c003183903060018c26817f000c60740bd80062d4205ac003195d02ce0018cee815f000c61740a780062fea04cc4c30d324faa04ac67329b9023e05b8121228d023635e86bb090a2612045d1c500b6163a044c70b0d4d021e11082c905c1021600181df195901f60018b3327c6328a035c7270e52020a032c00319d901860018b4e80bb000c5734059850e12ea02ac0470009) (ReplayFast.packedGroup 6 0x28c070400b82ca002400880a30262075c085863500420cc4154800b020a2334019943929d9005605287670022000c00a8717222a01bc11f80a31e2e01f40dd912080df01bc008407d828603fc43a406f8e6202ca027c4cf00dd00f64fe832b1495003e01e8019031a00944ac807d013e066c028804f0096464c04d80b50ec2034c17f833901260dfc1dd800f24fa412205ac09b031a02d204dc0250b0e03042d4408b8dda031c12180d880fb00f401281e1017a161c0c6807d1bd216a4601809a80fb063405a803d031a300c0ae403d804a06344ab813d007a4fac9db86b102fd00f6083808b004a1dac4ab84cf006604f42668959030602f403e80d7010a066c06780930a522164374832f0bf600e407681030079022e012810712ae133c019813d12b202f42c3818d01560674045815d016b1ac49f5408b81161e247bb80b5016e1e9c6f6946d1441041e0128957027a1d84069c959030602f443940c7a24a447c0be91128137026c0ae40bd83be0092048c10701d500f6063849317dd00960c6802500220244051803d0336049c092818f02ce1664986838b001d00f60088587060a1ed40b3402592b206340ce813f0022060c01e81dd004a02f4002402580ba034c01241198376069c0718ee6821b03643b080cb0219045e26d919481af1ac435981c701ad044e8498185210d04363b3803d03c5041e0dd80e31ddd040e076890903e607c40d38f4880fb0efc03e40cf83be066c951833906fe351c4f2409385fe024c0c68d91204a077c6a3836301ee542a049c583031a420a03ec76100f9021e15b89fc80fb15944df401d80fa02c4a11872b0006041c00e881106fe0e242c692d70d3a021c35c8645022e033c0c34087a84602c408680cb0cb2021c0eb8112810f007492786b30cb202c4395810710220fac1bf83890b1a4b5c0eb805d082e33e409f80c301464b9c3fe830704f10076058872b0006041c34e858d0206047400e81a3077a021c04986b8810f1a742c693f10a121cc48968120803b1cc4058872b0006040ca118087200e172c03e811d26de1a742c680a3003a1acc341827919ee4aba00ec07d01621cac00181072846040c0439535272e1a742c686b90c8a229c00e80cf8d924aba03ec10d2846040c06581d700ba021c067806102b61cc403e89030231024e08d901701261944090c2951eb64a2208dc5cb200e046a089c05d010e058c089411d81621cac001869d0b1a040c1f5874d0b96401c305811ba5de1a0a089c15b00cd0436a118004820f075ca11805d0206032c04380470266044c090811b02d60432081c0b1020602fe05f805c8207508c08180cb00c20044001811d0356021c099810709ba0b9c09a897502810476008869d265e000c1988005023a009c15484dd029904761ea8003023a000c01381ab010e157c13381d5014625dc0d2411d804e03240a689750349040ea118103021f060c04341038306008602e8021000a0474112812e820346640e440f98ac6206a07ac0f503b6038c0d390bc81eb441c86a818921e903ae07590cc807f00fc8628ee9036e42da01fc0f5007e068487240f59de6065c77e40eb9e0600fc88540e99e1206c487a409b813603868de80da813715842b5809a81b7036c86d910f03823c3206dc0db21a206ec77840db81c600fc78240c1831a230a05fc1d7002102ce07580be81270bfc1f3810f0f62086c350934d0462452c1c7815080a701740438173019602cc05e80db00a603d40ac89dd032250146879143027e030c368801101d64a8c19c899f06fe024c00580f905a9014e02e82e70182014c0ab40db8022029c06280af85ce02ba062c7b105d6036a05ec0110166021c065805d018a0b9c17580bd015e1ec406d40bd86f20bac05e87b1293e03a2062c01100ba02cc0658173018a1eac44a94051a1e450c09f80c30da2063c4cf833925460dfc049d2fb108e03ac04982090ffa00ca062c087014e03d42c382ff227222846d793111ae603cc34286f520a2040425b848710be04a4762837f17d102f62c384dd06f20b9c0ab88bf018902ce04380cb02e6040c05e80b302aa1fec17580e082ab0b9c0aa4087800a0044001808712ea00b601682e7004d021e0088005007a4ef402383eb10221c3438380030d3a021c00e41f98c8239a2043c2ff021e4be44238367010e0e0c25041f789c654ba08ac1150d9e140427e8fee814307dc05085010a0a3df2050cd011ec100ae050802b0c9907de7bf8f8109fe3d920bfc077010900a61a4802902fe19fa0facf45036a3d420f9c1f31e82067c7a341f3836a070c79e41f19e7e3d440e18f4e8177161437980bb240507be3ec8842825304a400841ed8eda05120f5c13d00dd072e3078137828a3f540e2405b826e016c84885052155016e27f805a8327072c0c941e983c200420f2ca4b13fa198452f41dba1d2065c86441d981ea0b9c0ab41d582b600120e5c1cb0c0e44720e9c051022107467a28f4f09fe3c820e7cf4d0a023c7a0bbc05102ee10ba0e6c1cd039e43340cb910a839f069c0c490d8839b43e486080e321d905de2b0817682df05e406381a702dd072e27f84fd20110726220862e829711040a54145888205120a1c44102850716220843c807f117c01f41c388ba00fa0e0c45b007d06f622c803e8377119401f41b788a600fa0dac451007d)) (q (ReplayFast.packedGroup 6 0x2c0118199007209d40c2800f09ca417482d81b520bd002e005861d00ea00ac27c81370111025e4109197028902260118027007201440cd80708017008c013803900a2066c0058071816e018e9b8805e8017018c0158023033209d40c2819b09f2001c0388ff31fea184412885df00160512038c275030a13e4038834701123ed4045c12d03d902267cd81ef0289018e01581990046145c13a8051081a066c27c8fa51fc2044c3088063000e42542ef8083212e180403f917a8107136c080814a80c73ddc42c9021212e091c031402b804e00e40118199033600ac8488051005e13e404180ab127e061442c8ff11f6643cc93190f8810723947f882691f6500ae011819909f201d430e8275030a00ac7f18ffd04a2020c0e2800710463ffc43685df278d020e7fe81ad1ff100ae011819904ea061430e8075033613e4015843f068e0874410882524ae1f640bd92e9025a24c2015c023033209d40c2861d00ea13e4852802b038a001c41190a710da177c12693c68057061485281ad2135008e0cc93eb033200bc011802b0d3a1a6400784c2804706640138039004602cc358846c80fb04b4035d26f03890176035817d00b901ae03581a701c642ea035c06b218d008e00d8023015500e603e80a9001e025c04f819b0306033400f802f013632f40188007001200e495e8f770bb621644a4833910be133c373803301720354073818520920fca01cc007007201f6003819b0152027c044807d0306009c525808300fe022c24980ed124e1bb444490d909224462045c07f1496001c03e80e301161bb444490df01323ec2045c00700a6249c076808a8107001c0cd807d0152003c04b823f0332060c013808321123ebc7f690c914a627045148147068e0d2c83390cf1a8e48c409c82bf05d9026652989c103ca05244938a188117038c0be90dd092a3d0a041c0a3030602a40a989bd091600ec003808301da27ec0bc80c9093a07c2041c0a30152003c5128183000e022c15b8083228d022e1378203142e022c1b481e91465022e84e81c32135020e05c8183137a001c05f82b5142e0edc1e18a3305de2952035c19721cd017602781b5038642da029c05328ca014c0188007005e01fc02e8021003a0234299851110ca190c4cf939c80bb01fc0138053016a0cc40188007005e01ac0418621122a219438a84c30c8e13340c593971cfa017401980f501160792041c02f0a224b2404686b127dd01ae03f8331000e00bc31d84c300d606640c5846f00ba14449648545011a13340fb86b10106267c32b405d805e1434432833923e6022c8d54053816a00bc0ca80b30a2e1884062403180ba0084018809900a6243413a8621031a52c2018c4c70061030601389ea8133065413a408b802a06a48ac40318476066404240078182066400386b30165001e060819b006201f4236800680fb131c0574007801e026432c8007018206640cd807f019a007c01780c7008e01f41c386bd0d42216c34e83f3129252c438a86830d960aac9e283390115031e04c80c1033200bc00780c58042130a04cc0c10332145c0189341001e03040cc802f0e160262018c0c10332009c32c802f00a217f4018801d0d66001c13a8b91086a4a4c33c84990152145c24d81710c5216544f540c181820314042802f0d66017402389d2818b00bc23a86b30d5a42a400e40c182ba1acc23780da812303ac0488f0b0382436205fc0ed017244ca008c0bf0182069c00840c1a112065c84740bfa122426c0c4908a809f013c86290b9035a434a027c04f21ca067c882404f831206f48794003809e000a05ec0f9000500e601c800281773f4c00140b783a6000a059c1eb000502c60bb8002815f3c9400140a78176000a014c0290005029645b80028137053c001409389e2000a046c13d00050226088800280ff03dc001407d8256000a037c5550005019e316800280cb237c00140618cfe000a02fc89900050176193800280ab4b1400140539312000a023cd430005010e6f48002806b37940014031a456000a017c583000500b62c28002804f077c00140258ec2000a010c75d0005007e0f08002803b16a400140158ac6000a008c0e3210d002e8cc93c6800b09041308254800703f40028011000600d400a806507ea043c008802d0d3e0fbc1b3801d0016029400f818301a2011c05180ef0196004414680e4803f032c0b1802d003e02fc01683ef0d3e51643828089002200741b3800b016202940d580d101460084012802700861f0408482c900fe057c76f892d0cad009e32086b90bfa0572012c0a5248214942fd86b8804303940c08a871231007e1f7869f28b21c14008801d098e032c0b1836701620fd4030815b02d2028c0eb816101ca07e402e816d03020424104939701e6048c02f84e7037e05d43dc400b803e00b400a83f50022002c06280a6803f0044018801c802b032c030801507ea02943a0800b0022008400f818300a6011a010c58107ea1d0405883a7014a1d9c1e893890d0a1aec32c8067017d00561fa8741004a002e008800300de00542c380a50ece02c40088003001600bc01086f5000a053401392ff112a228402a8d73015d015606581d8804302943b380150162002c010402f80220294350808d25f900860b280110146000c052802100aa0e1c341802f02b900862c38fcb0022) (q (ReplayFast.packedGroup 6 0x36bca3a83f913d628a437a82cb02da3e4444b8a0c801703344ea400980120084530400980aa22bc5304007997a2984066800713aa019c0528a5e800f004c4e04005803e28d2001c165003e001c00180150866018435780428007000c005808500a2002400280270026001c21880951211002e00380030016468401a86b30085002e003802b004e05bc043400980060014003800b001a09bc95d8008801b00cc0fa81a702fa3d22005c00b001a3d140db8ec0801b06ec0d38ebe80173d3c7a381b11d85002600180050002009c52c800704e209cc51e8185197a06640cd81d1001e00242f18f468013069c0e74003800a001c014800304de002401f8039034e038c79e4009800e00a400e80270026242401582b6800b009c4f580050006066c01480270012188c32385f5009e5194279888903990026002800303320044013800906c601c2004c005005200040044005801a00040138a5900160304002808500a210c4055807900f6017c00b4005a34228f494e86230009002e01380190015005e02d8059035a05f4128906c8017002c042400d801a00040138a59002e006c005c00b2539006e000802714b2003400b8085003301440314017819a000400b808500a206640cd8431022a02c406f80210119005e013800114764a7400d801918061884311861f051a04ec08f400d8002009c52c80290006066408a80098c42017c3234007800e012c01380130012029c03b8025011d00260138001001200a452c80070096216495e923b1eee17142e08cbd0e2606640cd8193067201944444009800e012c013800d114e0024003804b004e004c04780a6801b001c0258027002600344499147147a02ac0cd80af011a132406b400d800e000465e8017001a066c0074017804e127c004400d800e066400f8027000229640038017197a122c025877106c6003402d401780ee0092006ca590142005c038800d13d609bc07d806d004601a2012c037005a109a007c05d04b5001e0038085001e1ac4030400f8086001e001804d010900060178047000200c40038057114e0212003c00f000e00d2007c047005e003c0138031234200ec8de83e5247610bc2169549008a00642e08025017607940d7809511124a8412289ea804b552401d8045004a01040f2404780fe00c401780270002057402986ed11120242017c02f00d601bc02386b111f901be000806f08dd01c651a836d145101be035863f006219140008027086a47cc00c8c03031a020400289ea80d7000423a405f81be01bc803405d89921b0c049404f81ba009411a4045809e01140d881b7220d013e02290e9037603a2022cef91e02069c074403380663d3a01fcf4f1e8206247a340399e8a065c79f40339e8e06b47aa402b8d661ab485480548053017402740098012000c066804b002a017c8158077246a17cc01b8028803b005425284a30d6614ec00e4003807e046401f80031dd6062477a40239fbe13fc838400b8c3e0182001c03f0362070485c40018336066401c802304ea145c11d80030a861514266800b00560004044864d000e00cc035903320da23947d984e527a20d64022833f051e06e482590f880d700e4011819904ea0224001864d000e00cc000802b001608ec26685450a86061428b819b09f201ac27293d106b20cfc147904b067201c47c98117207101c60388fb521fa0c6404d407185b2097403e8fb680d741bc7ce901123be467c0a240339b9e47cc06a80bc8003008c013803900a2066c03884f9033606640118275030a002c015800100d600cc28b8007016601d483c8fd920ee177c039860f038a208c43681c880eb01d483a8fdb010616ac2d9861520fa48e483f8145063a136c41e4083812e18c203ac60f028a20ec42091e910da07140398fdd0bbe0722035cf9f1f123e8403981cb036900ce000802b0016066401c8023047613342988275030a000c28b819b0306007c27c833f001e096447b87110c9a001c05980ad00d64094a6d807500663e847c78fa304ba0432035c6051b9e47cc06a809c8067096419f902529b6022c30782d900d63f0a000c02b0332009c01c8023047613342a285430a2e1bd413a8185000601440cd80cd09f20a9403d84e527a20d640558033067e1c3c14780ad20960ce403a80990c1e051441d91e9038a0004039809f05b23f442f08082813f3e1c0dc8f8c813313e40458fbd1f320c6c58f840918c9022e04c8fcf00e6022a04cc3190132400c04dc4db18b101d603a8ffd1f72413404cc073025a026203ac0751f2e3eec12e807d86362df203ac60f00d63f348008045037101ae039807c8057002c0118199007209d40c2819b09f200ac03a905d1f4e3f8c84890a509ca04b4039860f067e01aa03ac1990072008c001802b0c9a02b4005823b0a8a09d40c28517081a066c27c80750226417c7d48fe5054a13940968073204e0cfc04cd2ab03ce01143ad4075833200e4011800300561934005823b099a15142a1851704ea066c03a905b1f4a0a9427293d106b24084147904b0672425c26d831f18b101d60cc8039004600ac00380030c9a002c11d85450a8214c428b8275033613e4307807509ca0cfc04c853d1282177404d90a11fce3eac31880731121026e30781cb00e6020c7c54099a7a218a4017841d01e21a540e3407589f23f5c03981ca8057) (ReplayFast.packedGroup 2 0x30002009c52c4003804e000c0528a5f13d600141d38009000e292c2ad800b001a44f439786590e5a1b4400987ad014a00f49f189c114520ba40d98a0d01860f9c14487f9056e463c4448f9114320c5c024400da7c60f442be83a7114a1ee440487430e8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33787 : (runProg 6 (evenMask 217) (s33787,get4 s33787 0) p33787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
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
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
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
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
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
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h76 h80 h92 h99 h103 h104 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s33787 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R Z7380 u108 108),(R u1 Z3 1)⟩,⟨Z907,(R Z4812 u8 8),Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5518 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),Z6444,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z128 65),Z3842,(R Z7622 u64 64),(R u65 Z128 65)⟩,⟨(R u29 Z1050 29),Z5074,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1905 109),(R (R Z5695 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,(R Z6634 u108 108),Z2780,Z2780⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4244 u60 60) u124 124),(R Z7789 u99 99),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1286 93),Z5207,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,Z5978,Z2199,Z2199⟩,⟨(R Z3021 u60 60),(R Z6858 u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4578 u60 60) u124 124),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1485 93),Z5351,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),Z6184,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3339,(R Z7156 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3647,(R (R Z7513 u92 92) u99 99),(R u65 Z23 65)⟩,⟨Z959,(R Z4839 u8 8),Z959,Z959⟩,⟨Z1752,Z5557,Z1752,Z1752⟩,⟨(R u113 Z2603 113),(R Z6524 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3880,(R (R Z7709 u92 92) u104 104),(R u76 Z182 76)⟩,⟨(R u24 Z1108 24),Z5100,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1971 u104 104),Z5737,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6674,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z380,(R (R Z4304 u60 60) u124 124),(R (R Z7832 u64 64) u108 108),Z380⟩,⟨Z1328,Z5247,Z1328,Z1328⟩,⟨Z2253,Z6010,Z2253,Z2253⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6924 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4699 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),Z5385,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6250 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3417,Z7221,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3730,(R Z7540 u104 104),(R u1 Z41 1)⟩,⟨(R u24 Z990 24),(R (R (R Z4865 u8 8) u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1818,Z5602,Z1818,Z1818⟩,⟨(R u120 Z2667 120),Z6563,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z244,(R Z4001 u8 8),(R Z7738 u99 99),Z244⟩,⟨(R u24 Z1149 24),Z5139,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R Z5776 u60 60) u124 124),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u49 Z2895 49),(R Z6723 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z465,Z4414,Z465,Z465⟩,⟨Z1363,Z5283,Z1363,Z1363⟩,⟨(R u109 Z2322 109),Z6052,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,(R Z6994 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4765 u8 8) u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1534 93),Z5421,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),(R Z6360 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,(R Z7291 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R Z7586 u92 92),Z88⟩,⟨(R u24 Z1006 24),(R (R (R Z4902 u8 8) u60 60) u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1834,(R (R Z5644 u60 60) u124 124),Z1834,Z1834⟩,⟨Z2754,(R Z6596 u99 99),Z2754,Z2754⟩⟩,⟨⟨Z291,Z4126,Z7761,Z291⟩,⟨(R Z1198 u88 88),(R (R Z5180 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2158,(R (R Z5851 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2989,(R Z6833 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z501 76),Z4511,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1409 u92 92),Z5317,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2356 109),Z6095,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u120 Z3304 120),(R Z7059 u99 99),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4788 u8 8),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1581 93),Z5462,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),(R Z6406 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3540,(R (R Z7344 u92 92) u99 99),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3615,Z7395,(R u1 Z9 1)⟩,⟨Z923,(R Z4819 u8 8),Z923,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5529 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,(R (R Z6498 u92 92) u99 99),Z2575,Z2575⟩⟩,⟨⟨(R Z164 u8 8),Z3852,(R (R Z7689 u92 92) u104 104),(R Z164 u8 8)⟩,⟨(R u93 Z1070 93),Z5081,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),(R (R Z5706 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2805,(R Z6644 u108 108),Z2805,Z2805⟩⟩,⟨⟨(R u103 Z333 103),Z4255,(R (R Z7799 u104 104) u108 108),(R u103 Z333 103)⟩,⟨(R u93 Z1299 93),Z5216,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2211,Z5990,Z2211,Z2211⟩,⟨Z3041,(R Z6864 u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z546 76),Z4604,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1489 93),(R (R Z5360 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),(R Z6200 u99 99),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3353,Z7175,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,(R (R Z7521 u64 64) u92 92),(R u65 Z27 65)⟩,⟨Z968,(R (R (R Z4846 u8 8) u60 60) u124 124),Z968,Z968⟩,⟨Z1756,(R (R Z5574 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2616 113),(R Z6534 u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3885,(R (R Z7714 u92 92) u108 108),(R u76 Z187 76)⟩,⟨Z1127,Z5115,Z1127,Z1127⟩,⟨Z1975,Z5742,Z1975,Z1975⟩,⟨(R u103 Z2832 103),Z6681,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4312,Z7846,(R (R Z402 u88 88) u104 104)⟩,⟨Z1342,Z5257,Z1342,Z1342⟩,⟨(R (R Z2268 u12 12) u60 60),Z6018,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6950 u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4726 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5400 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6260 u99 99),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3430,(R Z7242 u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R Z7544 u104 104),(R u1 Z45 1)⟩,⟨(R u24 Z994 24),(R Z4870 u8 8),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1822,Z5607,Z1822,Z1822⟩,⟨(R u49 Z2682 49),(R (R Z6572 u99 99) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,(R Z4009 u8 8),(R Z7743 u104 104),Z267⟩,⟨(R u24 Z1155 24),(R (R Z5145 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2115 109),Z5797,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),(R Z6795 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z478,(R (R Z4459 u60 60) u124 124),Z478,Z478⟩,⟨Z1369,(R (R Z5300 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u109 Z2326 109),Z6064,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3242,(R Z7003 u99 99),Z3242,Z3242⟩⟩,⟨⟨(R u80 Z755 80),(R Z4770 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R Z6368 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3493,(R Z7311 u99 99),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3795,(R Z7590 u108 108),(R u1 Z92 1)⟩,⟨Z1018,Z5059,Z1018,Z1018⟩,⟨Z1838,Z5653,Z1838,Z1838⟩,⟨(R u120 Z2764 120),(R (R Z6602 u104 104) u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z295,(R (R Z4179 u60 60) u124 124),(R (R Z7771 u99 99) u104 104),Z295⟩,⟨(R u24 Z1206 24),(R (R Z5190 u60 60) u124 124),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2180,(R (R Z5861 u60 60) u124 124),Z2180,Z2180⟩,⟨(R Z2993 u124 124),(R Z6840 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z505,Z4533,Z505,Z505⟩,⟨Z1414,Z5325,Z1414,Z1414⟩,⟨(R u109 Z2361 109),Z6118,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3317,(R Z7084 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4793 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5471,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R Z6414 u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3550,(R Z7351 u92 92),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3632,(R Z7492 u99 99),(R u1 Z14 1)⟩,⟨Z927,(R Z4825 u8 8),Z927,Z927⟩,⟨Z1729,(R (R Z5539 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u49 Z2579 49),(R (R Z6506 u92 92) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3866,(R (R (R Z7698 u92 92) u99 99) u108 108),(R u76 Z172 76)⟩,⟨(R u93 Z1083 93),Z5086,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1936,Z5716,Z1936,Z1936⟩,⟨(R u120 Z2815 120),Z6654,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z340,Z4272,(R Z7810 u104 104),Z340⟩,⟨Z1310,Z5225,Z1310,Z1310⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5995 u99 99),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3045,(R Z6873 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z555,Z4619,Z555,Z555⟩,⟨(R u93 Z1493 93),(R (R Z5370 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),Z6214,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3372,(R Z7204 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R (R Z7531 u99 99) u104 104),(R u65 Z31 65)⟩,⟨Z979,(R Z4850 u8 8),Z979,Z979⟩,⟨Z1761,(R (R Z5584 u60 60) u124 124),Z1761,Z1761⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6540 u104 104),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3985 u8 8),(R Z7728 u92 92),(R u1 Z201 1)⟩,⟨Z1141,Z5126,Z1141,Z1141⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R Z5750 u60 60) u124 124),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨(R u120 Z2871 120),(R Z6686 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4334,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1353,Z5262,Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R Z6026 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3183,Z6954,Z3183,Z3183⟩⟩,⟨⟨(R Z694 u16 16),(R Z4751 u8 8),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1509 29),Z5406,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2495 49),Z6278,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3455,Z7254,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R Z7550 u108 108),(R u65 Z65 65)⟩,⟨Z998,(R Z4883 u8 8),Z998,Z998⟩,⟨Z1826,Z5615,Z1826,Z1826⟩,⟨(R u113 Z2714 113),(R Z6580 u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z281,(R (R (R Z4038 u8 8) u60 60) u124 124),(R (R Z7747 u64 64) u104 104),Z281⟩,⟨Z1186,(R (R Z5154 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u109 Z2128 109),(R (R Z5808 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,(R Z6807 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z489 76),Z4467,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1381,Z5305,Z1381,Z1381⟩,⟨(R u45 Z2332 45),(R Z6074 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3259,(R Z7010 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4775 u8 8),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1557 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),Z6380,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3500,Z7317,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3811,(R Z7603 u99 99),(R u1 Z102 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5064,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5660 u60 60) u124 124),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u120 Z2772 120),(R Z6610 u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z299,Z4194,(R (R (R Z7775 u64 64) u99 99) u104 104),Z299⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5194,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R Z2185 u108 108),(R (R Z5872 u60 60) u124 124),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2997,(R Z6847 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z525,Z4546,Z525,Z525⟩,⟨(R (R Z1437 u12 12) u60 60),Z5335,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2365 109),(R Z6138 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3321,(R Z7088 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4800 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1595 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2532 49),(R Z6422 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3566,(R (R Z7363 u99 99) u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,Z7497,(R u65 Z19 65)⟩,⟨Z933,(R (R (R Z4835 u8 8) u60 60) u124 124),Z933,Z933⟩,⟨Z1736,(R (R Z5548 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2589 49),(R Z6514 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3875,(R (R Z7703 u92 92) u99 99),(R u76 Z176 76)⟩,⟨(R u24 Z1098 24),Z5092,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1956,Z5732,Z1956,Z1956⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6664,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u103 Z344 103),Z4288,(R Z7824 u108 108),(R u103 Z344 103)⟩,⟨Z1321,Z5234,Z1321,Z1321⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6002 u108 108),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R Z3049 u124 124),Z6887,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4663 u60 60) u124 124),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1497 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2456 u64 64),(R Z6232 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3385,Z7209,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3724,(R Z7536 u99 99),(R u1 Z37 1)⟩,⟨Z985,(R Z4858 u8 8),Z985,Z985⟩,⟨(R Z1787 u39 39),Z5592,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6548,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3989 u8 8),(R (R Z7734 u99 99) u108 108),(R u65 Z226 65)⟩,⟨(R Z1145 u88 88),Z5132,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5755,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6696,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4361,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1357 u92 92),Z5267,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2318 109),Z6038,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3206,(R Z6990 u92 92),Z3206,Z3206⟩⟩,⟨⟨Z715,(R Z4756 u8 8),Z715,Z715⟩,⟨(R u93 Z1530 93),(R (R Z5415 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2500 49),Z6288,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3462,(R Z7272 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R Z7578 u92 92),(R u65 Z69 65)⟩,⟨(R u24 Z1002 24),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1830,(R (R Z5635 u60 60) u124 124),Z1830,Z1830⟩,⟨Z2734,(R Z6588 u99 99),Z2734,Z2734⟩⟩,⟨⟨Z286,(R Z4042 u8 8),(R Z7751 u108 108),Z286⟩,⟨Z1193,Z5163,Z1193,Z1193⟩,⟨Z2151,(R (R Z5840 u60 60) u124 124),Z2151,Z2151⟩,⟨(R Z2970 u60 60),(R Z6817 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4502 u60 60) u124 124),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1404,Z5312,Z1404,Z1404⟩,⟨(R u45 Z2336 45),Z6082,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u120 Z3292 120),(R Z7020 u108 108),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4783 u8 8),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1567 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),Z6392,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,(R Z7325 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R Z7613 u108 108),(R u65 Z116 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5070 u60 60) u124 124),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u45 Z1879 45),Z5675,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 Z2776 120),(R Z6624 u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4218,(R (R Z7779 u99 99) u108 108),(R Z321 u8 8)⟩,⟨(R u29 Z1260 29),Z5202,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2189,Z5962,Z2189,Z2189⟩,⟨Z3015,(R Z6851 u99 99),Z3015,Z3015⟩⟩,⟨⟨(R Z534 u12 12),Z4556,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1475 29),Z5341,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2385 45),(R Z6168 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3327,(R Z7106 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z894,(R Z4804 u8 8),Z894,Z894⟩,⟨(R (R Z1629 u16 16) u64 64),Z5501,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z6430,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3582,(R (R Z7370 u104 104) u108 108),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z7385,(R u1 Z4 1)⟩,⟨Z920,(R Z4814 u8 8),Z920,Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5521,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6448 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z141,Z3843,Z7625,Z141⟩,⟨(R u29 Z1051 29),Z5075,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z1906 109),(R (R Z5699 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,(R Z6636 u108 108),Z2785,Z2785⟩⟩,⟨⟨Z329,Z4246,(R Z7794 u99 99),Z329⟩,⟨(R u93 Z1287 93),Z5208,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,Z5980,Z2205,Z2205⟩,⟨(R Z3023 u60 60),(R Z6860 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4580 u60 60) u124 124),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1486 93),Z5353,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),(R Z6190 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3341,Z7165,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3649,(R (R Z7514 u92 92) u104 104),(R u65 Z24 65)⟩,⟨Z960,(R Z4840 u8 8),Z960,Z960⟩,⟨Z1753,Z5567,Z1753,Z1753⟩,⟨(R u113 Z2605 113),(R Z6526 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3881,(R (R Z7710 u92 92) u104 104),(R u76 Z184 76)⟩,⟨(R u24 Z1111 24),Z5101,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1972 u104 104),Z5738,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2827 103),Z6676,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 Z381 80),Z4306,Z7835,(R u80 Z381 80)⟩,⟨Z1329,Z5253,Z1329,Z1329⟩,⟨(R Z2264 u12 12),Z6012,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6925 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4700 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),(R (R Z5387 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6252 u92 92),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3422,Z7224,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,(R Z7541 u104 104),(R u1 Z42 1)⟩,⟨Z991,(R Z4866 u8 8),Z991,Z991⟩,⟨Z1819,Z5603,Z1819,Z1819⟩,⟨Z2670,Z6564,Z2670,Z2670⟩⟩,⟨⟨Z247,(R Z4002 u8 8),(R (R Z7740 u64 64) u99 99),Z247⟩,⟨(R u24 Z1151 24),Z5141,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2083,(R (R Z5780 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u113 Z2921 113),(R Z6724 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z466,Z4425,Z466,Z466⟩,⟨Z1364,Z5284,Z1364,Z1364⟩,⟨(R u109 Z2323 109),(R Z6058 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3234 u64 64),Z6995,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4766 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1535 93),Z5422,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),Z6362,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,Z7307,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R (R Z7587 u64 64) u92 92),(R u1 Z89 1)⟩,⟨(R u24 Z1007 24),(R Z4903 u8 8),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1835,(R (R Z5650 u60 60) u124 124),Z1835,Z1835⟩,⟨(R Z2757 u56 56),(R (R Z6598 u64 64) u99 99),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z292,Z4130,(R Z7767 u64 64),Z292⟩,⟨(R Z1199 u88 88),Z5181,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2170,Z5852,Z2170,Z2170⟩,⟨Z2990,(R Z6837 u92 92),Z2990,Z2990⟩⟩,⟨⟨Z502,Z4527,Z502,Z502⟩,⟨(R Z1410 u92 92),Z5318,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2357 109),Z6096,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u120 Z3305 120),(R Z7061 u108 108),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u80 Z827 80),(R Z4789 u8 8),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u93 Z1582 93),Z5463,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),(R Z6408 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3545,(R (R Z7346 u92 92) u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3618,(R Z7396 u64 64),(R u1 Z11 1)⟩,⟨Z924,(R Z4820 u8 8),Z924,Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5535,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z6500 u92 92) u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3854,(R (R Z7690 u92 92) u108 108),(R Z165 u12 12)⟩,⟨(R u93 Z1076 93),Z5082,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z5707,Z1924,Z1924⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6648 u108 108),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z334,Z4258,(R (R Z7800 u104 104) u108 108),Z334⟩,⟨Z1304,Z5217,Z1304,Z1304⟩,⟨Z2212,Z5991,Z2212,Z2212⟩,⟨Z3042,(R Z6866 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4609 u60 60) u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1490 93),Z5361,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),(R Z6208 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3355,(R Z7177 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3668,(R Z7522 u99 99),(R u65 Z28 65)⟩,⟨Z969,(R Z4847 u8 8),Z969,Z969⟩,⟨Z1758,(R (R Z5578 u60 60) u124 124),Z1758,Z1758⟩,⟨(R Z2626 u99 99),(R Z6535 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z190,Z3886,(R (R Z7716 u92 92) u108 108),Z190⟩,⟨Z1128,Z5116,Z1128,Z1128⟩,⟨(R Z1976 u104 104),(R (R Z5744 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2833 103),Z6682,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z406,Z4314,(R Z7848 u64 64),Z406⟩,⟨Z1343,Z5258,Z1343,Z1343⟩,⟨(R u45 Z2297 45),Z6020,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3158,(R Z6951 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z671,(R (R Z4727 u60 60) u124 124),Z671,Z671⟩,⟨(R u29 Z1506 29),Z5401,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),(R Z6268 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3451,(R Z7245 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R (R Z7545 u64 64) u104 104),(R u65 Z62 65)⟩,⟨(R u24 Z995 24),(R (R (R Z4873 u8 8) u60 60) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1823,Z5608,Z1823,Z1823⟩,⟨(R u49 Z2693 49),(R (R Z6574 u99 99) u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4011 u8 8),(R Z7744 u104 104),(R Z270 u8 8)⟩,⟨(R u24 Z1158 24),Z5146,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2116 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),(R Z6798 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4462,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1370,Z5301,Z1370,Z1370⟩,⟨(R u109 Z2328 109),(R Z6066 u99 99),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3243,(R Z7004 u99 99),Z3243,Z3243⟩⟩,⟨⟨(R u80 Z758 80),(R Z4771 u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1554 29),Z5433,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),(R Z6375 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3495,(R Z7312 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3797,(R (R Z7597 u99 99) u104 104),(R u1 Z99 1)⟩,⟨Z1019,Z5061,Z1019,Z1019⟩,⟨Z1860,Z5654,Z1860,Z1860⟩,⟨Z2768,(R (R Z6604 u104 104) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z296,(R (R Z4180 u60 60) u124 124),(R (R Z7772 u99 99) u104 104),Z296⟩,⟨(R u24 Z1212 24),(R (R Z5191 u60 60) u124 124),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2182,(R (R Z5866 u60 60) u124 124),Z2182,Z2182⟩,⟨(R Z2994 u124 124),(R Z6841 u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z510,(R (R Z4542 u60 60) u124 124),Z510,Z510⟩,⟨Z1415,Z5326,Z1415,Z1415⟩,⟨(R u109 Z2362 109),(R Z6126 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3318,Z7085,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4796 u8 8) u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1592 93),Z5474,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),(R Z6416 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3555,(R Z7353 u99 99),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R Z7493 u104 104),(R u1 Z15 1)⟩,⟨Z930,(R Z4826 u8 8),Z930,Z930⟩,⟨Z1730,Z5540,Z1730,Z1730⟩,⟨(R u49 Z2586 49),(R (R Z6508 u92 92) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z173,Z3868,(R (R Z7699 u92 92) u99 99),Z173⟩,⟨(R u93 Z1088 93),Z5087,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1937,Z5718,Z1937,Z1937⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6656,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4274,(R (R Z7816 u64 64) u104 104),(R u103 Z341 103)⟩,⟨Z1311,Z5226,Z1311,Z1311⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5996 u99 99),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R Z3046 u124 124),Z6876,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z564,Z4650,Z564,Z564⟩,⟨(R u93 Z1494 93),Z5373,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z6216,Z2435,Z2435⟩,⟨Z3375,(R Z7206 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R (R Z7532 u99 99) u108 108),(R u65 Z34 65)⟩,⟨Z980,(R Z4852 u8 8),Z980,Z980⟩,⟨Z1762,(R (R Z5585 u60 60) u124 124),Z1762,Z1762⟩,⟨(R Z2651 u56 56),(R Z6542 u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3986 u8 8),(R (R Z7731 u64 64) u92 92),(R u1 Z206 1)⟩,⟨(R Z1142 u88 88),Z5127,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R Z5751 u60 60) u124 124),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R u120 Z2877 120),(R Z6688 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4336,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1354 u92 92),Z5263,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2315 109),(R Z6028 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3195,(R Z6958 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R Z695 u16 16),(R Z4753 u8 8),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5409 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2496 49),Z6280,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3456,(R (R Z7258 u99 99) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,Z7554,(R u65 Z66 65)⟩,⟨Z999,(R (R (R Z4886 u8 8) u60 60) u124 124),Z999,Z999⟩,⟨Z1827,Z5616,Z1827,Z1827⟩,⟨(R u113 Z2719 113),(R Z6582 u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z282,(R (R (R Z4039 u8 8) u60 60) u124 124),(R Z7748 u108 108),Z282⟩,⟨Z1187,Z5158,Z1187,Z1187⟩,⟨Z2136,Z5809,Z2136,Z2136⟩,⟨Z2952,Z6808,Z2952,Z2952⟩⟩,⟨⟨Z491,Z4469,Z491,Z491⟩,⟨Z1382,Z5306,Z1382,Z1382⟩,⟨(R u45 Z2333 45),(R Z6076 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3260,(R Z7011 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4777 u8 8),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1564 29),Z5441,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z6382,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3501,Z7318,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R (R Z7605 u104 104) u108 108),(R u1 Z103 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5066,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5661,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u120 Z2773 120),(R Z6612 u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z300,Z4206,(R (R Z7776 u99 99) u108 108),Z300⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z5196,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R Z2186 u108 108),Z5954,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2998 u124 124),(R (R Z6848 u99 99) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z530,Z4550,Z530,Z530⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z5337 u60 60) u124 124),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2381,Z6146,Z2381,Z2381⟩,⟨Z3323,Z7089,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4801 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1604,(R (R Z5496 u60 60) u124 124),Z1604,Z1604⟩,⟨(R u113 Z2549 113),(R Z6424 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3572,(R Z7364 u99 99),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z7498,(R u65 Z20 65)⟩,⟨Z934,(R Z4836 u8 8),Z934,Z934⟩,⟨Z1749,Z5549,Z1749,Z1749⟩,⟨(R u49 Z2590 49),(R Z6516 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3876,(R (R (R Z7705 u92 92) u104 104) u108 108),(R u76 Z178 76)⟩,⟨(R u24 Z1099 24),Z5093,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1957,Z5733,Z1957,Z1957⟩,⟨(R u120 Z2820 120),Z6666,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u103 Z345 103),Z4292,(R Z7825 u108 108),(R u103 Z345 103)⟩,⟨Z1322,Z5236,Z1322,Z1322⟩,⟨(R Z2241 u99 99),(R Z6004 u108 108),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3050 u124 124),Z6903,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4671,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1498 93),Z5380,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2457 u16 16),Z6240,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3390,(R Z7214 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3725,(R Z7537 u99 99),(R u1 Z38 1)⟩,⟨Z986,(R Z4861 u8 8),Z986,Z986⟩,⟨(R Z1788 u39 39),(R (R Z5595 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u120 Z2660 120),Z6550,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3990 u8 8),(R Z7735 u99 99),(R u65 Z227 65)⟩,⟨Z1146,(R (R Z5135 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5758 u60 60) u124 124),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6708 u64 64),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1358,(R (R Z5274 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u109 Z2319 109),Z6046,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3207,(R (R Z6991 u64 64) u92 92),Z3207,Z3207⟩⟩,⟨⟨Z722,(R Z4757 u8 8),Z722,Z722⟩,⟨(R u93 Z1531 93),(R (R Z5416 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2502 49),(R Z6292 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3463,(R Z7275 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R (R Z7579 u92 92) u99 99),(R u65 Z70 65)⟩,⟨Z1003,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1003,Z1003⟩,⟨Z1831,Z5636,Z1831,Z1831⟩,⟨Z2742,(R Z6592 u99 99),Z2742,Z2742⟩⟩,⟨⟨Z287,(R Z4046 u8 8),(R (R Z7753 u64 64) u108 108),Z287⟩,⟨(R Z1195 u88 88),(R (R Z5175 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2152,(R (R Z5844 u60 60) u124 124),Z2152,Z2152⟩,⟨Z2978,(R Z6829 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4503 u60 60) u124 124),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1406,Z5313,Z1406,Z1406⟩,⟨(R u45 Z2337 45),Z6084,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3294,Z7029,Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4784 u8 8),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1568 29),Z5457,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),Z6396,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3519,Z7326,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3824,(R Z7616 u108 108),(R u65 Z117 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5071,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u45 Z1880 45),(R (R Z5677 u60 60) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2777,(R (R Z6628 u64 64) u104 104),Z2777,Z2777⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4234,(R (R (R Z7781 u64 64) u99 99) u108 108),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1261 29),Z5203,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2193,Z5966,Z2193,Z2193⟩,⟨Z3016,(R (R Z6855 u64 64) u99 99),Z3016,Z3016⟩⟩,⟨⟨(R Z536 u12 12),Z4564,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1476 29),Z5342,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),Z6172,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3328,(R Z7129 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z904,(R Z4806 u8 8),Z904,Z904⟩,⟨(R u80 Z1642 80),Z5502,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2553 113),Z6432,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3585,(R Z7375 u104 104),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,Z7386,(R u1 Z7 1)⟩,⟨Z921,(R Z4815 u8 8),Z921,Z921⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5522,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6494 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z3845,(R Z7629 u64 64),(R (R Z162 u8 8) u12 12)⟩,⟨(R u29 Z1057 29),Z5076,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5701,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2787,(R Z6638 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z330 103),Z4250,(R (R Z7797 u104 104) u108 108),(R u103 Z330 103)⟩,⟨(R u93 Z1292 93),Z5211,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,(R Z5986 u92 92),Z2209,Z2209⟩,⟨Z3037,(R (R Z6862 u64 64) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z544 76),Z4587,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1487 93),Z5357,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6192 u92 92),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3351,(R Z7169 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,(R (R Z7515 u92 92) u108 108),(R u65 Z25 65)⟩,⟨Z962,(R Z4842 u8 8),Z962,Z962⟩,⟨Z1754,(R (R Z5569 u60 60) u124 124),Z1754,Z1754⟩,⟨(R u113 Z2612 113),(R Z6528 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3882,(R (R Z7712 u92 92) u108 108),(R u76 Z185 76)⟩,⟨Z1114,Z5104,Z1114,Z1114⟩,⟨(R Z1973 u104 104),(R (R Z5740 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2830 103),Z6678,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z384 80),Z4310,(R Z7841 u64 64),(R u80 Z384 80)⟩,⟨Z1330,(R (R Z5255 u60 60) u124 124),Z1330,Z1330⟩,⟨(R (R Z2266 u12 12) u60 60),Z6014,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6946,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4722 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),Z5389,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2471 80),Z6255,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3424,(R (R Z7239 u92 92) u99 99),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R Z7542 u104 104),(R u1 Z43 1)⟩,⟨Z992,(R Z4867 u8 8),Z992,Z992⟩,⟨Z1820,(R (R Z5605 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u120 Z2673 120),(R Z6568 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z255,(R Z4003 u8 8),(R (R Z7741 u104 104) u108 108),Z255⟩,⟨(R u24 Z1152 24),Z5142,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u45 Z2084 45),(R (R Z5786 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2927 113),Z6726,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z476,Z4441,Z476,Z476⟩,⟨Z1366,(R (R Z5295 u60 60) u124 124),Z1366,Z1366⟩,⟨(R u109 Z2324 109),(R Z6060 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3235 u64 64),(R (R Z7001 u99 99) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4767 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1536 93),Z5426,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2508 113),Z6364,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,(R Z7309 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3793,(R Z7588 u99 99),(R u1 Z90 1)⟩,⟨(R u24 Z1008 24),Z5057,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1836,(R (R Z5651 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u120 Z2762 120),(R (R Z6599 u64 64) u99 99),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z293,Z4146,(R (R (R Z7769 u99 99) u104 104) u108 108),Z293⟩,⟨(R u24 Z1202 24),Z5182,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2171,(R (R Z5854 u60 60) u124 124),Z2171,Z2171⟩,⟨Z2991,(R (R Z6838 u64 64) u92 92),Z2991,Z2991⟩⟩,⟨⟨Z503,Z4529,Z503,Z503⟩,⟨(R Z1411 u92 92),Z5322,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2358 109),Z6113,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u120 Z3310 120),Z7066,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z830,(R Z4790 u8 8),Z830,Z830⟩,⟨(R u93 Z1583 93),Z5464,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2526 49),Z6410,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3546,(R Z7347 u92 92),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R Z7490 u92 92),(R u1 Z12 1)⟩,⟨Z925,(R (R (R Z4823 u8 8) u60 60) u124 124),Z925,Z925⟩,⟨Z1712,Z5536,Z1712,Z1712⟩,⟨(R u49 Z2577 49),(R (R Z6502 u92 92) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3857,(R Z7691 u92 92),(R (R Z166 u8 8) u12 12)⟩,⟨(R u93 Z1077 93),Z5083,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1927,Z5711,Z1927,Z1927⟩,⟨(R (R Z2811 u39 39) u56 56),(R (R Z6651 u64 64) u108 108),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨(R u103 Z335 103),Z4262,(R (R Z7801 u104 104) u108 108),(R u103 Z335 103)⟩,⟨Z1307,(R (R Z5219 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2231,Z5992,Z2231,Z2231⟩,⟨Z3043,(R (R Z6868 u64 64) u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4610 u60 60) u124 124),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1491 93),Z5366,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6210,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3357,Z7185,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,(R Z7523 u104 104),(R u65 Z29 65)⟩,⟨Z970,(R Z4848 u8 8),Z970,Z970⟩,⟨Z1759,Z5579,Z1759,Z1759⟩,⟨Z2628,(R Z6536 u99 99),Z2628,Z2628⟩⟩,⟨⟨Z194,(R (R Z3963 u60 60) u124 124),(R (R Z7722 u64 64) u92 92),Z194⟩,⟨Z1139,Z5120,Z1139,Z1139⟩,⟨(R u103 Z2019 103),Z5745,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 Z2867 120),Z6683,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4322,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1350,Z5259,Z1350,Z1350⟩,⟨(R u45 Z2312 45),Z6022,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3181 u64 64),(R Z6952 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4730,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1507 29),Z5402,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2492 49),Z6272,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3452,(R Z7248 u99 99),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R Z7546 u108 108),(R u65 Z63 65)⟩,⟨(R u24 Z996 24),(R Z4874 u8 8),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1824,Z5611,Z1824,Z1824⟩,⟨(R u113 Z2708 113),(R (R Z6576 u99 99) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z276,(R Z4028 u8 8),(R Z7745 u104 104),Z276⟩,⟨Z1164,Z5147,Z1164,Z1164⟩,⟨(R u109 Z2121 109),Z5800,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),Z6803,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4463,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1376,Z5302,Z1376,Z1376⟩,⟨(R u45 Z2330 45),(R Z6068 u99 99),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3244,(R Z7007 u99 99),Z3244,Z3244⟩⟩,⟨⟨Z776,(R Z4773 u8 8),Z776,Z776⟩,⟨(R u29 Z1555 29),Z5434,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z6376 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3496,(R Z7313 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,(R (R Z7598 u99 99) u108 108),(R u1 Z100 1)⟩,⟨Z1025,Z5062,Z1025,Z1025⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z5656,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨Z2769,(R Z6606 u104 104),Z2769,Z2769⟩⟩,⟨⟨Z297,Z4186,(R (R Z7773 u99 99) u104 104),Z297⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5192,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R Z2183 u108 108),(R (R Z5867 u60 60) u124 124),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2995 u124 124),Z6842,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z512,(R (R Z4543 u60 60) u124 124),Z512,Z512⟩,⟨Z1418,Z5328,Z1418,Z1418⟩,⟨(R u109 Z2363 109),Z6132,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3319,(R Z7086 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4798 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),Z5475,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),(R Z6418 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3559,(R Z7354 u104 104),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R Z7494 u108 108),(R u1 Z16 1)⟩,⟨Z931,(R Z4827 u8 8),Z931,Z931⟩,⟨Z1734,Z5541,Z1734,Z1734⟩,⟨(R u49 Z2587 49),(R Z6510 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z174,Z3873,(R (R Z7700 u92 92) u99 99),Z174⟩,⟨Z1091,Z5090,Z1091,Z1091⟩,⟨Z1940,(R (R Z5722 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u120 Z2817 120),Z6658,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u103 Z342 103),Z4276,(R (R Z7817 u64 64) u104 104),(R u103 Z342 103)⟩,⟨Z1316,Z5230,Z1316,Z1316⟩,⟨(R Z2238 u108 108),(R Z5998 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3047 u124 124),(R Z6882 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4652,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1495 93),Z5375,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2440,Z6224,Z2440,Z2440⟩,⟨Z3382,(R Z7207 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3710,(R Z7533 u99 99),Z35⟩,⟨Z983,(R (R (R Z4856 u8 8) u60 60) u124 124),Z983,Z983⟩,⟨Z1763,Z5588,Z1763,Z1763⟩,⟨(R Z2652 u60 60),(R Z6544 u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z207 1),(R Z3987 u8 8),(R (R Z7732 u64 64) u92 92),(R u1 Z207 1)⟩,⟨(R Z1143 u88 88),Z5129,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5752,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨(R u120 (R Z2887 u104 104) 120),Z6690,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4357 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1355 u92 92),(R (R Z5265 u60 60) u124 124),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2316 109),Z6032,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3196,(R (R Z6985 u92 92) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z696,(R Z4754 u8 8),Z696,Z696⟩,⟨(R u93 Z1527 93),Z5410,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),Z6284,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3458,(R Z7259 u99 99),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R Z7556 u64 64),(R u65 Z67 65)⟩,⟨(R u24 Z1000 24),(R Z4887 u8 8),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1828,Z5618,Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R Z6584 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z283,(R (R (R Z4040 u8 8) u60 60) u124 124),(R Z7749 u108 108),Z283⟩,⟨Z1190,Z5160,Z1190,Z1190⟩,⟨Z2140,(R (R Z5814 u60 60) u124 124),Z2140,Z2140⟩,⟨Z2965,Z6812,Z2965,Z2965⟩⟩,⟨⟨Z495,Z4474,Z495,Z495⟩,⟨Z1386,(R (R Z5310 u60 60) u124 124),Z1386,Z1386⟩,⟨(R u45 Z2334 45),Z6078,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3261,(R Z7016 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R (R Z4781 u8 8) u60 60) u124 124),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1565 29),Z5443,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),Z6383,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3503,(R Z7319 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R Z7606 u104 104),(R u1 Z104 1)⟩,⟨(R Z1038 u88 88),Z5067,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z5662,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R u120 Z2774 120),(R Z6616 u104 104),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z314,Z4210,(R (R Z7777 u99 99) u108 108),Z314⟩,⟨Z1254,Z5197,Z1254,Z1254⟩,⟨Z2187,Z5956,Z2187,Z2187⟩,⟨Z2999,(R (R Z6849 u99 99) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z531,Z4551,Z531,Z531⟩,⟨(R u29 Z1471 29),Z5338,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2382,Z6148,Z2382,Z2382⟩,⟨Z3324,Z7091,Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4802 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z5497,Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z6426,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3575,(R Z7365 u99 99),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R Z7500 u64 64),(R u65 Z21 65)⟩,⟨Z936,(R Z4837 u8 8),Z936,Z936⟩,⟨Z1750,Z5554,Z1750,Z1750⟩,⟨(R u49 Z2591 49),(R Z6518 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z179,Z3878,(R (R Z7706 u92 92) u104 104),Z179⟩,⟨Z1105,Z5095,Z1105,Z1105⟩,⟨Z1968,(R (R Z5735 u60 60) u124 124),Z1968,Z1968⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6668,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4302 u60 60) u124 124),(R Z7830 u108 108),(R u103 Z346 103)⟩,⟨Z1323,Z5242,Z1323,Z1323⟩,⟨Z2243,Z6006,Z2243,Z2243⟩,⟨Z3051,Z6918,Z3051,Z3051⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4682 u60 60) u124 124),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1499 93),Z5381,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6242,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3412,(R Z7218 u99 99),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,(R (R Z7538 u64 64) u99 99),(R u1 Z39 1)⟩,⟨Z988,(R Z4862 u8 8),Z988,Z988⟩,⟨Z1789,Z5599,Z1789,Z1789⟩,⟨(R u120 Z2661 120),Z6552,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3991 u8 8),(R Z7736 u99 99),(R u65 Z232 65)⟩,⟨(R Z1147 u88 88),Z5136,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2041,Z5768,Z2041,Z2041⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z6712 u64 64),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z455,(R (R Z4409 u60 60) u124 124),Z455,Z455⟩,⟨(R Z1359 u92 92),Z5280,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2320 109),Z6048,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3208,(R Z6992 u99 99),Z3208,Z3208⟩⟩,⟨⟨Z724,(R Z4761 u8 8),Z724,Z724⟩,⟨(R u93 Z1532 93),Z5417,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2504 49),Z6350,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3464,Z7280,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R (R Z7581 u92 92) u108 108),(R u65 Z71 65)⟩,⟨Z1004,(R Z4896 u8 8),Z1004,Z1004⟩,⟨Z1832,Z5637,Z1832,Z1832⟩,⟨Z2751,(R Z6594 u99 99),Z2751,Z2751⟩⟩,⟨⟨Z289,(R Z4047 u8 8),Z7754,Z289⟩,⟨(R Z1196 u88 88),Z5176,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,Z5846,Z2156,Z2156⟩,⟨Z2979,(R (R Z6831 u92 92) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4504 u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1407 u92 92),Z5314,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2338 45),Z6088,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u120 Z3298 120),Z7039,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4785 u8 8),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1569 29),Z5459,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2522,(R Z6398 u64 64),Z2522,Z2522⟩,⟨Z3528,Z7327,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3825,Z7619,(R u65 Z125 65)⟩,⟨Z1042,Z5072,Z1042,Z1042⟩,⟨(R Z1894 u39 39),(R (R Z5690 u60 60) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2778,(R Z6630 u108 108),Z2778,Z2778⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4242 u60 60) u124 124),(R Z7784 u99 99),(R (R Z323 u8 8) u39 39)⟩,⟨Z1278,(R (R Z5205 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2197,Z5974,Z2197,Z2197⟩,⟨Z3018,(R (R Z6856 u104 104) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z539 76),Z4565,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1483 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),Z6180,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3331,(R (R Z7138 u99 99) u108 108),Z3331,Z3331⟩⟩,⟨⟨Z905,(R (R (R Z4810 u8 8) u60 60) u124 124),Z905,Z905⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5506 u60 60) u124 124),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2554 113),Z6434,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3589,(R Z7377 u108 108),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,Z7390,(R u1 Z8 1)⟩,⟨Z922,(R Z4816 u8 8),Z922,Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5527,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2574,(R Z6496 u92 92),Z2574,Z2574⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3850,(R (R Z7688 u92 92) u99 99),(R (R Z163 u8 8) u12 12)⟩,⟨Z1065,Z5079,Z1065,Z1065⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5705 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2802,(R Z6640 u108 108),Z2802,Z2802⟩⟩,⟨⟨Z332,Z4254,(R (R Z7798 u104 104) u108 108),Z332⟩,⟨(R u93 Z1293 93),Z5213,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2210,(R Z5988 u92 92),Z2210,Z2210⟩,⟨Z3038,(R Z6863 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z545 76),Z4602,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1488 93),Z5358,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6196,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3352,Z7174,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3661,(R Z7516 u92 92),(R u65 Z26 65)⟩,⟨Z967,(R Z4843 u8 8),Z967,Z967⟩,⟨Z1755,Z5572,Z1755,Z1755⟩,⟨(R u113 Z2614 113),(R (R Z6532 u64 64) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z186,Z3883,(R (R Z7713 u92 92) u108 108),Z186⟩,⟨Z1120,(R (R Z5112 u60 60) u124 124),Z1120,Z1120⟩,⟨(R Z1974 u104 104),Z5741,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2831,Z6680,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z390 80),Z4311,Z7844,(R u80 Z390 80)⟩,⟨Z1341,Z5256,Z1341,Z1341⟩,⟨(R (R Z2267 u12 12) u60 60),Z6016,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6948 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4723 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1504 29),Z5397,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2477 80),Z6256,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3427,(R (R Z7241 u92 92) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R Z7543 u104 104),(R u1 Z44 1)⟩,⟨Z993,(R Z4869 u8 8),Z993,Z993⟩,⟨Z1821,Z5606,Z1821,Z1821⟩,⟨(R Z2678 u124 124),(R (R Z6570 u99 99) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z264,(R Z4006 u8 8),(R Z7742 u104 104),Z264⟩,⟨(R u24 Z1154 24),Z5143,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2110 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2928 113),Z6793,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z477,(R (R Z4458 u60 60) u124 124),Z477,Z477⟩,⟨Z1368,Z5296,Z1368,Z1368⟩,⟨(R u109 Z2325 109),Z6062,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3237,(R (R Z7002 u99 99) u108 108),Z3237,Z3237⟩⟩,⟨⟨Z750,(R Z4769 u8 8),Z750,Z750⟩,⟨Z1552,(R (R Z5428 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u113 Z2509 113),(R Z6366 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,Z7310,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R Z7589 u104 104),(R u1 Z91 1)⟩,⟨Z1009,Z5058,Z1009,Z1009⟩,⟨Z1837,Z5652,Z1837,Z1837⟩,⟨(R u120 Z2763 120),(R (R Z6600 u64 64) u99 99),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z294,(R (R Z4178 u60 60) u124 124),(R (R Z7770 u99 99) u104 104),Z294⟩,⟨(R u24 Z1203 24),(R (R Z5184 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2179,(R (R Z5860 u60 60) u124 124),Z2179,Z2179⟩,⟨Z2992,(R Z6839 u99 99),Z2992,Z2992⟩⟩,⟨⟨Z504,Z4531,Z504,Z504⟩,⟨Z1412,(R (R Z5324 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2360 109),Z6115,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3313 u124 124),Z7082,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4792 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),Z6412,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3547,(R Z7350 u92 92),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,Z7491,(R u1 Z13 1)⟩,⟨Z926,(R Z4824 u8 8),Z926,Z926⟩,⟨Z1723,Z5537,Z1723,Z1723⟩,⟨(R u49 Z2578 49),(R (R Z6504 u92 92) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3861,(R (R (R Z7697 u92 92) u99 99) u104 104),(R (R Z167 u8 8) u12 12)⟩,⟨(R u93 Z1082 93),(R (R Z5085 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1928,(R (R Z5714 u60 60) u124 124),Z1928,Z1928⟩,⟨(R (R Z2812 u39 39) u56 56),(R (R Z6652 u64 64) u108 108),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R u103 Z336 103),Z4270,(R (R (R Z7802 u64 64) u104 104) u108 108),(R u103 Z336 103)⟩,⟨Z1309,Z5224,Z1309,Z1309⟩,⟨Z2234,(R Z5994 u99 99),Z2234,Z2234⟩,⟨Z3044,Z6871,Z3044,Z3044⟩⟩,⟨⟨Z554,Z4618,Z554,Z554⟩,⟨(R u93 Z1492 93),Z5368,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6212,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3359,Z7202,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,(R Z7524 u108 108),(R u65 Z30 65)⟩,⟨Z971,(R Z4849 u8 8),Z971,Z971⟩,⟨Z1760,Z5580,Z1760,Z1760⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6538 u104 104),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3982 u8 8),(R Z7725 u92 92),(R u1 Z195 1)⟩,⟨Z1140,(R (R Z5124 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u103 Z2023 103),Z5746,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u120 Z2868 120),Z6684,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4326,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1351,Z5261,Z1351,Z1351⟩,⟨(R u109 Z2313 109),Z6024,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3182 u64 64),Z6953,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4731,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5405 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2493 49),Z6274,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3454,(R Z7249 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R Z7547 u108 108),(R u65 Z64 65)⟩,⟨Z997,(R Z4875 u8 8),Z997,Z997⟩,⟨Z1825,(R (R Z5614 u60 60) u124 124),Z1825,Z1825⟩,⟨(R u113 Z2713 113),(R Z6578 u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z277,(R (R (R Z4037 u8 8) u60 60) u124 124),(R Z7746 u104 104),Z277⟩,⟨Z1174,Z5148,Z1174,Z1174⟩,⟨(R u109 Z2122 109),(R (R Z5804 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,(R Z6805 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z488 76),Z4466,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1380,(R (R Z5304 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u45 Z2331 45),(R Z6070 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3258,(R (R Z7009 u104 104) u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4774 u8 8),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1556 29),Z5436,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),Z6378,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,Z7314,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3800,(R Z7599 u99 99),(R u1 Z101 1)⟩,⟨Z1031,Z5063,Z1031,Z1031⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),Z5658,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨(R u120 Z2771 120),(R Z6608 u104 104),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z298,Z4190,(R (R Z7774 u99 99) u104 104),Z298⟩,⟨(R (R u24 Z1223 24) u56 56),Z5193,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R Z2184 u108 108),Z5868,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2996 u124 124),Z6845,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z524,Z4545,Z524,Z524⟩,⟨Z1424,Z5330,Z1424,Z1424⟩,⟨(R u109 Z2364 109),(R Z6136 u99 99),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3320,(R Z7087 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4799 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),(R Z6420 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3564,(R (R Z7362 u99 99) u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z7495,(R u1 Z18 1)⟩,⟨Z932,(R Z4831 u8 8),Z932,Z932⟩,⟨Z1735,Z5545,Z1735,Z1735⟩,⟨(R u49 Z2588 49),(R Z6512 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3874,(R (R Z7702 u92 92) u99 99),(R u76 Z175 76)⟩,⟨Z1095,Z5091,Z1095,Z1095⟩,⟨Z1943,Z5724,Z1943,Z1943⟩,⟨(R u120 Z2818 120),Z6660,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z343,Z4280,(R Z7821 u108 108),Z343⟩,⟨Z1317,(R (R Z5232 u60 60) u124 124),Z1317,Z1317⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6000 u104 104),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R Z3048 u124 124),(R Z6883 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4662 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1496 93),Z5376,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2446,Z6228,Z2446,Z2446⟩,⟨Z3384,(R Z7208 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R Z7534 u99 99),(R u1 Z36 1)⟩,⟨Z984,(R Z4857 u8 8),Z984,Z984⟩,⟨(R Z1786 u39 39),Z5591,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6546,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3988 u8 8),(R (R Z7733 u99 99) u104 104),(R u65 Z221 65)⟩,⟨(R Z1144 u88 88),Z5131,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5754,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6694,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4358 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1356 u92 92),Z5266,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2317 109),Z6034,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3205,(R Z6987 u92 92),Z3205,Z3205⟩⟩,⟨⟨(R u80 Z708 80),(R Z4755 u8 8),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1528 93),Z5411,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2499 49),Z6286,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3460,(R Z7262 u99 99),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,Z7559,(R u65 Z68 65)⟩,⟨(R u24 Z1001 24),(R Z4888 u8 8),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1829,(R (R Z5622 u60 60) u124 124),Z1829,Z1829⟩,⟨Z2731,(R Z6586 u99 99),Z2731,Z2731⟩⟩,⟨⟨Z285,(R Z4041 u8 8),(R Z7750 u108 108),Z285⟩,⟨Z1191,(R (R Z5162 u60 60) u124 124),Z1191,Z1191⟩,⟨Z2150,(R (R Z5815 u60 60) u124 124),Z2150,Z2150⟩,⟨(R Z2968 u60 60),Z6815,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u76 Z496 76),Z4492,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1401,(R (R Z5311 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u45 Z2335 45),Z6080,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3263,(R Z7017 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4782 u8 8),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u29 Z1566 29),Z5449,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),Z6384,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3505,(R Z7321 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3818,(R Z7612 u108 108),(R u65 Z115 65)⟩,⟨(R Z1039 u92 92),Z5068,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5669 u60 60) u124 124),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u120 Z2775 120),(R Z6620 u104 104),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z317,Z4211,(R (R Z7778 u99 99) u108 108),Z317⟩,⟨(R u29 Z1255 29),Z5198,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2188 u108 108),Z5958,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3011,(R Z6850 u99 99),Z3011,Z3011⟩⟩,⟨⟨(R Z533 u12 12),Z4553,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1472 29),Z5339,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2383 45),Z6150,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3325,Z7093,Z3325,Z3325⟩⟩,⟨⟨Z883,(R Z4803 u8 8),Z883,Z883⟩,⟨(R u24 Z1611 24),(R (R Z5500 u60 60) u124 124),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2551 113),Z6428,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3581,(R Z7367 u99 99),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R Z7512 u92 92),(R u65 Z22 65)⟩,⟨Z942,(R Z4838 u8 8),Z942,Z942⟩,⟨Z1751,(R (R Z5556 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u113 Z2602 113),(R Z6520 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3879,(R (R Z7707 u92 92) u104 104),(R u76 Z181 76)⟩,⟨(R u24 Z1107 24),(R (R Z5099 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1969,Z5736,Z1969,Z1969⟩,⟨(R u120 Z2822 120),(R Z6672 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z347,(R (R Z4303 u60 60) u124 124),(R (R Z7831 u64 64) u108 108),Z347⟩,⟨Z1327,(R (R Z5244 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2247,Z6008,Z2247,Z2247⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6923 u99 99),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4683 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z5383,Z1500,Z1500⟩,⟨(R (R Z2459 u16 16) u64 64),Z6244,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3413,(R Z7220 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,(R (R Z7539 u104 104) u108 108),(R u1 Z40 1)⟩,⟨Z989,(R Z4863 u8 8),Z989,Z989⟩,⟨(R Z1791 u39 39),Z5601,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u120 Z2666 120),Z6560,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3994 u8 8),(R Z7737 u99 99),(R u65 Z233 65)⟩,⟨Z1148,Z5137,Z1148,Z1148⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R Z5771 u60 60) u124 124),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z6722 u99 99),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z459,(R (R Z4410 u60 60) u124 124),Z459,Z459⟩,⟨Z1360,(R (R Z5282 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u109 Z2321 109),Z6050,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,(R Z6993 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z745 u16 16),(R Z4763 u8 8),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1533 93),Z5420,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),Z6352,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,Z7285,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z87,Z3771,(R Z7582 u92 92),Z87⟩,⟨Z1005,(R (R (R Z4901 u8 8) u60 60) u124 124),Z1005,Z1005⟩,⟨Z1833,(R (R Z5640 u60 60) u124 124),Z1833,Z1833⟩,⟨Z2752,(R Z6595 u99 99),Z2752,Z2752⟩⟩,⟨⟨Z290,Z4122,Z7760,Z290⟩,⟨(R Z1197 u88 88),Z5177,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2157,(R (R Z5850 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2982,(R (R Z6832 u92 92) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z500 76),Z4510,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1408 u92 92),Z5316,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2339 45),Z6092,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u120 Z3299 120),Z7054,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4787 u8 8),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1580 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),(R Z6400 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3531,Z7330,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,Z7620,(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),Z5073,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5691,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2779,(R Z6632 u108 108),Z2779,Z2779⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4243 u60 60) u124 124),(R Z7785 u99 99),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1281 93),Z5206,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,Z5976,Z2198,Z2198⟩,⟨(R Z3020 u60 60),(R Z6857 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u76 Z541 76),Z4568,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1484 93),Z5350,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z6182,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3337,(R Z7143 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z906,(R Z4811 u8 8),Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5507 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z6436,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3591,(R Z7378 u108 108),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33787 ok33787)
