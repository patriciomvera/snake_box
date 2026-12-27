import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s31676 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066497314832) (lf 936838887815643172) (lf 57349)) (node (lf 64325255864341) (lf 1008906378532012048) (lf 9076870068527682142312) (lf 64325255864341)) (node (lf 134704470319301) (lf 8265096207105371308084) (lf 134704470319301) (lf 134704470319301)) (node (lf 13577312604388730732592) (lf 1107999867945271376) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1204243) (lf 963857187447791646) (lf 1153040263003439142) (lf 1204243)) (node (lf 1466523) (lf 7527082315773431414812) (lf 1466523) (lf 1466523)) (node (lf 680011) (lf 117661435084876) (lf 680011) (lf 680011)) (node (lf 1693417238545760312) (lf 891789696731316236) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 8117414155484147122316) (lf 878307492667850806) (lf 8707746009480191049784) (lf 8117414155484147122316)) (node (lf 97926681079912863791333380) (lf 98966650126366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 1130493676355878932) (lf 843877) (lf 843877)) (node (lf 3391789) (lf 8781388847497343172622) (lf 3391789) (lf 3391789))) (node (node (lf 59926403964965) (lf 15033172035) (lf 1153055658179723332) (lf 59926403964965)) (node (lf 8707854109071898132676) (lf 112161729380396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145191) (lf 129752774836272) (lf 16175145191) (lf 16175145191)) (node (lf 3473749) (lf 891794094777827348) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2617434119) (lf 123156241842192) (lf 9002902910864219226148) (lf 2617434119)) (node (lf 65424767508531) (lf 131948912115728) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426915254343) (lf 1080963973643829302) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153054011597586640) (lf 1130534363923857512) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12147990677) (lf 918841537910636588) (lf 891820483057057840) (lf 12147990677)) (node (lf 8389107741) (lf 1134992876326420508) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 9298167937122211463254) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513899808129212) (lf 7969876222341210996748) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6509797393) (lf 1008911880586788928) (lf 9076734934150581715000) (lf 6509797393)) (node (lf 126458200121538) (lf 9298077834343338311710) (lf 126458200121538) (lf 126458200121538)) (node (lf 8929278100447367282850) (lf 1130511268676403222) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 140747018207246) (lf 3359031) (lf 3359031))) (node (node (lf 1062952877763625100) (lf 1008892084880637968) (lf 8781695123058330501190) (lf 1062952877763625100)) (node (lf 44535523156041) (lf 864786790799114286) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824868412175078228012) (lf 1130533261190987832) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3473761) (lf 9002902902068126203924) (lf 3473761) (lf 3473761)))) (node (node (node (lf 42334217805837) (lf 810737553593761820) (lf 9076861023945032040484) (lf 42334217805837)) (node (lf 1515577) (lf 14362001424) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 918839882334961728) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461525) (lf 140754334679156) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429905047) (lf 95668450951214) (lf 140750776483888) (lf 14429905047)) (node (lf 4228309039) (lf 8265105201110486532124) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 891797947766325260) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 8781587004781436207116) (lf 3482023) (lf 3482023))) (node (node (lf 10773348927598900822020) (lf 1597512) (lf 1153056756886061112) (lf 10773348927598900822020)) (node (lf 12101532530700077023300) (lf 131951999451166) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906676933) (lf 1071946881670430756) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 7969885230639977381902) (lf 3522881) (lf 3522881))) (node (node (lf 1071961176664227982) (lf 810742494416699408) (lf 9076770976141740277840) (lf 1071961176664227982)) (node (lf 62128917192777) (lf 11677581358) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 1071964473856475204) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3408241) (lf 891795194289455126) (lf 3408241) (lf 3408241)))) (node (node (node (lf 96217938911371) (lf 774708756708950046) (lf 7674728331454972461094) (lf 96217938911371)) (node (lf 499755) (lf 86871887822876) (lf 499755) (lf 499755)) (node (lf 6510288981) (lf 138551351017536) (lf 6510288981) (lf 6510288981)) (node (lf 135805928128694) (lf 1153003977374351372) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1269787) (lf 918833285130903604) (lf 1099005860212703280) (lf 1269787)) (node (lf 1153027620231151800) (lf 94568603549726) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 85221681004558) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 9076870017950147264524) (lf 3440927) (lf 3440927))) (node (node (lf 15637733541) (lf 1597518) (lf 8560262135479863541828) (lf 15637733541)) (node (lf 100344827885064449117683724) (lf 7084369473998944649260) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040927463) (lf 1062940781927301158) (lf 16040927463) (lf 16040927463)) (node (lf 3375437) (lf 8707908115977032499214) (lf 3375437) (lf 3375437))) (node (node (lf 1466419) (lf 11677319184) (lf 8781695132953935151192) (lf 1466419)) (node (lf 14430134419) (lf 7527136372163099492404) (lf 14430134419) (lf 14430134419)) (node (lf 131957436268718) (lf 1071965573368102982) (lf 131957436268718) (lf 131957436268718)) (node (lf 3473789) (lf 9002902903167637831702) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1597579) (lf 10939334672) (lf 1107975676205858852) (lf 1597579)) (node (lf 134702322573477) (lf 918839882200645648) (lf 9076870070726705397868) (lf 134702322573477)) (node (lf 119311307415701) (lf 9298167918430513791028) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363561) (lf 1044953867785797659) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161191059) (lf 1134993975838007326) (lf 1153052357631524902) (lf 14161191059)) (node (lf 2056347) (lf 8264961085922410414108) (lf 2056347) (lf 2056347)) (node (lf 1810635) (lf 14227767374) (lf 1810635) (lf 1810635)) (node (lf 2056427) (lf 1062926485121531916) (lf 2056427) (lf 2056427))) (node (node (lf 86441664369572064459407374) (lf 13087719478) (lf 7674737348549831868472) (lf 86441664369572064459407374)) (node (lf 1026937276964839618) (lf 7527136360068471586846) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1990885) (lf 1130504671472320532) (lf 1990885) (lf 1990885)) (node (lf 3522861) (lf 7674593210272011567118) (lf 3522861) (lf 3522861))) (node (node (lf 59926672416781) (lf 16912769148) (lf 8707800060372300988486) (lf 59926672416781)) (node (lf 8707854107422429315212) (lf 117659287601196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960235) (lf 135250333057072) (lf 16040960235) (lf 16040960235)) (node (lf 3408215) (lf 1098959680723877908) (lf 3408215) (lf 3408215)))) (node (node (node (lf 80396297311661228071944203) (lf 131948912074768) (lf 8560226089090658467876) (lf 80396297311661228071944203)) (node (lf 65424633159703) (lf 1008918473160097808) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 112162400469046) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577880275) (lf 140754334580840) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 1008913530458210348) (lf 1062957271447273520) (lf 1237015)) (node (lf 16980123837) (lf 7896125283639350624284) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 131956428636256) (lf 8389402717) (lf 8389402717)) (node (lf 141304224555201) (lf 9076680866765797359628) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 303139) (lf 1080971125838446656) (lf 9002983986652628320312) (lf 303139)) (node (lf 126458200121538) (lf 1080950779504345118) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047258181) (lf 140754333909014) (lf 7047258181) (lf 7047258181)) (node (lf 3178809) (lf 8560117990604973473806) (lf 3178809) (lf 3178809))) (node (node (lf 61026184060943) (lf 783713199668314128) (lf 8781713137456840015942) (lf 61026184060943)) (node (lf 53331750412361) (lf 8265006131814288850990) (lf 53331750412361) (lf 53331750412361)) (node (lf 130307900154029) (lf 140749837656120) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342691) (lf 9002983966861419020308) (lf 3342691) (lf 3342691)))) (node (node (node (lf 112710479093899) (lf 918823944650850332) (lf 1153056755543883812) (lf 112710479093899)) (node (lf 4362543157) (lf 1135039055815114768) (lf 4362543157) (lf 4362543157)) (node (lf 8191327264458147414166) (lf 1008911876090347584) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980628) (lf 639588116121894924) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 963870386419851410) (lf 95668451000366) (lf 1071971067906097200) (lf 963870386419851410)) (node (lf 12953575599) (lf 9298239962830412316700) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 1130522263121756172) (lf 14832738461) (lf 14832738461)) (node (lf 3391755) (lf 8707836057283482812428) (lf 3391755) (lf 3391755))) (node (node (lf 125906229502117) (lf 1080976071694614604) (lf 8707755023276515573828) (lf 125906229502117)) (node (lf 15772246155) (lf 783720898397323308) (lf 15772246155) (lf 15772246155)) (node (lf 15369543845) (lf 91269867372582) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 1153030365788028942) (lf 3227973) (lf 3227973))) (node (node (lf 62125695688749) (lf 918828887084204048) (lf 9003056057440805912656) (lf 62125695688749)) (node (lf 101553901283135817486237712) (lf 8265105211006091182126) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1957999) (lf 1107993268728021060) (lf 1957999) (lf 1957999)) (node (lf 3375481) (lf 1107967979624464406) (lf 3375481) (lf 3375481)))) (node (node (node (lf 95668115988618) (lf 878297595452440606) (lf 7969885243834116915238) (lf 95668115988618)) (node (lf 417835) (lf 7527046286976412385308) (lf 417835) (lf 417835)) (node (lf 123709622509781) (lf 131948912164936) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986913385) (lf 7969732107153134878732) (lf 7986913385) (lf 7986913385))) (node (node (lf 1286299) (lf 954870335466537012) (lf 1108015258624950320) (lf 1286299)) (node (lf 140750441906360) (lf 7822203200455068467230) (lf 140750441906360) (lf 140750441906360)) (node (lf 141302345490649) (lf 1130512367651176462) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195173) (lf 666610813397794830) (lf 3195173) (lf 3195173))) (node (node (lf 1908901) (lf 1135023665269669972) (lf 9076770969544670511172) (lf 1908901)) (node (lf 114912724082885) (lf 864785691287486508) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577847527) (lf 140754334040102) (lf 16577847527) (lf 16577847527)) (node (lf 3490125) (lf 9076861011850404134926) (lf 3490125) (lf 3490125))) (node (node (lf 12282405043) (lf 918833285130780688) (lf 8781713147352444665944) (lf 12282405043)) (node (lf 46734814781461) (lf 9298023803242437673012) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946281) (lf 140754334302278) (lf 62129856946281) (lf 62129856946281)) (node (lf 89620666875920) (lf 9076734915458884042774) (lf 89620666875920) (lf 89620666875920))))) (node (node (node (node (lf 2483134469) (lf 5235040272) (lf 7305793448880598712356) (lf 2483134469)) (node (lf 134702322458773) (lf 1080969471201902608) (lf 1153056760375722092) (lf 134702322458773)) (node (lf 134704470204565) (lf 138550545711156) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 1130533263338471512) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46732801187861) (lf 783720904101576748) (lf 936849882931986480) (lf 46732801187861)) (node (lf 4362575917) (lf 864776895597117468) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 16107044942) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675216444) (lf 7674674273965792755724) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 999903581552459918) (lf 918841539252813888) (lf 9002902921859335503928) (lf 999903581552459918)) (node (lf 1026937276964839618) (lf 8855301933377975222302) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1990887) (lf 1130522263658627092) (lf 1990887) (lf 1990887)) (node (lf 3178801) (lf 1153012773601722382) (lf 3178801) (lf 3178801))) (node (node (lf 90673421238059478307651596) (lf 774704900767711248) (lf 1153035867104346182) (lf 90673421238059478307651596)) (node (lf 61028331806735) (lf 131952938975276) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 17180876848) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 9002839851673342902292) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11476787339) (lf 138551552344080) (lf 9076734923155465437220) (lf 11476787339)) (node (lf 135801968418983) (lf 116553870327824) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 9298167919530025418806) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 140754334613612) (lf 2007157) (lf 2007157))) (node (node (lf 10256777031044682629126) (lf 1135001672419401772) (lf 140750642249776) (lf 10256777031044682629126)) (node (lf 12684992669) (lf 112160655638556) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 698136016963354636) (lf 6241820701) (lf 6241820701)) (node (lf 141304157438144) (lf 8560181039900245147660) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1400995) (lf 12885450816) (lf 9076843020541638803512) (lf 1400995)) (node (lf 48933703852103) (lf 8265096195010743402526) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564549) (lf 882795697320525860) (lf 7852564549) (lf 7852564549)) (node (lf 3473723) (lf 1153022669206519822) (lf 3473723) (lf 3473723))) (node (node (lf 91277957943850287122169870) (lf 918821190502694928) (lf 1153052359779008582) (lf 91277957943850287122169870)) (node (lf 53331750412305) (lf 1080959575597318190) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091597) (lf 936856485035114564) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195245) (lf 7305649325995941199894) (lf 3195245) (lf 3195245)))) (node (node (node (lf 112160656171146) (lf 963877533110681628) (lf 936839987327270950) (lf 112160656171146)) (node (lf 12416639157) (lf 6420178592157042720796) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 9298113881832055013440) (lf 1777753) (lf 1777753)) (node (lf 1135041811574325428) (lf 7969633027961332547596) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1515671) (lf 1135014320159031342) (lf 1044953867785797680) (lf 1515671)) (node (lf 12819226783) (lf 6641602572536254922782) (lf 12819226783) (lf 12819226783)) (node (lf 6510338127) (lf 1071941932861472780) (lf 6510338127) (lf 6510338127)) (node (lf 3195157) (lf 1153040261258608652) (lf 3195157) (lf 3195157))) (node (node (lf 10847144912193109418018) (lf 1135019264605519939) (lf 1153030369411907652) (lf 10847144912193109418018)) (node (lf 59928551710789) (lf 95669054717996) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047274567) (lf 1130511269750145062) (lf 7047274567) (lf 7047274567)) (node (lf 3162439) (lf 8781587005880947834894) (lf 3162439) (lf 3162439))) (node (node (lf 35737416605713) (lf 1135001672419213328) (lf 9076861048134287851600) (lf 35737416605713)) (node (lf 131956429430988) (lf 123156980039726) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856700463) (lf 936857584546742342) (lf 62129856700463) (lf 62129856700463)) (node (lf 3506553) (lf 9076626829067826954262) (lf 3506553) (lf 3506553)))) (node (node (node (lf 26939175854093) (lf 864780749256523806) (lf 7969930279830390702118) (lf 26939175854093)) (node (lf 1548459) (lf 94568469331996) (lf 1548459) (lf 1548459)) (node (lf 123159866687700) (lf 14362001480) (lf 123159866687700) (lf 123159866687700)) (node (lf 7986815033) (lf 7231871351402665394188) (lf 7986815033) (lf 7986815033))) (node (node (lf 1286173) (lf 1080971125033140276) (lf 140753461166128) (lf 1286173)) (node (lf 680003) (lf 9297942726354516951070) (lf 680003) (lf 680003)) (node (lf 141302345474257) (lf 1130531059349127182) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326245) (lf 6789077437138304417806) (lf 3326245) (lf 3326245))) (node (node (lf 7181033515) (lf 14228676692) (lf 9076843027138708570180) (lf 7181033515)) (node (lf 130305886871693) (lf 105564659515436) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781927) (lf 108862053597232) (lf 16577781927) (lf 16577781927)) (node (lf 3490127) (lf 1153052356020912142) (lf 3490127) (lf 3490127))) (node (node (lf 16308953267) (lf 1080962874132037648) (lf 9076870059731589120088) (lf 16308953267)) (node (lf 51132995510293) (lf 1135006070465953844) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856913457) (lf 1130531063778312272) (lf 62129856913457) (lf 62129856913457)) (node (lf 94568939094032) (lf 1153049058022850582) (lf 94568939094032) (lf 94568939094032))))) (node (node (node (node (lf 4630814725) (lf 116561319460880) (lf 7674737337554715590692) (lf 4630814725)) (node (lf 9002839869819446395028) (lf 5235081232) (lf 1153056760912593012) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 8265006136212335362102) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153054011731837160) (lf 140754334449752) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537312403) (lf 864785690951942188) (lf 1071957873766367280) (lf 10537312403)) (node (lf 4094074909) (lf 8855301932278463594524) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 123159530176596) (lf 2056403) (lf 2056403)) (node (lf 141304224719037) (lf 9002839847275296391180) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4362330129) (lf 954868679756505152) (lf 8560226100085774745656) (lf 4362330129)) (node (lf 47833655336967) (lf 10603790366) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925315) (lf 1130538756333289492) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 936826793187737614) (lf 3391797) (lf 3391797))) (node (node (lf 846771849111306380) (lf 85766739034128) (lf 9002983994349209714758) (lf 846771849111306380)) (node (lf 100948774286038799349235726) (lf 7084369475098456277038) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 936849887965347896) (lf 62129722466349) (lf 62129722466349)) (node (lf 3490139) (lf 8560172037099036901396) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1155085) (lf 878288799225069596) (lf 9002983975657512042532) (lf 1155085)) (node (lf 9076653869361651925158) (lf 638992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 954868679756546112) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 1108019656671526939) (lf 7852564533) (lf 7852564533))) (node (node (lf 12282159251) (lf 13087637548) (lf 1062958370958917680) (lf 12282159251)) (node (lf 1564735) (lf 7896161312436369653788) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1130494775330652172) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 1153030365653811212) (lf 3293443) (lf 3293443))) (node (node (lf 55528894341157) (lf 131954482479176) (lf 9076870042139403075640) (lf 55528894341157)) (node (lf 57729796874309) (lf 117658348077086) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 1130522264732368932) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 8560172033800502018062) (lf 3408193) (lf 3408193))) (node (node (lf 855780147877691534) (lf 1080950779503951888) (lf 8560262142076933308496) (lf 855780147877691534)) (node (lf 44535388905489) (lf 963865983540903982) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127590573) (lf 1044942876092203076) (lf 139104127590573) (lf 139104127590573)) (node (lf 3244399) (lf 747680004737122326) (lf 3244399) (lf 3244399)))) (node (node (node (lf 25840603766799) (lf 1135014318951071772) (lf 7305739406784581795878) (lf 25840603766799)) (node (lf 12953526453) (lf 711654508266242076) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348809) (lf 117660629778496) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805995245751) (lf 1152999579327774732) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1777813) (lf 864790095440904244) (lf 1108004263508508720) (lf 1777813)) (node (lf 4362543153) (lf 7895981169550786134046) (lf 4362543153) (lf 4362543153)) (node (lf 6375989279) (lf 140754333827084) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 8781713105571002810380) (lf 3490077) (lf 3490077))) (node (node (lf 15503581351) (lf 131948912164931) (lf 8781587035567761784900) (lf 15503581351)) (node (lf 59928820162573) (lf 8264952087519248678956) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927719) (lf 1130517866820010022) (lf 7449927719) (lf 7449927719)) (node (lf 3375433) (lf 8707836058382994440206) (lf 3375433) (lf 3375433))) (node (node (lf 11216124835161333678124) (lf 954858784151683088) (lf 9076897076931306881104) (lf 11216124835161333678124)) (node (lf 14430150867) (lf 7896026217641687826484) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058031) (lf 1044943975603830854) (lf 132507192058031) (lf 132507192058031)) (node (lf 3375485) (lf 9076680872263355498518) (lf 3375485) (lf 3375485)))) (node (node (node (lf 3288473613) (lf 918821190502998046) (lf 8560262118987189125158) (lf 3288473613)) (node (lf 1564843) (lf 8264925057125391384604) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 954875276826361932) (lf 761883) (lf 761883)) (node (lf 7852466233) (lf 8707610877302113878028) (lf 7852466233) (lf 7852466233))) (node (node (lf 846763051944411276) (lf 12080930868) (lf 7305793459875714990136) (lf 846763051944411276)) (node (lf 1728707) (lf 810734799580200990) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942040) (lf 1130534357884059662) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260711) (lf 9076473702282449567758) (lf 3260711) (lf 3260711))) (node (node (lf 15771984011) (lf 14362894422) (lf 9076861041537218084932) (lf 15771984011)) (node (lf 121510062301325) (lf 11543314476) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584161895) (lf 118757658394672) (lf 7584161895) (lf 7584161895)) (node (lf 3244369) (lf 738671705970737172) (lf 3244369) (lf 3244369))) (node (node (lf 31339638579237) (lf 100060390408208) (lf 1153056759033544792) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 112162266251316) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722499121) (lf 1071971070926241872) (lf 62129722499121) (lf 62129722499121)) (node (lf 107214061027344) (lf 7674593222366639472676) (lf 107214061027344) (lf 107214061027344)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105564055535632) (lf 972867685371478052) (lf 77978150488493595035746308)) (node (lf 64324987297813) (lf 1135007169977434128) (lf 9076897090125446414440) (lf 64324987297813)) (node (lf 117112149942421) (lf 116560312827956) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107241) (lf 1130538760359821392) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1543675923) (lf 1008895937332641822) (lf 9076861025044543668262) (lf 1543675923)) (node (lf 2056371) (lf 8264952078723155656732) (lf 2056371) (lf 2056371)) (node (lf 104576584825608356753915930) (lf 123158993305676) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024123) (lf 936825693676109836) (lf 1024123) (lf 1024123))) (node (node (lf 1302559) (lf 1080971125167358006) (lf 9002893914660080746552) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 7084369466302363254814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1130494775867523092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440941) (lf 1153011674090078222) (lf 3440941) (lf 3440941))) (node (node (lf 26941055082509) (lf 15033983072) (lf 1153056757691367492) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 1008900880974069804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145189) (lf 130852286480432) (lf 16175145189) (lf 16175145189)) (node (lf 3490133) (lf 936830091722620948) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4764917767) (lf 123151745310736) (lf 9076689887159191650340) (lf 4764917767)) (node (lf 31339772698647) (lf 589840) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 1135007169977581622) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896691) (lf 1099005862830047336) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295474325) (lf 94568939372588) (lf 936856480001851440) (lf 14295474325)) (node (lf 12953559221) (lf 10469572636) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 123159664394326) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 8560172032700990390284) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6510092317) (lf 1008911876090257472) (lf 1153035866164822072) (lf 6510092317)) (node (lf 14362927298) (lf 112160789856286) (lf 14362927298) (lf 14362927298)) (node (lf 1876069) (lf 1130512368188047382) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 7231952417295469838350) (lf 3408183) (lf 3408183))) (node (node (lf 1433647) (lf 1134992876326060048) (lf 9003056051943247773766) (lf 1433647)) (node (lf 53331750412365) (lf 864786791201767470) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091627) (lf 1130534360702631992) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490145) (lf 8560226080294565445652) (lf 3490145) (lf 3490145)))) (node (node (node (lf 81000833945388945089052676) (lf 878300893853155356) (lf 1153051257985663012) (lf 81000833945388945089052676)) (node (lf 35737953558581) (lf 1080987063388209168) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 8265060184905422045248) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461493) (lf 140754334695542) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488019) (lf 107214061240366) (lf 972891874627551280) (lf 100615985488019)) (node (lf 4228309023) (lf 117658213859356) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 1130512367516958732) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 9002947933666353479692) (lf 3514795) (lf 3514795))) (node (node (lf 12148121765) (lf 112155421147203) (lf 7674737355146901635140) (lf 12148121765)) (node (lf 1663051) (lf 138549069316126) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 1130537657895387172) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 8560181040999756775438) (lf 3547567) (lf 3547567))) (node (node (lf 8781505959233624260750) (lf 819749693805658128) (lf 1153040265822011472) (lf 8781505959233624260750)) (node (lf 53331750363153) (lf 8265096203806836424750) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368015970476) (lf 1130534361507938372) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3457393) (lf 936831191234248726) (lf 3457393) (lf 3457393)))) (node (node (node (lf 95668115988618) (lf 774706001822973982) (lf 7969876236634862157862) (lf 95668115988618)) (node (lf 499739) (lf 6420241642551826022428) (lf 499739) (lf 499739)) (node (lf 5973385289) (lf 112155421147208) (lf 5973385289) (lf 5973385289)) (node (lf 1112522164304265398) (lf 6789140486433576091660) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 237595) (lf 98966985883700) (lf 1108013059601662000) (lf 237595)) (node (lf 1153027620231151800) (lf 7084333437505344225310) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510288977) (lf 882790748645785614) (lf 6510288977) (lf 6510288977)) (node (lf 3473695) (lf 9076897039547911536652) (lf 3473695) (lf 3473695))) (node (node (lf 1515687) (lf 1008922871206674499) (lf 8707836088069808390212) (lf 1515687)) (node (lf 100344827939109294114947084) (lf 7822239236948668891180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577798375) (lf 1071947981182058534) (lf 16577798375) (lf 16577798375)) (node (lf 3391821) (lf 8781695092272004923406) (lf 3391821) (lf 3391821))) (node (node (lf 3691421747) (lf 819754091852234768) (lf 9003056061838852423768) (lf 3691421747)) (node (lf 16309182611) (lf 864790089736650804) (lf 16309182611) (lf 16309182611)) (node (lf 131957436235950) (lf 1130534361642156102) (lf 131957436235950) (lf 131957436235950)) (node (lf 3506557) (lf 7969930271034297679894) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335443) (lf 13086818320) (lf 140748494602276) (lf 1335443)) (node (lf 134702322573461) (lf 105558351282192) (lf 1153052362329145452) (lf 134702322573461)) (node (lf 134704738771093) (lf 123157382692916) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074449) (lf 1044953871208480856) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161207443) (lf 10940039198) (lf 1153056755678101542) (lf 14161207443)) (node (lf 9224227824150015983770) (lf 100066027552796) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056413) (lf 14362001486) (lf 2056413) (lf 2056413)) (node (lf 2072701) (lf 1098955282677366796) (lf 2072701) (lf 2072701))) (node (node (lf 855771350710796430) (lf 107215269199936) (lf 7969885253729721565240) (lf 855771350710796430)) (node (lf 116561924366530) (lf 864777995108745246) (lf 116561924366530) (lf 116561924366530)) (node (lf 1876163) (lf 1130511268542185492) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 7969741115451901263886) (lf 3359023) (lf 3359023))) (node (node (lf 59926403915789) (lf 16912449603) (lf 8781587036667273412678) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 8855446056262632734764) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 138005219033136) (lf 15906726091) (lf 15906726091)) (node (lf 3424599) (lf 140747420860436) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597722763) (lf 131954482479120) (lf 8707800041680603316260) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 1080976068271767568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 1080963973643878454) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 1071986464089030764) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836371463) (lf 1080958479508570156) (lf 1071964470836232240) (lf 47830836371463)) (node (lf 12685058221) (lf 8265060165114212745244) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 138553498501216) (lf 6510321693) (lf 6510321693)) (node (lf 141303419248833) (lf 1153029266142167052) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 319523) (lf 1135012670153392192) (lf 9076770962947600744504) (lf 319523)) (node (lf 44535120453701) (lf 1134993975838097438) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 747687708499165220) (lf 7047258149) (lf 7047258149)) (node (lf 3277113) (lf 8781478919489890746382) (lf 3277113) (lf 3277113))) (node (node (lf 61026049777679) (lf 810734797835190288) (lf 9003074066341757288518) (lf 61026049777679)) (node (lf 62127843434569) (lf 8855301942174068244526) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091621) (lf 140754334187576) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178857) (lf 9076861015148939018260) (lf 3178857) (lf 3178857)))) (node (node (node (lf 112711552835723) (lf 918841536836894748) (lf 828753594659766310) (lf 112711552835723)) (node (lf 1405158271937331252) (lf 16107044880) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9076798002144061571222) (lf 1135012667535769664) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980596) (lf 7231763265011608305676) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237141) (lf 107214061289518) (lf 1098992666072973360) (lf 1237141)) (node (lf 12953575583) (lf 131951865233436) (lf 12953575583) (lf 12953575583)) (node (lf 16980353181) (lf 1044920335097200652) (lf 16980353181) (lf 16980353181)) (node (lf 3244301) (lf 8781623033578455236620) (lf 3244301) (lf 3244301))) (node (node (lf 1026919682631049378) (lf 1080976068271767619) (lf 8781541999571487998020) (lf 1026919682631049378)) (node (lf 1053954476615417994) (lf 7822203208151649861676) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9003074085041038983332) (lf 137999849750566) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260741) (lf 7969930266636251168782) (lf 3260741) (lf 3260741))) (node (node (lf 35737416622097) (lf 954857684640038928) (lf 9076843033735778336848) (lf 35737416622097)) (node (lf 132506252353741) (lf 8855401021365870575662) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856929871) (lf 1130538759554515012) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408249) (lf 7305739397988488773654) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11678236815) (lf 810737553727979550) (lf 8560181054193896308774) (lf 11678236815)) (node (lf 94905178124558540946620442) (lf 7895981168451274506268) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14564384981) (lf 138546787237960) (lf 14564384981) (lf 14564384981)) (node (lf 7986913369) (lf 8707601870102859120652) (lf 7986913369) (lf 7986913369))) (node (node (lf 1302683) (lf 1008905283517022260) (lf 140753326932016) (lf 1302683)) (node (lf 565315) (lf 7895990176750040891422) (lf 565315) (lf 565315)) (node (lf 141302345490641) (lf 936833944174329870) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227941) (lf 9002677718788222386190) (lf 3227941) (lf 3227941))) (node (node (lf 1908921) (lf 1135023662652096579) (lf 1153040265016705092) (lf 1908921)) (node (lf 130306155323595) (lf 7822284272944942678060) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911047) (lf 138001057775664) (lf 16040911047) (lf 16040911047)) (node (lf 3359055) (lf 1153051256509267982) (lf 3359055) (lf 3359055))) (node (node (lf 12148170899) (lf 98961281417232) (lf 9003074076237361938520) (lf 12148170899)) (node (lf 64327403610181) (lf 105565196386356) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946257) (lf 972891879123910736) (lf 62129856946257) (lf 62129856946257)) (node (lf 107212852920336) (lf 8560262110191096102934) (lf 107212852920336) (lf 107212852920336))))) (node (node (node (node (lf 4630618117) (lf 13086867472) (lf 7674728330355460833316) (lf 4630618117)) (node (lf 6936804533563976614036) (lf 1135012667535654928) (lf 9076897093423981297774) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 864791188845625398) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347153) (lf 1130534362850115672) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10182981046450943836164) (lf 878297596391964716) (lf 972878680487821360) (lf 10182981046450943836164)) (node (lf 4362575901) (lf 7822284264148849655836) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 16912449614) (lf 2056415) (lf 2056415)) (node (lf 14020088513050138345532) (lf 7969822179145682452492) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2080612369) (lf 105564055650368) (lf 9076689898154307928120) (lf 2080612369)) (node (lf 1630279) (lf 9298023791147809767454) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 1044920335634071572) (lf 1892547) (lf 1892547)) (node (lf 3211569) (lf 828740400520232974) (lf 3211569) (lf 3211569))) (node (node (lf 90673421238057828838834188) (lf 783712100156669968) (lf 8560262136579375169606) (lf 90673421238057828838834188)) (node (lf 43435743043599) (lf 138550008840236) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792478765) (lf 17181925424) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391835) (lf 7305793440084505690132) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13624270987) (lf 1335312) (lf 1153035864822644772) (lf 13624270987)) (node (lf 135802505322663) (lf 123151745400848) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 123157516910646) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852679221) (lf 1130537662861443182) (lf 7852679221) (lf 7852679221))) (node (node (lf 10256777044238822162438) (lf 1135014320024813612) (lf 936857579513495600) (lf 10256777044238822162438)) (node (lf 16980091053) (lf 1008892084881047580) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 698139315498287116) (lf 8389369933) (lf 8389369933)) (node (lf 1157563658807279808) (lf 8707754992490189996044) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1466531) (lf 13087801408) (lf 1153049060304551992) (lf 1466531)) (node (lf 57729796874311) (lf 9298113863140357341214) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 891802896575283236) (lf 7852564517) (lf 7852564517)) (node (lf 3506491) (lf 7305793436785970806798) (lf 3506491) (lf 3506491))) (node (node (lf 91277957943850287122137102) (lf 86866653331472) (lf 9076897071433748742214) (lf 91277957943850287122137102)) (node (lf 62127843434513) (lf 1135002771931070510) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091565) (lf 1130517868833275972) (lf 139104396091565) (lf 139104396091565)) (node (lf 3244397) (lf 7674584207470803320854) (lf 3244397) (lf 3244397)))) (node (node (node (lf 112161729912970) (lf 1008913529384468508) (lf 972868784883105830) (lf 112161729912970)) (node (lf 12953526455) (lf 7084261378811794538524) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 116561118134336) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 8559928838321111941132) (lf 2023543) (lf 2023543))) (node (node (lf 1777815) (lf 11678277678) (lf 1062968266563715120) (lf 1777815)) (node (lf 864796144030826654) (lf 7084324430306089467934) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338079) (lf 1098963530625744908) (lf 6510338079) (lf 6510338079)) (node (lf 3277077) (lf 9003056020057410568204) (lf 3277077) (lf 3277077))) (node (node (lf 10847144907794593103878) (lf 13690830915) (lf 7969930296323065118788) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 7084360466799689891884) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274535) (lf 891803996086911014) (lf 7047274535) (lf 7047274535)) (node (lf 3260743) (lf 9076734911060837531662) (lf 3260743) (lf 3260743))) (node (node (lf 62126769446957) (lf 11543085072) (lf 1153051260938453072) (lf 62126769446957)) (node (lf 16107962577) (lf 131953073193006) (lf 16107962577) (lf 16107962577)) (node (lf 61029808201775) (lf 1130517868967493702) (lf 61029808201775) (lf 61029808201775)) (node (lf 3539321) (lf 7305793441184017317910) (lf 3539321) (lf 3539321)))) (node (node (node (lf 3288473615) (lf 864777994370547742) (lf 8560226090190170095654) (lf 3288473615)) (node (lf 1548443) (lf 7084333436405832597532) (lf 1548443) (lf 1548443)) (node (lf 778333) (lf 15033172040) (lf 778333) (lf 778333)) (node (lf 7986683961) (lf 7305658327697637818380) (lf 7986683961) (lf 7986683961))) (node (node (lf 1946329101) (lf 1135006073083625524) (lf 1108019656671526960) (lf 1946329101)) (node (lf 1614019) (lf 95668115193886) (lf 1614019) (lf 1614019)) (node (lf 141302345441489) (lf 1062934733740933134) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162407) (lf 7305586271203111387150) (lf 3162407) (lf 3162407))) (node (node (lf 11745468587) (lf 1008923977362178134) (lf 1153049061109858372) (lf 11745468587)) (node (lf 130306155323589) (lf 918828887084433452) (lf 130306155323589) (lf 130306155323589)) (node (lf 15503777959) (lf 138001997414448) (lf 15503777959) (lf 15503777959)) (node (lf 3539279) (lf 9076897040647423164430) (lf 3539279) (lf 3539279))) (node (node (lf 16308920467) (lf 1135006070465789968) (lf 1153052360986968152) (lf 16308920467)) (node (lf 64327135043605) (lf 12080185396) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856716849) (lf 1062963871671484496) (lf 62129856716849) (lf 62129856716849)) (node (lf 94562496643088) (lf 9076861016248450646038) (lf 94562496643088) (lf 94562496643088))))) (node (node (node (node (lf 1543626759) (lf 117653516083216) (lf 7969885242734605287460) (lf 1543626759)) (node (lf 9002857884217955877012) (lf 116553870278672) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 9298023804341949300790) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587536) (lf 1062977065811017832) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12147925139) (lf 878307491996762156) (lf 1098979471933243440) (lf 12147925139)) (node (lf 8389107765) (lf 9298023790048298139676) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 9298239993616737894484) (lf 1728667) (lf 1728667)) (node (lf 141304224653501) (lf 9076626823570268815372) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6509813777) (lf 954870336271843392) (lf 8707800052675719594040) (lf 6509813777)) (node (lf 98531217785703672605851654) (lf 7896125284738862252062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 140747891441684) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 972855590743572494) (lf 3424565) (lf 3424565))) (node (node (lf 1062952877763674276) (lf 918820090991050768) (lf 9076770970644182138950) (lf 1062952877763674276)) (node (lf 100949364644900102929465358) (lf 819750794525327406) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792233005) (lf 1130517868027969592) (lf 68726792233005) (lf 68726792233005)) (node (lf 3318163) (lf 7674737328758622568468) (lf 3318163) (lf 3318163)))) (node (node (node (lf 24740957921293) (lf 878296495806578716) (lf 9076770951952484466724) (lf 24740957921293)) (node (lf 9076653869361651925142) (lf 1008922871206674448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 963875879145504832) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852433461) (lf 1108019657007087732) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429642899) (lf 810743601377476654) (lf 1071965570347876400) (lf 14429642899)) (node (lf 4362592311) (lf 8855392004271011168284) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 85221546786828) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 7969930265536739541004) (lf 3350935) (lf 3350935))) (node (node (lf 10773132750418740527108) (lf 138546787188803) (lf 1153052358839484472) (lf 10773132750418740527108)) (node (lf 57730333745221) (lf 9298167906335885885470) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 1044925283906158628) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 9002893891570336563214) (lf 3440961) (lf 3440961))) (node (node (lf 1071961176664260774) (lf 1134993975837704208) (lf 8707836094666878156880) (lf 1071961176664260774)) (node (lf 62128917192781) (lf 1008901980485697582) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127393965) (lf 1130531062973005892) (lf 139104127393965) (lf 139104127393965)) (node (lf 3285391) (lf 7969741119849947774998) (lf 3285391) (lf 3285391)))) (node (node (node (lf 43432789811215) (lf 10940022812) (lf 7674674288259443916838) (lf 43432789811215)) (node (lf 1515701) (lf 7822131141761518780444) (lf 1515701) (lf 1515701)) (node (lf 6510288983) (lf 9298167925027583557696) (lf 6510288983) (lf 6510288983)) (node (lf 135805189939383) (lf 1153002877862707212) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14564139157) (lf 864790088998453300) (lf 140751984590896) (lf 14564139157)) (node (lf 11806208975238779568176) (lf 8264916051025648255006) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321431) (lf 738675560569667598) (lf 15101321431) (lf 15101321431)) (node (lf 3522845) (lf 9003074034455920082956) (lf 3522845) (lf 3522845))) (node (node (lf 15503646887) (lf 131954482479182) (lf 9002947964452679057476) (lf 15503646887)) (node (lf 59928551661581) (lf 8855247897879028072492) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798663) (lf 1130522264866586662) (lf 7986798663) (lf 7986798663)) (node (lf 3408201) (lf 8781623034677966864398) (lf 3408201) (lf 3408201))) (node (node (lf 11216124826914795126800) (lf 1008901980485435408) (lf 1153055658985029712) (lf 11216124826914795126800)) (node (lf 16309199059) (lf 8264961099116549947444) (lf 16309199059) (lf 16309199059)) (node (lf 131957436268774) (lf 1130531063107223622) (lf 131957436268774) (lf 131957436268774)) (node (lf 3391869) (lf 7674737329858134196246) (lf 3391869) (lf 3391869)))) (node (node (node (lf 5435957261) (lf 918841536971112478) (lf 8707836071577133973542) (lf 5435957261)) (node (lf 1564827) (lf 8855220867485170778140) (lf 1564827) (lf 1564827)) (node (lf 778323) (lf 963882476215320652) (lf 778323) (lf 778323)) (node (lf 7047159865) (lf 1153012773467504652) (lf 7047159865) (lf 7047159865))) (node (node (lf 990878240020267148) (lf 12080144436) (lf 7674728341350577111096) (lf 990878240020267148)) (node (lf 46734412161093) (lf 7822230222052832739358) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942032) (lf 1130538755930636302) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309863) (lf 1153003977508569102) (lf 3309863) (lf 3309863))) (node (node (lf 1417261) (lf 1135030262339436640) (lf 1153051260133146692) (lf 1417261)) (node (lf 130306155323533) (lf 918828887218683948) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047274569) (lf 138003205521456) (lf 7047274569) (lf 7047274569)) (node (lf 3375445) (lf 7674584206371291693076) (lf 3375445) (lf 3375445))) (node (node (lf 64324987412501) (lf 918834384642424848) (lf 8781713156148537688168) (lf 64324987412501)) (node (lf 102762974708232082422267924) (lf 954862082686828596) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129454063665) (lf 1071971068778758224) (lf 62129454063665) (lf 62129454063665)) (node (lf 98966985670672) (lf 828752495148138532) (lf 98966985670672) (lf 98966985670672)))))) (node (node (node (node (node (lf 1204363) (lf 105557613084688) (lf 1044925280483147812) (lf 1204363)) (node (lf 93091568025198314593337380) (lf 12214255632) (lf 1153055660595642472) (lf 93091568025198314593337380)) (node (lf 134704470319253) (lf 8265105214304626065460) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303419363565) (lf 140751447654427) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10134659219) (lf 1008913529518686238) (lf 1153051258119880742) (lf 10134659219)) (node (lf 1400987) (lf 9297969746852769595420) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 131955086458956) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 972854491231944716) (lf 2072827) (lf 2072827))) (node (node (lf 2080563215) (lf 12215148598) (lf 9076680890955053170744) (lf 2080563215)) (node (lf 97926681115943859833552900) (lf 8264961087021922041886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 85222083657748) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 747675606690611214) (lf 3457325) (lf 3457325))) (node (node (lf 59926672416805) (lf 1135039058432458864) (lf 7969930297422576746566) (lf 59926672416805)) (node (lf 8707800064226900869260) (lf 116559775957036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131957033582820) (lf 134150821412912) (lf 131957033582820) (lf 131957033582820)) (node (lf 3539285) (lf 972858889278455828) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4765048839) (lf 123158389325840) (lf 1153030367264423972) (lf 4765048839)) (node (lf 65424767508519) (lf 112155421147152) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 12214403126) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662547) (lf 1130537662458789992) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295670933) (lf 107213927071788) (lf 972885277557686320) (lf 14295670933)) (node (lf 12953559213) (lf 918820091125661724) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 131955757547606) (lf 6510321749) (lf 6510321749)) (node (lf 141304224686305) (lf 8707745985290935238668) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6510092305) (lf 1008913531800387648) (lf 8560262128882793775160) (lf 6510092305)) (node (lf 15436669122) (lf 963857187447881758) (lf 15436669122) (lf 15436669122)) (node (lf 7315726437) (lf 1130531059885998102) (lf 7315726437) (lf 7315726437)) (node (lf 3424567) (lf 7674674275065304383502) (lf 3424567) (lf 3424567))) (node (node (lf 26941189316623) (lf 10469212176) (lf 9076843028238220197958) (lf 26941189316623)) (node (lf 62127843434573) (lf 7822284274044454305838) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873101) (lf 1130537659237564472) (lf 132507057873101) (lf 132507057873101)) (node (lf 3514795) (lf 9076734914359372414996) (lf 3514795) (lf 3514795)))) (node (node (node (lf 81000834017446539126980612) (lf 864780749122306076) (lf 1153052357497307172) (lf 81000834017446539126980612)) (node (lf 3825655861) (lf 1135030259721961488) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 112163071557696) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664330421) (lf 6051171644292049518604) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532435) (lf 918829992434565166) (lf 1044949469739221040) (lf 118208171532435)) (node (lf 4228243487) (lf 9298167905236374257692) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 936833944040112140) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 9076734909961325903884) (lf 3547567) (lf 3547567))) (node (node (lf 15369347237) (lf 954875276826345539) (lf 7969885260326791331908) (lf 15369347237)) (node (lf 5302231115) (lf 6715398563727063498796) (lf 5302231115) (lf 5302231115)) (node (lf 16443547845) (lf 140748495478820) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 9002902898769591320590) (lf 3178821) (lf 3178821))) (node (node (lf 35737416622125) (lf 864785690750451728) (lf 8707908152260916215888) (lf 35737416622125)) (node (lf 62127843385361) (lf 8855392014166615818286) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298226494919463764140) (lf 1130537660042870852) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3482023) (lf 972859988790083606) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10604372106) (lf 878296495940796446) (lf 1153029267886997542) (lf 10604372106)) (node (lf 516147) (lf 7084324429206577840156) (lf 516147) (lf 516147)) (node (lf 6510288969) (lf 1080976068271767624) (lf 6510288969) (lf 6510288969)) (node (lf 135805122822326) (lf 7305649320498383061004) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 253979) (lf 98961281540148) (lf 1071986461069115440) (lf 253979)) (node (lf 140750441922748) (lf 7527055295275178770462) (lf 140750441922748) (lf 140750441922748)) (node (lf 12986944728738600517712) (lf 882783600545136654) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277089) (lf 1153055654421626892) (lf 3277089) (lf 3277089))) (node (node (lf 1908903) (lf 1008922877850550356) (lf 8781623064364780814404) (lf 1908903)) (node (lf 100344827939107644646129676) (lf 8264961094718503436332) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257863) (lf 1130537658029604902) (lf 15638257863) (lf 15638257863)) (node (lf 3440973) (lf 9003056021156922195982) (lf 3440973) (lf 3440973))) (node (node (lf 3557187603) (lf 864790088797028368) (lf 9076843038133824847960) (lf 3557187603)) (node (lf 8929188018558074372242) (lf 7822284277342989189172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 131407344877742) (lf 1130537660177088582) (lf 131407344877742) (lf 131407344877742)) (node (lf 3539325) (lf 8560226081394077073430) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 106663500726410) (lf 112155286855696) (lf 7674674287159932289060) (lf 106663500726410)) (node (lf 134702859460773) (lf 954868679756480528) (lf 9076897092324469669996) (lf 134702859460773)) (node (lf 134705007206597) (lf 9298239976024551850036) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363537) (lf 1044953869060997208) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7748434236364146507923) (lf 10603749406) (lf 882806686598234160) (lf 7748434236364146507923)) (node (lf 1548349) (lf 864776895194464284) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 1135030259721961550) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347548) (lf 140746883989516) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 999886538786652302) (lf 918839888039215168) (lf 8560181064089500958776) (lf 999886538786652302)) (node (lf 125358017388738) (lf 7822284265248361283614) (lf 125358017388738) (lf 125358017388738)) (node (lf 1876131) (lf 891797948303196180) (lf 1876131) (lf 1876131)) (node (lf 3506479) (lf 8560036925811680657422) (lf 3506479) (lf 3506479))) (node (node (lf 90671650296583557193433100) (lf 16913031292) (lf 9002947965552190685254) (lf 90671650296583557193433100)) (node (lf 61028331806791) (lf 9298167914032467279916) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943819) (lf 17180262427) (lf 16040943819) (lf 16040943819)) (node (lf 3473751) (lf 7305739396888977145876) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11476770955) (lf 138549404860432) (lf 8781587017975575740452) (lf 11476770955)) (node (lf 135802102669479) (lf 1135019264605519888) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 12214452278) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16309182643) (lf 1130534364192292972) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 1080971124496269356) (lf 1098986069003108400) (lf 47832447049751)) (node (lf 12685058205) (lf 8855355975473992138780) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 138554572243056) (lf 6241820749) (lf 6241820749)) (node (lf 141304157569248) (lf 7674737324360576057356) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1351843) (lf 1135012667535679552) (lf 1153040264211398712) (lf 1351843)) (node (lf 48933166964805) (lf 10603839518) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 90170355744804) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 9002839848374808018958) (lf 3359035) (lf 3359035))) (node (node (lf 91276186993368266130636814) (lf 864777994168942608) (lf 9076861042636729712710) (lf 91276186993368266130636814)) (node (lf 44535523123217) (lf 105564793733166) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057823949) (lf 891820488761327684) (lf 132507057823949) (lf 132507057823949)) (node (lf 3211625) (lf 9076870022348193775636) (lf 3211625) (lf 3211625)))) (node (node (node (lf 112711552966797) (lf 107212853329948) (lf 882796790993518630) (lf 112711552966797)) (node (lf 106115288719541) (lf 16912449552) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076770979996205891734) (lf 12885540928) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041812513849524) (lf 7305550241306580729868) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12416376981) (lf 1008901984982138926) (lf 1107999865461932080) (lf 12416376981)) (node (lf 12819292335) (lf 138548935098396) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 1130531059214909452) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 9002983962463372509196) (lf 3260685) (lf 3260685))) (node (node (lf 1368103) (lf 1080976073842098252) (lf 9002902928456405270596) (lf 1368103)) (node (lf 1679437) (lf 8264925065921484406828) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 1130504672680280102) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 8560226076996030562318) (lf 3293509) (lf 3293509))) (node (node (lf 62126769446959) (lf 1008900880973791248) (lf 8781713142954398154832) (lf 62126769446959)) (node (lf 15034097868) (lf 117659421818926) (lf 15034097868) (lf 15034097868)) (node (lf 62129856929839) (lf 140750642962500) (lf 62129856929839) (lf 62129856929839)) (node (lf 3424633) (lf 7674674279463350894614) (lf 3424633) (lf 3424633)))) (node (node (node (lf 95668115988618) (lf 810734798842003486) (lf 9002902911963730853926) (lf 95668115988618)) (node (lf 1564861) (lf 8264916049926136627228) (lf 1564861) (lf 1564861)) (node (lf 15101272279) (lf 639048) (lf 15101272279) (lf 15101272279)) (node (lf 7986913337) (lf 9002749775282748817420) (lf 7986913337) (lf 7986913337))) (node (node (lf 1269907) (lf 1008905279020490804) (lf 1099009158747635760) (lf 1269907)) (node (lf 581699) (lf 8264925058224903012382) (lf 581699) (lf 581699)) (node (lf 123709890961617) (lf 1130517865209397262) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260709) (lf 6124994650483552600078) (lf 3260709) (lf 3260709))) (node (node (lf 127555698213028) (lf 1135023667417153620) (lf 8707908145663846449220) (lf 127555698213028)) (node (lf 114912724082829) (lf 8265006130714777223212) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911015) (lf 107762541953072) (lf 16040911015) (lf 16040911015)) (node (lf 3408207) (lf 9003083042754686468110) (lf 3408207) (lf 3408207))) (node (node (lf 16308936883) (lf 954862082686615568) (lf 9076861052532334362712) (lf 16308936883)) (node (lf 48933972254741) (lf 1008905279020531764) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946225) (lf 1130522267685158992) (lf 62129856946225) (lf 62129856946225)) (node (lf 89620801110032) (lf 9002983967960930648086) (lf 89620801110032) (lf 89620801110032))))) (node (node (node (node (lf 2483200005) (lf 116559171977232) (lf 7969876235535350530084) (lf 2483200005)) (node (lf 9002857885867424759972) (lf 12885426192) (lf 1153055660998295662) (lf 9002857885867424759972)) (node (lf 8117540287063797563540) (lf 7527136373262611120182) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419314385) (lf 1130537661385048152) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10182981059645083369476) (lf 810742501865848876) (lf 1044936275599491120) (lf 10182981059645083369476)) (node (lf 8389140541) (lf 7896071240443822080028) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 117661971955796) (lf 1826971) (lf 1826971)) (node (lf 114852565098911132447113276) (lf 8560117989505461846028) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4362330141) (lf 107215269249088) (lf 1153030368606601272) (lf 4362330141)) (node (lf 47834058006599) (lf 105563719991326) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892515) (lf 1130531059751780372) (lf 1892515) (lf 1892515)) (node (lf 3244337) (lf 882783596853985294) (lf 3244337) (lf 3244337))) (node (node (lf 90673421238059478307602444) (lf 810733698323546128) (lf 8707836089169320017990) (lf 90673421238059478307602444)) (node (lf 52232104501263) (lf 8264952088618760306734) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727060930637) (lf 1130511270958104632) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440987) (lf 7674728321559367811092) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13624500363) (lf 548880) (lf 8560262117887677497380) (lf 13624500363)) (node (lf 135801968320663) (lf 131948912164880) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881991) (lf 131953610063926) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566549) (lf 1130538762373087342) (lf 8389566549) (lf 8389566549))) (node (node (lf 10256777044239291965446) (lf 11544059948) (lf 972886377069330480) (lf 10256777044239291965446)) (node (lf 16980091037) (lf 1080949679992717340) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 738675560435449868) (lf 6241755165) (lf 6241755165)) (node (lf 141303352131776) (lf 9002902897670079692812) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1351717) (lf 112163272884296) (lf 9076861034940148318264) (lf 1351717)) (node (lf 57730333745223) (lf 116558836432926) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 1130512369127571492) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 7674728318260832927758) (lf 3350935) (lf 3350935))) (node (node (lf 96218744414351) (lf 954849988058529808) (lf 1153055658313941062) (lf 96218744414351)) (node (lf 53331750395977) (lf 11677532206) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057627309) (lf 972885282054144068) (lf 132507057627309) (lf 132507057627309)) (node (lf 3342701) (lf 7969732112650693017622) (lf 3342701) (lf 3342701)))) (node (node (node (lf 112161730035853) (lf 1080953531236483100) (lf 1107976775717486630) (lf 112161730035853)) (node (lf 1515703) (lf 711654507863588892) (lf 1515703) (lf 1515703)) (node (lf 48934106603593) (lf 8265105220901695832128) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986896983) (lf 8707502790911056789516) (lf 7986896983) (lf 7986896983))) (node (node (lf 14564139159) (lf 11677491246) (lf 1071975465952673840) (lf 14564139159)) (node (lf 1581121) (lf 7527046288075924013086) (lf 1581121) (lf 1581121)) (node (lf 6376054863) (lf 1130538755796418572) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 9076842996352382992396) (lf 3277079) (lf 3277079))) (node (node (lf 10847144912192639614982) (lf 13691805772) (lf 8560226106682844512324) (lf 10847144912192639614982)) (node (lf 59928820162629) (lf 810742495758942252) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986864231) (lf 1130512369261789222) (lf 7986864231) (lf 7986864231)) (node (lf 3293511) (lf 1153035863346249742) (lf 3293511) (lf 3293511))) (node (node (lf 62125695672337) (lf 864786790262095888) (lf 9003083079038570184784) (lf 62125695672337)) (node (lf 131956429430988) (lf 138550143057966) (lf 131956429430988) (lf 131956429430988)) (node (lf 110620845065368920025317422) (lf 972886381565771846) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3187075) (lf 7969876227838769135638) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5435957263) (lf 878307491057238046) (lf 8707800042780114944038) (lf 5435957263)) (node (lf 2056381) (lf 783712102304301084) (lf 2056381) (lf 2056381)) (node (lf 761939) (lf 16107044936) (lf 761939) (lf 761939)) (node (lf 7852597337) (lf 7674593209172499939340) (lf 7852597337) (lf 7852597337))) (node (node (lf 85837127663780156267462668) (lf 1135006070465912884) (lf 140753863868464) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 7084360459103108497438) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005191888) (lf 1071941932995690510) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211559) (lf 7674521152677973508110) (lf 3211559) (lf 3211559))) (node (node (lf 11611234443) (lf 1080981571400237142) (lf 8781713136357328388164) (lf 11611234443)) (node (lf 114912724033677) (lf 94563235069996) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266164902) (lf 114359611818032) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178833) (lf 1153055654555844622) (lf 3178833) (lf 3178833))) (node (node (lf 8929043885775664726162) (lf 12080021520) (lf 9076897081329353392216) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 8855355988668131672116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695761) (lf 1130533262801600592) (lf 62129722695761) (lf 62129722695761)) (node (lf 107213926793232) (lf 9076897045045469675542) (lf 107213926793232) (lf 107213926793232))))) (node (node (node (node (lf 2617368583) (lf 117660831105040) (lf 8560181053094384680996) (lf 2617368583)) (node (lf 9002857885867424645268) (lf 117653516124176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834291348) (lf 105565330604086) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153054011731837136) (lf 1130533264412213352) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14295408787) (lf 107213927022636) (lf 1107986671322202160) (lf 14295408787)) (node (lf 4094009373) (lf 105563585773596) (lf 4094009373) (lf 4094009373)) (node (lf 2056395) (lf 131955623329876) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131228) (lf 7305793435686459179020) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6510092319) (lf 963875884313002048) (lf 8781587028970692018232) (lf 6510092319)) (node (lf 98531217821732469624815622) (lf 8265060166213724373022) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 140754333892628) (lf 1990851) (lf 1990851)) (node (lf 3473717) (lf 1071934784022118414) (lf 3473717) (lf 3473717))) (node (node (lf 1062944631225090188) (lf 85767141687312) (lf 1153040265150922822) (lf 1062944631225090188)) (node (lf 100949364644900102929432590) (lf 8264961095818015064110) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824881924623630630988) (lf 1130522266074546232) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3375457) (lf 7969885233938512265236) (lf 3375457) (lf 3375457)))) (node (node (node (lf 42333143965709) (lf 783715955829489692) (lf 1153040262869221412) (lf 42333143965709)) (node (lf 9076626847213796245654) (lf 1135023662652096528) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 1008911876090298432) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329169461) (lf 1130538762775740532) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282224791) (lf 819750800632234030) (lf 1098987168514752560) (lf 12282224791)) (node (lf 4362592303) (lf 9298113862040845713436) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 828747552983023628) (lf 16980386013) (lf 16980386013)) (node (lf 3416479) (lf 8560226075896518934540) (lf 3416479) (lf 3416479))) (node (node (lf 10773348927599370608674) (lf 1335368) (lf 9076897063737167347768) (lf 10773348927599370608674)) (node (lf 57730333810761) (lf 123155906297886) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241445) (lf 1130531060825522212) (lf 15638241445) (lf 15638241445)) (node (lf 3473729) (lf 9076680867865308987406) (lf 3473729) (lf 3473729))) (node (node (lf 1071952929991475342) (lf 10603446288) (lf 8781623070961850581072) (lf 1071952929991475342)) (node (lf 53331750395921) (lf 1080959575597367342) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368016167116) (lf 1062957274601717828) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3342703) (lf 1153012774138593302) (lf 3342703) (lf 3342703)))) (node (node (node (lf 43433863553039) (lf 10469531676) (lf 7969822193439333613606) (lf 43433863553039)) (node (lf 1581241) (lf 8264852999531353325596) (lf 1581241) (lf 1581241)) (node (lf 5973401673) (lf 123158187999296) (lf 5973401673) (lf 5973401673)) (node (lf 135805928259798) (lf 7674521151578461880332) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1777849) (lf 98966985834548) (lf 1062977062656868400) (lf 1777849)) (node (lf 141300197744825) (lf 8855211861385427648542) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321375) (lf 747682759824424974) (lf 15101321375) (lf 15101321375)) (node (lf 3359007) (lf 9076861010750892507148) (lf 3359007) (lf 3359007))) (node (node (lf 1035927981531652258) (lf 138546787237955) (lf 9076734940747651481668) (lf 1035927981531652258)) (node (lf 100344827939109294114947140) (lf 9297969755648862617644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798631) (lf 1044926383417786406) (lf 7986798631) (lf 7986798631)) (node (lf 3424585) (lf 9002983963562884136974) (lf 3424585) (lf 3424585))) (node (node (lf 11216124835161333678096) (lf 1080959575597105168) (lf 1153056758496673872) (lf 11216124835161333678096)) (node (lf 14295916691) (lf 100067638165556) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913796782) (lf 1062958374113345606) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3416479) (lf 7969885235038023893014) (lf 3416479) (lf 3416479)))) (node (node (node (lf 44533509398541) (lf 954849988058832926) (lf 8781623047872106397734) (lf 44533509398541)) (node (lf 2056383) (lf 95667980976156) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 1008918473160114252) (lf 778315) (lf 778315)) (node (lf 1693418338862825560) (lf 828739301008605196) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 990895282651873428) (lf 13087703092) (lf 7969876246530466807864) (lf 990895282651873428)) (node (lf 42336097181701) (lf 8264952079822667284510) (lf 42336097181701) (lf 42336097181701)) (node (lf 1153045214564909264) (lf 140747891392526) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326247) (lf 738668407435853838) (lf 3326247) (lf 3326247))) (node (node (lf 26941055131685) (lf 1135030259721961539) (lf 1153052359644790852) (lf 26941055131685)) (node (lf 130306960629957) (lf 7822338316140471222316) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584161865) (lf 127553751547952) (lf 7584161865) (lf 7584161865)) (node (lf 3391829) (lf 828743699055116308) (lf 3391829) (lf 3391829))) (node (node (lf 31339638464533) (lf 100060793061392) (lf 9076861061328427384936) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 1008905279020580916) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577312605488510795824) (lf 1130534362313244752) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 98960543219728) (lf 882795691481890852) (lf 98960543219728) (lf 98960543219728)))))) (node (node (node (node (node (lf 1335435) (lf 107215269134352) (lf 1098968476816900132) (lf 1335435)) (node (lf 93091568025198314593337364) (lf 105557948629008) (lf 1153056760107286632) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 117659824472116) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107217) (lf 140754334384208) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013707411) (lf 1080953531370700830) (lf 9003083055948826001446) (lf 12013707411)) (node (lf 2056363) (lf 98966515908636) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 138552156323916) (lf 1810643) (lf 1810643)) (node (lf 2056435) (lf 1044912086343614476) (lf 2056435) (lf 2056435))) (node (node (lf 4228112399) (lf 12214362166) (lf 1153029269094957112) (lf 4228112399)) (node (lf 125908377247941) (lf 100066161770526) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 137998641790996) (lf 1925349) (lf 1925349)) (node (lf 3506477) (lf 6789149494732342476814) (lf 3506477) (lf 3506477))) (node (node (lf 59927477755949) (lf 16107044931) (lf 8560226107782356140102) (lf 59927477755949)) (node (lf 8707854109071898132620) (lf 8265105209906579554348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 138005084799024) (lf 7449976939) (lf 7449976939)) (node (lf 3359063) (lf 1044916484390125588) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1006739467) (lf 131952334995472) (lf 7969930278730879074340) (lf 1006739467)) (node (lf 65424767508503) (lf 954875276826345488) (lf 65424767508503) (lf 65424767508503)) (node (lf 47834326425623) (lf 8265060179407863906358) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662515) (lf 1130538761970434152) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087519248530) (lf 1008900880973979692) (lf 1044942872669356080) (lf 954862087519248530)) (node (lf 12953559197) (lf 7822338307344378200092) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 138552827412566) (lf 6510321741) (lf 6510321741)) (node (lf 141304224686273) (lf 9002893890470824935436) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1297089473536032784) (lf 1080969474624847936) (lf 8707836081472738623544) (lf 1297089473536032784)) (node (lf 126458200121538) (lf 1008893184392675358) (lf 126458200121538) (lf 126458200121538)) (node (lf 7852597349) (lf 1130537656955863062) (lf 7852597349) (lf 7852597349)) (node (lf 3522871) (lf 7969822180245194080270) (lf 3522871) (lf 3522871))) (node (node (lf 61026184060967) (lf 774706000279355408) (lf 1153049061244076102) (lf 61026184060967)) (node (lf 44535523155985) (lf 7896071250339426730030) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127639757) (lf 1130538758749208632) (lf 139104127639757) (lf 139104127639757)) (node (lf 3309923) (lf 8560262109091584475156) (lf 3309923) (lf 3309923)))) (node (node (node (lf 95118293049483) (lf 878307490923020316) (lf 1153055656032239652) (lf 95118293049483)) (node (lf 4362543159) (lf 15033171984) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571270) (lf 954868679756595264) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134705544077493) (lf 6124958620587021942796) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118209782210711) (lf 918841538044854318) (lf 1062963868517138480) (lf 118209782210711)) (node (lf 12953575607) (lf 123155772080156) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 972862741059141644) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 8560262104693537964044) (lf 3383707) (lf 3383707))) (node (node (lf 15369412773) (lf 1008918473160097859) (lf 8560181070686570725444) (lf 15369412773)) (node (lf 13758980235) (lf 7084333445201925619756) (lf 13758980235) (lf 13758980235)) (node (lf 16443547813) (lf 140754334023716) (lf 16443547813) (lf 16443547813)) (node (lf 3195205) (lf 9076689875064563744782) (lf 3195205) (lf 3195205))) (node (node (lf 26941189365777) (lf 94562832187408) (lf 8781695128555888640080) (lf 26941189365777)) (node (lf 62128917192721) (lf 116559910174766) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007367613317292) (lf 1107993268392067099) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3252619) (lf 1098960780235505686) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11678113930) (lf 783715955963707422) (lf 7674737338654227218470) (lf 11678113930)) (node (lf 516139) (lf 774704902646890524) (lf 516139) (lf 516139)) (node (lf 12691792317210438565960) (lf 13690830920) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1112522164304265398) (lf 7674584201973245181964) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 221195) (lf 954862087988478004) (lf 1099008059235991600) (lf 221195)) (node (lf 140750441922744) (lf 783713201815928862) (lf 140750441922744) (lf 140750441922744)) (node (lf 123710025179345) (lf 891797947900542990) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178789) (lf 1153056753933271052) (lf 3178789) (lf 3178789))) (node (node (lf 1515685) (lf 1080980471888609364) (lf 9002983993249698086980) (lf 1515685)) (node (lf 100344827939109294114897932) (lf 100067101294636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257831) (lf 1130538757541249062) (lf 15638257831) (lf 15638257831)) (node (lf 3457357) (lf 9076842997451894620174) (lf 3457357) (lf 3457357))) (node (node (lf 7717953587) (lf 98960878764048) (lf 1153049062452035672) (lf 7717953587)) (node (lf 1744981) (lf 8265006135112823734324) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 1130538759688732742) (lf 1974385) (lf 1974385)) (node (lf 3383707) (lf 8781587010278994346006) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1409392645) (lf 112163272884240) (lf 8707691955289546227748) (lf 1409392645)) (node (lf 134702859460757) (lf 1008911876090232848) (lf 1153055660864077932) (lf 134702859460757)) (node (lf 121510330671253) (lf 131953475846196) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419347177) (lf 1130531064315183192) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 13087522846) (lf 891813885987192880) (lf 1220629)) (node (lf 4362575925) (lf 7527136358968959959068) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 15033172046) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347516) (lf 7231952416195958210572) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 999903581552459926) (lf 918839882200670272) (lf 8707755016679445807160) (lf 999903581552459926)) (node (lf 125358554259650) (lf 8265006123018195828766) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925351) (lf 1130512368053829652) (lf 1925351) (lf 1925351)) (node (lf 3522863) (lf 9076545759876487626766) (lf 3522863) (lf 3522863))) (node (node (lf 90673421184014633310388236) (lf 711654505045000208) (lf 9076734941847163109446) (lf 90673421184014633310388236)) (node (lf 44535523106831) (lf 123156845821996) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023324234301610) (lf 17181138992) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211609) (lf 7969822183543728963604) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13624254603) (lf 138546787147792) (lf 9002947946860493013028) (lf 13624254603)) (node (lf 135802102669463) (lf 13690830864) (lf 135802102669463) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 116560447045686) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9224480056519836713138) (lf 1130537662727225452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256632915856606773254) (lf 1135001675037114412) (lf 1107993268392067120) (lf 10256632915856606773254)) (node (lf 16980091061) (lf 9298077833243826683932) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 129752774959212) (lf 8389369941) (lf 8389369941)) (node (lf 141304157569216) (lf 7969885229540465754124) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1368227) (lf 12886237248) (lf 9003056044246666379320) (lf 1368227)) (node (lf 57729259987013) (lf 7896161313535881281566) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 1130504672546062372) (lf 7315693605) (lf 7315693605)) (node (lf 3391803) (lf 9076626824669780443150) (lf 3391803) (lf 3391803))) (node (node (lf 91277957880799342247591950) (lf 86866250678288) (lf 1153051260267364422) (lf 91277957880799342247591950)) (node (lf 62128917192783) (lf 954858784151896110) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823917) (lf 1130512371275055172) (lf 132507057823917) (lf 132507057823917)) (node (lf 3228009) (lf 1153056754470141972) (lf 3228009) (lf 3228009)))) (node (node (node (lf 94568470126730) (lf 954870333855924252) (lf 891803990382477350) (lf 94568470126730)) (node (lf 12416639157) (lf 6346391615862070296604) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 8265096213702441074752) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1103514964915290292) (lf 7674485122781442850828) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14563860629) (lf 1135002774548742190) (lf 140751447654448) (lf 14563860629)) (node (lf 12819292319) (lf 6420241643651337650206) (lf 12819292319) (lf 12819292319)) (node (lf 6510338135) (lf 1062934733606715404) (lf 6510338135) (lf 6510338135)) (node (lf 3293453) (lf 9076770938758344933388) (lf 3293453) (lf 3293453))) (node (node (lf 10846928735012479320070) (lf 1135019267223158860) (lf 9076689904751377694788) (lf 10846928735012479320070)) (node (lf 44535388921925) (lf 8855220876281263800364) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449944167) (lf 882796796832153638) (lf 7449944167) (lf 7449944167)) (node (lf 3342661) (lf 8707800029585975410702) (lf 3342661) (lf 3342661))) (node (node (lf 62125695688721) (lf 1080958476085461008) (lf 9003074071839315427408) (lf 62125695688721)) (node (lf 16107839692) (lf 9298167915131978907694) (lf 16107839692) (lf 16107839692)) (node (lf 62129856897071) (lf 140754334285892) (lf 62129856897071) (lf 62129856897071)) (node (lf 3449251) (lf 7969822184643240591382) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1140973581) (lf 819744752982736926) (lf 1153030367398641702) (lf 1140973581)) (node (lf 1548467) (lf 8855211860285916020764) (lf 1548467) (lf 1548467)) (node (lf 15101272277) (lf 14227767368) (lf 15101272277) (lf 15101272277)) (node (lf 7986815065) (lf 1153011673955860492) (lf 7986815065) (lf 7986815065))) (node (node (lf 1269899) (lf 1080962877555081268) (lf 1108016358136594480) (lf 1269899)) (node (lf 614467) (lf 8855220868584682405918) (lf 614467) (lf 614467)) (node (lf 141302345474265) (lf 1044920335231418382) (lf 141302345474265) (lf 141302345474265)) (node (lf 3309861) (lf 675618012652552206) (lf 3309861) (lf 3309861))) (node (node (lf 3154485291) (lf 14227767363) (lf 9003056050843736145988) (lf 3154485291)) (node (lf 130305886871749) (lf 8855301941074556616748) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781959) (lf 138001863180336) (lf 16577781959) (lf 16577781959)) (node (lf 3457359) (lf 9076870019049658892302) (lf 3457359) (lf 3457359))) (node (node (lf 12282388627) (lf 1008905279020367888) (lf 1153051261475323992) (lf 12282388627)) (node (lf 64327403610133) (lf 1080962874132201524) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856913489) (lf 1044949473161969744) (lf 62129856913489) (lf 62129856913489)) (node (lf 107212987154448) (lf 9076843001849941131286) (lf 107212987154448) (lf 107212987154448))))) (node (node (node (node (lf 4630683653) (lf 116553870237712) (lf 1153029267752779812) (lf 4630683653)) (node (lf 9002857885867424759956) (lf 112155286896656) (lf 1153056760509939822) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 7822284278442500816950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445818464107210014928) (lf 1130538760896692312) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182981059645553156100) (lf 864785697394393132) (lf 1062950674377408560) (lf 10182981059645553156100)) (node (lf 4094074925) (lf 8265006121918684200988) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 9298167936022699835476) (lf 1728715) (lf 1728715)) (node (lf 141304224719085) (lf 8707691942095406694412) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509813789) (lf 954868685058244672) (lf 7969930289725995352120) (lf 6509813789)) (node (lf 43435608825863) (lf 1008893184392626206) (lf 43435608825863) (lf 43435608825863)) (node (lf 1990891) (lf 1130537656821645332) (lf 1990891) (lf 1990891)) (node (lf 3326257) (lf 891790796242944014) (lf 3326257) (lf 3326257))) (node (node (lf 130303739076749) (lf 864776894657298448) (lf 8781623065464292442182) (lf 130303739076749)) (node (lf 61028197523471) (lf 98967723868206) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930605) (lf 1130512370469748792) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473755) (lf 7969876226739257507860) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7453250302387237781643) (lf 1597456) (lf 8707836070477622345764) (lf 7453250302387237781643)) (node (lf 7010591510958326464662) (lf 138546787237904) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 138550679928886) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566517) (lf 140754334629998) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546515) (lf 11543273516) (lf 1044943972181000240) (lf 10671546515)) (node (lf 9298023808193998979228) (lf 10469621788) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389369885) (lf 747682759690207244) (lf 8389369885) (lf 8389369885)) (node (lf 1157563658807279808) (lf 9076689873965052117004) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 29140078338053) (lf 5235081283) (lf 1153051259327840312) (lf 29140078338053)) (node (lf 48933703852101) (lf 8265105202209998159902) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906709733) (lf 936838892849070116) (lf 15906709733) (lf 15906709733)) (node (lf 3375425) (lf 7969876223440722624526) (lf 3375425) (lf 3375425))) (node (node (lf 131403384938639) (lf 1008893184392282128) (lf 1153056757825585222) (lf 131403384938639)) (node (lf 62127843418185) (lf 8265060175009817395246) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590605) (lf 1130522266879852612) (lf 139104127590605) (lf 139104127590605)) (node (lf 3211631) (lf 9076536757075279380502) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1171471) (lf 1134996726765027356) (lf 140748628820006) (lf 1171471)) (node (lf 12953526453) (lf 7526983236581629083676) (lf 12953526453) (lf 12953526453)) (node (lf 5973401685) (lf 8855401031261475225664) (lf 5973401685) (lf 5973401685)) (node (lf 7986667575) (lf 8781289767206029213708) (lf 7986667575) (lf 7986667575))) (node (node (lf 1515669) (lf 819754099167117364) (lf 1098997064119550000) (lf 1515669)) (node (lf 4362575921) (lf 7822194193255813709854) (lf 4362575921) (lf 4362575921)) (node (lf 6376054815) (lf 140747891376140) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 1153049057351761932) (lf 3473693) (lf 3473693))) (node (node (lf 12282355879) (lf 123151745400899) (lf 8707800059272789360708) (lf 12282355879)) (node (lf 44535388872717) (lf 7527082324569524437036) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927751) (lf 936839992360697894) (lf 7449927751) (lf 7449927751)) (node (lf 3342663) (lf 8560262105793049591822) (lf 3342663) (lf 3342663))) (node (node (lf 62126769446929) (lf 95662746484752) (lf 9076870055333542608976) (lf 62126769446929)) (node (lf 5839167571) (lf 7084369478396991160372) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 1130522267014070342) (lf 132507192090799) (lf 132507192090799)) (node (lf 3219847) (lf 8560172038198548529174) (lf 3219847) (lf 3219847)))) (node (node (node (lf 44533509398543) (lf 86866250981406) (lf 8781587019075087368230) (lf 44533509398543)) (node (lf 1564851) (lf 7895990175650529263644) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 16912449608) (lf 761931) (lf 761931)) (node (lf 7852597305) (lf 7969741114352389636108) (lf 7852597305) (lf 7852597305))) (node (node (lf 121506572181645) (lf 1135014320561684532) (lf 140753998102576) (lf 121506572181645)) (node (lf 1663171) (lf 7527082316872943042590) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 1071934784895041550) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227943) (lf 7969669057857863204878) (lf 3227943) (lf 3227943))) (node (node (lf 11745452171) (lf 14362001475) (lf 9003074065242245660740) (lf 11745452171)) (node (lf 130306960662733) (lf 1080958476085690412) (lf 130306960662733) (lf 130306960662733)) (node (lf 1908841) (lf 138002668585008) (lf 1908841) (lf 1908841)) (node (lf 3211601) (lf 1153056754067488782) (lf 3211601) (lf 3211601))) (node (node (lf 1482805) (lf 864791188308672528) (lf 1153055659521900632) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 9298077846437966217268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695729) (lf 1071971067906097179) (lf 62129722695729) (lf 62129722695729)) (node (lf 95668450738192) (lf 1153056754604359702) (lf 95668450738192) (lf 95668450738192))))) (node (node (node (node (lf 4764852231) (lf 123151745048592) (lf 8707755005684329529380) (lf 4764852231)) (node (lf 1499191) (lf 123151745351696) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 963870381587365942) (lf 1761367) (lf 1761367)) (node (lf 1153054011731804368) (lf 1071984265065775208) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 117110136283283) (lf 918828892922937388) (lf 140749836845104) (lf 117110136283283)) (node (lf 8389107757) (lf 1080949679992668188) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 138552693194836) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345000124) (lf 7674728317161321299980) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4362313745) (lf 963877535526600768) (lf 9002947957855609290808) (lf 4362313745)) (node (lf 98531217821735768159698950) (lf 8855355976573503766558) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990819) (lf 137998776008726) (lf 1990819) (lf 1990819)) (node (lf 3522869) (lf 1098956382188994574) (lf 3522869) (lf 3522869))) (node (node (lf 1062952877763674252) (lf 954848888546885648) (lf 8707908146763358076998) (lf 1062952877763674252)) (node (lf 1712209) (lf 100067235512366) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 1130531062167699512) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408225) (lf 8560181044298291658772) (lf 3408225) (lf 3408225)))) (node (node (node (lf 42334217707533) (lf 878297595318222876) (lf 9003074047650059616292) (lf 42334217707533)) (node (lf 9076653869361651826838) (lf 14227767312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 12885491776) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576181) (lf 140753864188020) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429708439) (lf 864786796906020910) (lf 1107994367903711280) (lf 14429708439)) (node (lf 4362592287) (lf 116558702215196) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 882790748511567884) (lf 15101304989) (lf 15101304989)) (node (lf 3449251) (lf 8707800028486463782924) (lf 3449251) (lf 3449251))) (node (node (lf 10773348923200854310916) (lf 589891) (lf 1153055657374416952) (lf 10773348923200854310916)) (node (lf 99135754527527676485877828) (lf 9298239963929923944478) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 1062939682415673380) (lf 16443613413) (lf 16443613413)) (node (lf 3506497) (lf 7674737325460087685134) (lf 3506497) (lf 3506497))) (node (node (lf 1071961176664260750) (lf 783720896249823248) (lf 9002983999846767853648) (lf 1071961176664260750)) (node (lf 62127843418129) (lf 1135002771931119662) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007368016167084) (lf 1130533261996294212) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3375473) (lf 828744798566744086) (lf 3375473) (lf 3375473)))) (node (node (node (lf 43433863667727) (lf 13087506460) (lf 9076626837863919976486) (lf 43433863667727)) (node (lf 516157) (lf 8855148809891132719132) (lf 516157) (lf 516157)) (node (lf 53332287332425) (lf 131954281152576) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805928259766) (lf 9076473701182937939980) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118759605059732) (lf 918833290969448500) (lf 1071984262045827120) (lf 118759605059732)) (node (lf 106115624304824) (lf 9297933719155262193694) (lf 106115624304824) (lf 106115624304824)) (node (lf 14967038111) (lf 1130494775464869902) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 1153051256375050252) (lf 3408159) (lf 3408159))) (node (node (lf 1368229) (lf 639043) (lf 1153035866970128452) (lf 1368229)) (node (lf 100344237589254090412032012) (lf 98967589650476) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 6912794663) (lf 1130531060959739942) (lf 6912794663) (lf 6912794663)) (node (lf 3457353) (lf 9076770939857856561166) (lf 3457353) (lf 3457353))) (node (node (lf 11216124835161333661712) (lf 1135002771930857488) (lf 8707908156658962727000) (lf 11216124835161333661712)) (node (lf 16309215443) (lf 864790089333997620) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 1130533262130511942) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3441021) (lf 8560181045397803286550) (lf 3441021) (lf 3441021)))) (node (node (node (lf 5436219409) (lf 954870333990141982) (lf 9076770953051996094502) (lf 5436219409)) (node (lf 1466539) (lf 7084360458003596869660) (lf 1466539) (lf 1466539)) (node (lf 1007711) (lf 116561923440716) (lf 1007711) (lf 1007711)) (node (lf 1693418338862694456) (lf 882782497342357516) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 990895282651873420) (lf 864791194952532022) (lf 8560172056890246201400) (lf 990895282651873420)) (node (lf 97926681115943860034904130) (lf 9297969747952281223198) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214430691536) (lf 140747018821646) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3375405) (lf 7674584203072756809742) (lf 3375405) (lf 3375405))) (node (node (lf 59926672416811) (lf 15033720928) (lf 9076897070334237114436) (lf 59926672416811)) (node (lf 130305886822541) (lf 7896125292435443646508) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282160193960349040712) (lf 138004279394352) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424597) (lf 882786895388868628) (lf 3424597) (lf 3424597))) (node (node (lf 64325255864357) (lf 954863182198259728) (lf 9003083092232709718120) (lf 64325255864357)) (node (lf 102762974726248130400518164) (lf 12080234548) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577312605488242360368) (lf 1130537660848177232) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 107214463729680) (lf 891802890870849572) (lf 107214463729680) (lf 107214463729680)))))))
set_option maxRecDepth 524288 in
private def p31676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18a982c02b00a5199634286b08cc319842888664a607431c86485e921894c06097857102b913fe13c819a89fb13fc24284fc8e4b1f3c39252ff8a0a177297ec65f0cba08d422440ff81d203fa97dc4dd09ed4be6039806f1d054bde0158050a5eb03bc0748050a59300ac03252aba5924312724c07500f601fc72452a9a5524aaa979c13102ea0032978c22502a94bbe16482dea5db157c18dc2ed06354bae97586770cea44aa975d13d0cf647d2974c56b0bb54b9e176802506394b960f4828aa5c719b43359124a5c304bc2b68520a5bf059c0cc52dda5ba27cc31a89eca5bb18dc31d8a3c8e2b1f1c38a52db8afe054c96cc5e30f554b5e3ea8710a5ab01e476152d3800a0192968c17303714b3e6d281fd1a2d4b361fa92cb8fbe1dfe3e7877ea593432c33490cca58f0bcc18752c58a421a1c31484a0a5870af416d47cd8fbe19fc35fc6bf0f994b06254868c86030bac18047518faa1d4295fc48d093e0e0a95ec129027d1a3e341868e8d1b1a0c34652bb8ac2161295bc687256d4ae6175852906720c0295bc62509414ad60fe852b002a0502959c6f30faa1ca2958c6450d3d4abe08782d10bc12d561678b5486cf0a7c2cd8692821f03ac087436186c211dc1b3522d89661654916526ba4d61b82350c4c70d410ba6342869f0d42188c29f852085cf0ba413682e6a55b00bc1b6805286530bd4222856f06514aae86890950ce6438a954d2a9212619c486c52a98cf619bc84e52a78a5604fa206c401081a12820dac031036a018a952c1f10515417e2608386864f0bd42b28326a0bb4174337905ea54719ec338907ea5434a8488b91190cde4482950d2a1237219cc8e552a18cf619c48e04f67a53e3d9c7af867b1e5d4a7e94f8f570ce23c9a94fc6730cde3ca2395c7bb0e554a7617a8438a5370bcc096800c86fb0f6425043118a820df41884cf982e6066267accf919ea128294cc54906191d363cd874c8dd31f5c374443988720c8a94bc56506491bc621b86628d771aec378403781de00da94ac03300c94a4e79f929185ea0c8a192c2f506494a3e2b5928d8ae606ea944c2f525114a2e00280c88dc70e6436086e2a51315cc1925287825e057236cc4bf0db14a1615880fc8ed71dac3f3879ca507027400652818a2e192a07ec4c501f949fe2608414a4fb15bc93dc2f5065149e617a8573065149a60749268a4ef04bc2b9815c8d971f1c365527585520b92933c0e924cd49ce3f3876a8e971d2c369c7bb0da51ece3e387b2a4e3188c324471f89760e0a362c6c50e3d1e1e34286a08e8f1f5c3a3476f8fce1e1a360c6c10edd1c063ee8700a4df48a43cf526d8f0e1f9c3ec526b8d7e1e2a931c0e924c549a62649267854e03fa932c74d0f361bba3c7c7470fae1e3a90fc4c9243d498e2659262a47b1d1c3eb87ac8fb703ac077806480d30f2c27584bb073e01a43ed85e118ea288c5da8c6d247a17440e792650d5e30fc6c18f1d023e2a8c15a80ff0092019a932ca23247a1aa463b847324922de2931c2b501fd498631b829b0d2149462c485be8fb71f6c9289261054e2a8a930c069248e1f6a92fc173037549762b18584a4b714e432585110b094966282865ea4a301a42759250a4af144428b85daa4ab141428385daa4a715a432f5251a4a249323e1c6c10f852ece14e8bb2a4a303ac087811100c224f44a0924f816e0032926ca2302262c62925c2a505bd4926152924784ba0b7a3edc069079613ac25d86af0fb6491661f9243823e288a3edcc3f248603a407587daa4872a8c3428c21056a03fc90d924106da01242508089001949060988133051548fe0b9819ea47b015c02d9231163148ee1a384a0a47309c40dd4b698d062da2363c6c70e4208aa91bc6bd05b531ae0a182ab0331308e39c87198fba1c62610c2f705f212825f8c45707ae0fe25f7d22b0c012f7e2cb8190976712dc2cb869294ab05cc155828a8fb7266408c8a548f7f1a0c124863705b61a3c35ed2290e7111ce341829f0b2e17f43df87c10d8e1af43b587db0d2611cc9124bb1855a028490d4b7783c608aa5b4c4b70d212d5607580bd021d2a8629c8584953f1514187470b8dce178e3ea86f28bc3178428785e280d30f2c1cf806914461c2c08c8c3e8e171c2c1678b188e170f2c3858c748e831b143a0470b8e163092387c6c50e1d1c2e1e5839f00d2288c54f8c3f023e1c2c1688b188e1712ec15c8c3f03ae091c16d87370d8e1c2c15c8c6d176a01745d94a9f89762a7c5518293187d2a7e136921b153e0a4414b80a117bd2a7e90f8b69051e2d52034c4bb0d520b2c16e82c70592288c58c827b04da044c5508a9f176231a4610921f01fe486c02e8b77009202840e3806924722fba550c2b9154248dc363870b18da016c5da8bb3839e17440d8816f1546487c5bc4aa184f609b45508c6b18462ecc07f921b00b6073c02480a100d22fc491cc2451e2548de63692370ba22ed291bc7bf176a2a8c0e7921f0bfa165c5bc4b55a43e486c0508b54a46b06c43df92338fce1c2a042c085001948c60758110a45f0f6420b522d8bfa1a4c915c7c124531f743ed46dd8fce1b72913c26f0471489623b839aa447095c15182dea4430aac0cd521f81d2013436cc2b101fd1b0e36186d8a43b145c28382b50996486c07e86a30142193a07ec0e9014603f290dc0e901f9) (ReplayFast.packedGroup 6 0x1ec44cc52d98ad21972809c12b034e17c496d4effa5b215fa733c163133134de0198066933326649a64c1f8cf6409a4ccd00d015e40644cc832f20264cfc99a49999332034c7d949af825e057408549999ef6020c80680af203215442bb900102da0b644cc89af183e107c9c549af815234dc77f8073020a281c9af89ae983f399c3309031044e10ac60f4e6782ae4c224cccf7b1a6e399c079807913310c862b78320a6c31e7c3bec7dd0ef94d06175852926814d4e1769360a69b4d34813408981121282207d3530cb9100e2078402a71b04ac0d5815286070bac1814155825605529c2c12b0aa64e329adc12b270a06ac9ad537f846a02bc33b86630c4640ba9b6c53f26d94d369a680aea6ef19bc818536188460c729a6c67b20194cde095934ca66b19dc817478b89061e2c3e78794a06714a42a785f10afd40ae3389030a053162c250491d8bee15fa3ebc083016502be8149297015d110e221937e8fab1bf428187350f511ef601093368f73130420b47b181ba409a394c7d70f6102be814816b015d1c463e387b88de70624296835b270d1b4696b81da889f0014036430f845210ac99a86c8815f40643689029015e409c19690130a760bcc187900d089e4034813902926ee40349cf8ff9204e02bc1969013205214ec800855f004a04ac2c287bd1dfe06940a986f30faa1c4439447bd815e40a4813832d202614ec2c285e7201a4e7c7fc82f3061e0c3480093991f6613042af802505b24d8403c8e6726f240ac819802b0abe009409581a70b0e054c37e86f30e6a1f543de87110baa076418a817b2592013c05f80b724360a9c48e800ca6c3403480082d90bce4d849cac12b27294e662af802508464cdc7bd844f8822113a368c6d120314dae2ea86fd0e6a1ef24fcc53b27411b46069939f1ff200948068fb30abe1b44818842b266e03647bd472980e6179c16c81dc8da34e7c7fc8025201a40047d986d50de61f54394822301b23dec3689013267e40bc10093668da303648148563273e3fe4012900d1f661b5437a87d70da2157c7bd9337002e020c20f936b13f24e629b5cfb3010640341f3809504024daa9d0c409258d1cb63f3872d04d54e7e0b29028a73b1594326539b8a6e162430185c0a73340bc9cbc20107e602529c2c557072e0c6a9afc2cb021527e629c86230c9e192433181e9055e084a36ac2230d9102be8149297205227e40b580ae883b188c32f40afa03202bc7d980d3204e40340b28ff920024e2403c80732062399c77f85630056107410f86d50c46198c05f80648dab113c806441da71240c401286c90dfa1cd43ab867900ca40bc05e862326bd02be806802305da05947fc90010256157c11181550dfa1be439a87bb0eae1b5418e8423204e03647bd807300f2020c77f8e67270a02ba20cc419090e10729c4c025271127e6814816b13f14e4e26280fa9333266450382a701f14dde2b1937693f305944fc93931f654e560a981dd25af4b5c3795393a01a034c81386730cf240c481785630c46197c060865ca72309c40dc49f99ff2403411180a920020b6450389f9271f0b1c11b826f05bd4e361118154a6f30bcc9bc538ba70a02c29c4c55b26ae4bc609592f0a70f161c2cf538582064b229c1c5130a2a00329c0c1a300cd08fe1768229047e1b249abd3570ea94dfe21e84a0a6fb157c176821f045e1b247d986fd08461cd43ab831ca6f7189c1454231846208cc145537986fe0c32978c55d25e14dde3399030a6eb16242e053738c0615842ef53718c06177a9b7d3490b794db631186970c914dae81793698c4619729b3c2d904954d9630485848d9304ac2af815480531b240145359a6b20c729b1c2f30a760c3a9b0c1a7206740b43049032a6bf0bb43319253083e40b42ab831ca6bb068c036535b8eaa4d5c0a9455b85da156c210831ca6b3107c33053338256088c057933302a94d5e3cd86faa6ab12441c053538a2e17729a8c5690cce4d3e28b85e4a69b069c0a9534b8b7e4d2628b8648a68f0bac29883eb0605113e33c902e889b1134247844ea68b11ac9a1c3d908954d061f68302a67f151420392c6953f0bcc54f40b185da0c74058933d843a1d4a11fc55b08560c7211ec23d04ee08fa99dc01b020a02c295ac12925694ce632481ed0b8d4cde09580830446055499ac0b326671be410ec7bb0da9086610e826f04314cc625c84db09ed4cbe05f84df0895194605184c5082d0c8621b83208c9b14ec2c245c78ca2142432645c38b8e141c2e1532d8d0612cc01f83670b360644995c7e10e0b1f143824c518c6e18ec62853298d5e13f2384c7e517be1d0c384532782de06c2992c54902954c8e11a822f02d9100e20184a088e70ecc0ea8472a64316242ee531f8056013a98ec6230c954c6e31185450c950446139826d09ba044298cc4bd0d5d4c5e015805309764bec96453159d0e19d4742415d859e0b440ae5313859a08da987c51f00193ca69878f28a623141428385dca61b0ecc9864f299e4e3ca433a8f2ca61f4c3c33d86771eb94c3e7ab86791ec94c3602e85d11ea131f61d983c7077e31f2985d30b1d9a19dc763530b8cf619e4769511fa23e47248dc8679223104fe0948011031604fa88fd11f237e19dc88b511f8cf619d488f52f98c46494a724ce4925f2393c03c8f18a61300ac03353078056)) (q (ReplayFast.packedGroup 6 0x88c0a786f9043a041405a4095a3da02c42a98095210502c604991ad06463fcc0408f69003647b487480b1210606940a986f50df21d1c10e80b322f2287406b92a725d502ce3a193788163024c94491ac81273fcc0408f6901263b748f680b12106059404a91fc8163108c00d90e9034a157c05891fd01661d4c3ab821d0dfa1b5489a80d7143b4cec7d540b388460c74059832d23a245e41c5c53b087102c62af83351ef60c7204ac163071502068f68ff301263b7404a904121d2020489a816302d6097406b908323fa3eac01085530a56020c9c091ad089a0cd42118a1d187604640585381a7021f9c9cf5381a7160cf48bc91d10872271e2828324810300ac7f9867b0cf247f4906921102ca14e484180210446271c37c86fb043a1d549b292090ab202042c2861523a202cc19291ac8167108c198831c8103144c28a8565001a46b4040842301654d962b09364938f4e040a740939fe647b4049809582ce05a49c94093a74e00e48749041033a00440c189c7271645e404a913502d6035c8fe8fab0f4603cc23180830dda1b4c0494095812a4a9c33c920c812b09048208fab010607f44e0813b04321bb42a286d3258e0f9c04a538b86760cb49c591fca74f01e487453a5854a0b7c9d1c279033d4e8621c8edca73f399c90453998dd205029c9c38b23f94de69bc8faaa7174a5c8d65385883e1ef47f9537f8cf647f29bec0a1055a132490d53798cf6035c89a438b8cf644d21c2c38509120e2a7d9c55f004a069c1c68fb2a6ef157c01293538bc64e040a94fb7836e15b49434fb59f6a108c7db5261a4c240c21f1c3e30c560232011c02326a54a2e12982de8eef0b1c170477580260d5c1e487770eea1d1c3a8928aa6bf07a4109535b811a00329accffb0ce240229a6c41106113ec628785bc8ef31de47d8534b85960b923a4c74920614d0626492fca677020c99d469d897a1a7299ec02127094cd625c8414a04f0074813533389760e02818c01320614cc62988302a65b06940a953258a760c3297ec2a724354bb6165810a9f6f10ac81d4fb59f6a10847db524b87da492a971c56326d14b6e4f5824914154ae60f7808ca047124427b47798846109481147498ef21d2207dc0fb09920c2a958c4dd02194a9e2088a9ea5470d1c01b52999a6634d4250528b8602140418d5261a47a4872925d21d0a52005c3d68747060548b600e81a50aa6054a90ec5290afd41769ab86c8a0630d5c95c4fb39ef63eca817c5410619409e813855f034a3dea809d25525751b9692b92d88d9b1aac173412789ba48c2021d28b009d003e01380f3001e010c09386e50d99404625f80fa9e030e3c1c68f009ef71d5c37e815297bf2f7c80d832b20292f7e19b833120212ece2b892fc8163008c05849af8aa64cca48ec68324591f9e2a990128fbb149448e47cf81d626ba207c569081d1f1e2ab935a861f009418747c5853e4cb23ddd2a320b91ea6344921c8f4f0a7c5ef443985e610e2379c5ed0de508fe012823e8dab009436a47a58cd24b8a3d1c129254d0d9e34183668f371a1495846958d061a5209ec129027904ee094813a828304a40a040f581c603d217fc2eb05fd0c16175830482130394084414f8256053a18ec2ed0639054e095815282a304ac0a847998d062eca3cbc68324c11a463418690863f0bb418f46938d061a4a3a1c33b1ef51c9e3a187268db71d0c36d47318f4a1cc23c1c7a50f451dc63d287828ed31e943b847358f4a1da238bc7350e2d000e3cd80028eab1e6c3aa46cf8f361b3a3b3c7c50ecd1d7e3e2875e8ebb1f3c3ae471b8f9e1c6a397c7dd0e5d1ae63ee86b880531f7401447638fba1d8a3c8c7e70f211c863f387208dcb1eec37247798f8e1de2281c7a90a051e563d3850289071e5424147938f2e120a3c8c79109051cc63cc84828e5f1e4c241426b8e6209aa35cc72f04d5000e35c8002a05b1a5c29f934aa057145c2df50278abe00941c7831aa03303a49c9500d897e4bea800c46926611b2601286c882bb04bc0ae4ff9825a4c9209fc52f027d3ece01292ec8d431a143504c1f8592492a188c2f306211b6607486d8811b03b4046462f8d0e18ba1a5c2f7069503e607480f881f703a407d410181d204020a5c12d02950c2e179830a8b1f1a242c7469f8d0a1a7a34ec6850d3907d609981f487cb0be41f2410d81d60432085c0eb02151a8e34286a296d30a845b4430d85e60c32184c2f306111f5e179929888730dd4186422f87b2111a057c0af203208bc0128ff9183e03443eb900c815f307c17a80af0872409a0d0c5e70bb506760ce82710341307e8008c1f1f66008c9449018a003307c944822e983f3ecc7fc9001183d1cce241826b0e661e62800c021045e037481380af864a02bc2b7937686470bd420f8322983f02bc8068c1f1f663fe480680af004208bc190902a9ef7005c9a04e678ad60c92190c2f506411f5e057867b0fae409a4ccc54126f11cce3d28732845f4064057822f204e0cd433d866f0cea4034818902f02c6188c7fc937d200108be06c822e8dfb1cd437e47d78ce240c42b8843b26fd1ec62438446845f02bc80c8f7b1332399c7fc87b1066a19bc33a9031205e188c80080af066a1544176821f045e3ecc21187d7267a0c72800c0af24a640b4800812b0aa20bb40d381530dfa1cd43ab93588f63) (ReplayFast.packedGroup 6 0x136c23684f6a7a718dc2cd93fb0f7e1f643ef872d0e3605f238ecb190e3a4f4aa17c05f1e5950b606e84fca8570b240dd5429807203e29e9d42927a51f160b781c70f8950a69c086ab18e9509604c924d87c2023238ecb190e3a4f4a50cc2c9248d1c961d78a188e3b1c945bc924d15460a9c07e84bf241a486c0508bf318de00e4047928b184a078c14b85e7048a18ec103871d0e361c143ef93b118ee1aa4a1194250b220b249fe8bb4a84f0aa435491fca84b1aa4a1182e32106036c1bd84fca8470aa43c3542185460964171541f839205bc2cc804103214fbe9f787de9f0f3a1c0798f86a83b1ab4173541b814203e2387c05f03621c3c1cd54198592488a9c5c29d271618f436d87e527f5420e354869f0f0e14fc84185c0a82f12cc349541582de409aa09c62907c950463e68b68a81700e4a05540f8d0631da3b9c4b90ee550361b1847d09c909a61348204a817023c07c540982ae06eaa03c7070d8603d2a02c6a705cd500e252846109c950062a385430d454ffe23083f8a7fb05bc0e48190a7f7166c2598694a7f30ad43c353f789660d9a9fac5ab255a4ee29f8c2b501f9099614893f10e720b6c13382650322081c38d8702a7e31c0438c93f082fb09a40be8204a7e70d141b153f1832209a410353ef8efe0fe2392c72516314a2e163928aa7db19fc27287d18f061f4249ec1e3048a1b82392c93d0e4a30fa9e0c2b327814f760a18212901712441c3434f869e0fd2404c541258d1cc639887e28e4b4f7408c82b127da12fc404880b0e491e1691b86908d8b1b143c253ed823a31ca9f5c63d0dc14f5e9bc835ca7ab12fc392d3d50db11b8614d93d684570b0c26b80ad0cae042411587250dc14fa623684fca78312f49e053e78a8a0c329f2c06b1e3d4f8e06b921aa7c30f7404653df8db61e129eec11515454f6e3a087d2a7831a949e053d989b2017c084493d927a4f4a9ebc2070e361f7c348493d854a250449e924d1546483425f93d5808e486c04c800ca7a731cc08d8a22a7a3050c10a53cf854a4e9a9e6c3d908914f2e31d867ea7930d141cd53c7a0460e1a9e2c3cf09f94f0e1df891ca78316cc3c353bf8fc61e0c27253bd895e1e5a9ddc4dd16a94ee695b864e8d8f02a436346e389b202b418a86e302114ede29b85bd276b143c2c253b3a4521e5a27fc4ff05bd4ec625786350d214ebe31a8b68a75b09641734ac98b362b229d5c4db08da13e29d4c77f07e94e9e16482e4a74311748cd539f859206fa9cac4bf25f94e4e0f1872c8ee7136c3b9538b852e12b40209385812203d29c0c25d05cd1b5e36b80f48ee711a427c470f8e1e1dca36bc7670dad4dfe2b78324a6f31cd43f1533b84a60b9a99bcf57020a3faa998c7e10ece0d8a98bc53f0c964ace28b85bca47b102c2e3521182ae06e2906c4bf24cd482625f80fea3fb0b1c12982e2a3db14d437651d18a7214ec8bb40f7814e03a407b84a0a35b157c0a943fd8f221dec1fe41f5810e07d2227c44f019145e62a9852b0bf615fa89ac3f3266143a62f385e08f271b043c950838a2e193a820c2a705bd409e39686ff03213fce2a492c69f57182c3264f7b8c4e07d2216c78908593da629586ec9dbb15b41924c3b858e488a2a7c71503b5141e28b85070c9d10d6295854f0be202543764433886a10cc2504a1d86c61d9c3c949918ab24cda3a9c1ff0a660502125c5fb066615fa00dc01b0496037489a43238a7611bc963424b80360c8c3a990e902ca03640b4908301a63eac16c90411fe607f411185012566092a3abc60b0b090c8e00d91fd0cee483499f91790eae46b419783228eaf26449449082864747f4908801b0eae47442798677241a4cfc8bc875300360c8c06c83cd07a63eac1a685e7002e0c0491e857e932347f4908801b0eae47442798677241a4cfc8bc832321d203647d58991235a0cbc01287e7241218341e9499180361d4c94e938525211d5e3ab90411322057c8414991a1d2006c33b920d267e45e43a983390bf648743d585e30a02034c7f947578ea643a400d8677241a4cfc8bc83390bf648743d686e9256a03647d547538eae47f42a785510ea51d5e0b290830abe15643a9d39f23591bb6008818325791b4e00b81fd02811406010822302a90c8e00d85290a4e45e499f920c82770fe43bf8482816b121422540b1855648fa04bc0bb0119025637487ad0afd024e24784f6803747b400d8093235a02c404a91fd208243a404b8331065a47448bc80cb0a764b1c7d584391dba067480c8183016701e40798990812f47b400d8093235a02c404a91fd208243a405985010a4614d42999179241a02d49538165258e3eac84183e7002a0094191813b0dce1bb42f186d3265a025c7b480f326ee00ac76e4323a3da05ec0c18edd08724744813807f09c63da498b8a1e816702548fe9041016602548fe904121d207dc06580d11f56086400a853902821b9c2f1921102ca4d948419209004a157c99b421d87da0c0a059c32322f2006410e874f0d76050406580d101650c8e874853b016a279c03f80792742474210ec01906060fb40658faa816b05ac06580b3a26a07f47d540b1803647b40b491fd012b19ec06891348127006c8f680d1226a4a5c9bf4081803a06942a99394803743a47f980811ed2006c04991ad012a47f40b283272106107c0b581a5226a))) (q (q (ReplayFast.packedGroup 6 0x32bc65d8d6d11a201c46be8045065e177a670c0ed01de14749874cbb8a820dcc1864caf80e235f465d80e1050a03b413980ef1aea32bc006812d025e143428d81991a5a3524008852b0aa633846798cf50afe1eb43748141101210242038d050406361267ac50d06664b1c6b88407064236143348d8899e701c46be857d008933866ba8cbb093e12346b68383067249842f385c0995f35d40388d7d1976127c24682f31ada0e0c19c8357126901c646880e10a6e01c2468c0ed01de4e0a449c28504f603bc07585610ace06ec036486586561c72430c50f0b8920ee29b86110b0901c603885848eaf180c2c245df864a35c2038c60f1b1d0116075871c804f009c038804487371ba4389431b835201c40ed40e184e60a140cf849f01da123407780e1063604b409a929b0bbe00341c4839b0eae0624a35946902d2332a3abc48d093e0e2414280e904f6333c715815f037635840d388c7008220fa1cdc273050a067c18d80ef01da04b4006850b029603a413d80eb10ca224c41d431b81c209cc142819f01da09ec0778861063623443b6839b037604bc00682f319c21d5c6578cd10bda22b4a308ccb0c2a335a657c0e9195e20ea670c8d101d220ec6678caf807a1fd21cdc8d101da03bca32839b1c56069c6b0812f28be00321cdd46501de03ac03680ed01de22cc097800d05e60e6a468c8d128c6333a18dc86101c209cc142819f093e03b413d848d01de0e24179800d025e06ec45188b328ca234418d8cce91a3060c0c48d3e916722cc0d481a51ac522ce24f8495091a126c66e81a719e9228e07780eb00d921860708273050a067c24f80ed04f6123407780eb1b0232ec6c18d2d1166062c1c482f3001a04bc0dd8d4928ca06ac0368ce081c309cc142819f093e03b424680ef01d603846c08cbb0bbe34b40c588b307120bcc006812f0a2a21846a48325027e35c4373855f004a178c0a981a300da228c02f8ce0916734b40c580ed01de1db41ad8d6d05e60034286830c8bbf32ec6c0849f01da1234077812d253600341c48d6d05ea0d6c6b88935065e05a46be43539a9e0694671431b996e32c465a81a5030a5192070c0e104e60a140cf88b3093e03b424680ef063606140c48cb5025a4a6c0068389197e0bd466083530eae3314195893486a7062407780ed030a32d494d848d093e0e2465b828504f61f6c0dc8cb106a606942cd88c686a714642898cb7050a09cc13d848d037232c42ef81a50c1a1e1c468431b81c209cc142819f1166127c246831b07121f6c1a94893a446045444d476d81da03bc44f88a100191d5e3ab835906aa32fa3abccc506b636c21a9c28501da09ec07780eb037251941cd800d114621841a9889e873703ac45288a110ca0d4e02f8ce306b632c218dc273050a067c07780ed05e60034286849f091a0c341c380ef01da0bcc00680eb10c2228c28d851504f61f6ca2c85df28ca183402f8cfc81c309cc142819f1166127c076848d01de333c6b080e1001a04b428685151a7e0d4c6de83251bba0c341c3831b0dea1ba47b487571c350d4e6b0812d1a7e333c28a91ed0dce178c18d83251bb90c6e07780eb0abe009418d40e184e60a140cf88b31ac2333c2e480ef01d60bcc17a8dbd1bba004c2af802501c234fc0c18535257a0d4c37340e181c205a470d43538bc60c6e9968cf281c3358417a8ddd004a157c1798dbd002632bc14280e101d209ec197852928da1d343aa8303060240c418d831d095a0d4c1eb84d50e5e1db41cd8057034a06e441f8041112551b6012855f01de03ac37d922d19e7054c9ae8cf2916703b4077812f001a22cc667946d02be34faa36c18328bf517c0b28e1aa8bf0bd46ee82f328be36f2459c48d093e0bcc1c482f528d6061429788a128da32fc66080191166332c2fb8551065e02543d148b3891a127c1798389030a2284a368cbf06aa33142b68273116551b60c282f30ada09cc246835b06b236c4a368db91167182c456859511662a84351546d830a0bcc2fb88ad0c1a3732a35c2f328d60624450835b02be34c2a35c15f196951861398285033e333c65d946128d33344667852504e60a140cf8cbb01da09ec0778cb70376069ca328185196a04b494d800d197e0bd46609467804a0cbc3f3546581da03bc44988910019518607680ef025e00341798cbf02be5184a31c1851969518617a8cc128bf0cbc44e479b89860abc3cd4a53824a294a2d6c5a50b5a1482a2ec5410a7e104aa2dc6890b1a1282a2cc131025e06e2062c0c50019515e1089436a8ab05dc0df545385e60bdc1c04643894e4fca2d1c5ab0b46148231fc63f0c861482063c2cf09be031c08754518a221414327544f859e02f4085478d89be02fc08646c187321b043c6419589be02fc087418f832a09840c7543b88d650eaa26c997022e26b2529c1210236294aa25c8450242200aa24c3d307094dd630393748e631a0c3985447856a1a7a998c4b326624fea9fcc4cb27f150d62659434a88b4ce4109544385220714a2154378a8e052a0e0c4cb286d06f60e08279037940660519018a8370ab4a0d4367894e4efc1b3544382de0642a1fc5b107011c7638e943f187d51060ab823ca87f2c6408c8a228e631cc4349543da15a19e4852543b814610529e5c249279550e625f8bb0a86f0284a1ac2b5243550ce35784f8a863) (ReplayFast.packedGroup 6 0x9ec0778011025a150c0b4814b001a0bd41a99223093e123603c848c893f242c0e8889c86a709ec911806d81d203ac3f587ef022a201a008c31b00e201b403c8011093e03ac38e80710306038403b88d1064a0d4c197883b1a75127e07680ef0fe21fd4006401180e20d340708077197634c443d87db00220a1413d8ce3004e1b3c3778f691b7205940dc8d4f034a519224ac5f1127101b603880eb0e3a01b44518cb100e61252036c0e100ee32ec142827b0e9e06fc0dd806d093d1d3e070807719760a1413d87db1cce06e424fc16509191256070807700e209cc13d88a3196212540d481a519a232dc303816305be26fa24ac0ed01de3512246ccbf19960cbc66043c986761c7203ec3c900fa0cbc19d8dd4879336b46dc83351b6901f603e8dd8863703b4077831b0a161434006431b81c201dc14280ed04e603bc1e4800d0a320c6c30881691aad0c6e24680ef01da0f24006851901c201dc038827304f60c6c9ba85c10c2612540b1815f05c234fc67a889a892b0a14074827b0376228c459883f28ca0104463431b891a03bc07683c9001a0bd446880e100ee32ec038828504e609ec0bd819902be125418d8dad1a9e127c0dd8dc11146069c3a48ce2892b0a1413d849505ea37646ae828504f606ec70f88a3034e33bc3a4c39711950c6e17a828504f61d240dd88a31166230c1978d5319ce378491685f125ae0c6a3a4c8d1093f0a1413d84958c0e1f6c0dc9320891b03bc07683c9001a146417a80e100ee32ec142827301d632fc6608495033205a42464495997632fc07585c10c2212366a48cca8793038403b8071050a09cc074827b025a04bc28d81990b824dd430981bb114622cca32883d118a010466b407d865a382a03bc077079201f40b28dee80fb01dc0978893079236c42948cc501c201f42c4849f091a0e0c038828501da09cc077815f033202bc37686e90f5a003417a850b1ba2170419785510bce48721e4c077025e224c03880ed01de0f240b2815f092a0bd40064495892a36e469d8dd906ae004c0c18535257a0cac9328300892b127c24a848d093617ec21a8749206249843a785510d763da494c47499b5a34c42a88f690a56025221ac333067236b21e4c077025e224c65f80eb02ca332c19c871c80fb01dc097889300e203b4074884b02c6057c21a807d196a332c6688cbf197a0064295833920661eb43a386e90606050495a83e703ee029c659407d80e201dc09788931096058c0af843504e60a140cc849f091a0e0c9448749079221ec1a9833900f90f2624f807100ee123409788930706212c139828502be06640b18435079203823a4cdd91a76387c6dc838d03060d5c5bd4435998a36c46fc8def1b3202bc21a833b065e37ac6e883210ce238021e4c0ed01de00343b6850b0a3217142e088a50c3e0e8c35288a880fb01f40c183571a7635043a483c890f7343465f484b82ca01de3ed807686a7127c24a848d093633040c1929880ef01dc1428cdd19d601c4070827b037221ec42588b311822324008818313ae3da437586ef0d961d345a4903106a52d262a0830d069a009c3ab8ce693af33bc0d28d5c919334ac0d28cda918316249b9484b80e221ec13d8285037201dc1398cdd0332212c28a889103060c94699484b9096224e07680ef05e60032425cceb00ee127c076848d01de0e0c425800c90f701dc660875791a20c9203bcceb00e20a1413d8757037221ec65b8cb100ee0e3c0d289d690f70a143ab887b04e633740cc8ceb00e2038413d82850372224c07680ef11a2003428d88c10bca22ca449c0ed01de0cac5a488d1001a146c44993711166224446481831e012d266988ce31a9e060c1c781a516911d5e43d8273050a33740cc8ceb00e203846698cfd0eae341402283331a270cac6dc4d0581da03bc0068045112709cc14083330662202469d8e0b080e10240c18e231a26086c10188948eaf038429b88930ead33f6142827b19f9334e18980ed04e60a040778cb7196a358c95f800d1ac2332c0228331198e27e499f8d051966334c10d8d2d0406238a6b0c55f004a03bc07583331ac245e26b1cd63205e32fa6b1c55f004a03bc075832b1f6633449cd8ccb0bf648746b0c7ab0bc64d740a9487b8fb621ea686c1831a6121ee28c8273050a33740cc80e10a16127c24682f3070617042f38ceb00e209ec0dc887b1a1a22cc9cd8d611aba353c2a8833324c13376675807101c2127c14280ed04f61234077812d25360e0c468800d10961f6c0dc887b00fa343445993210bce180c6b08d5d19ba353c199838f003e1dd26b0c55f034a338c195926119dd343646388cb06ae0e3c671487b996e32c41c781a51195212e17a827301d209ec0758cc11b5a0d5c425887b01e60454686891101ae0b7a675ccc500e201e46754d57833217026a4c32f0e3933ae3ed8d5700e20a14076827b01de06e467581a51a8b1fe43fb800c9a5b34b46604d3f83063512682c5371a0934b61c68cd0879317cc1c683c89a0b180c95d4cfd8376228a67ac2d91b5132be139827b05bd26fe4df89dd138a072450849dd838a07344e749bf937e32bc4ee4cf3a50216fa657c1d313a91f9e29b93b50b8101b6142827b01de03ac036928d0649177e01287e680e301c46be80e10bbe011419d833d1ada32ec6ba422d845a197a2efcd7901c2)) (q (ReplayFast.packedGroup 6 0x4b12a3ec25d280951ee1618c32a6970a9c9a554798c6e1a3a698c5b51a6151de282854322694d3e288934ea8eb1c6410352ffa4a2162497f5317a3a64c5c8ed48a585662292930c00724c151ce159828a918f055c12a88c6a8e305140ce546f81a6043aa36c14502d9173e00380628af3173c2bc85fea8d7195c22b867ea8d3001403354658dfa1ed2a31c63b192d4f46a3193d117cd518e1248245183108160f18204a8c3055c166925ea8bf0654330545985a2145428d85db2519511e28a851b0bb550ee0028050a86f1ab49e75417825a04bc0b652478596491a9ffc1ef04754fee16593f3854a0b929f5c2bb186518e6138932c8c6750dc0b645038c6618e428153d5812218ec10353cb88ae4f2a9e8c24717b54ed615e8c5ca737188ca28865ea6f34de44645383837609549bcc27f19894dd61d68b26a6e707bc6624cf3817a4e3a0d9c53f19e506be0d98267035d4dc625b809127d54dbe282864aa6bb14e43254f079e0e1ad29abcc330cae328a9a6c29103214cb696481bea64319848a053138012013a987c2af0c8a130c35152eb85464bba218c47508614afe0bb8049254506060c0868ea5770dec2e1529b82d2086294cc1bb037a05dc0324c498b2e1a523e9cc491a66310a393c7270fa54a36098812f03754a0614f81d50b2e1e9c995868ea4cb425c7fd818b1cf9498603294589dab05640de450f8a1e16fa061c0c300193a5674a8e9b0cee3b5274ac66d0cd23a520f6c68703d90df6260837ca4970b2c6b852118c46496432451d187c212828d6c21722f24adc32451798426151c10b50318ec61df41af848107e91a5614f819126561a526a4cd4920622ea289ad28702d93c1e2638f06a063072c0e38b6c9e0f16c43514f018ade197a77fc65707ae115c05684309def0b2c9114eed890a1052104c27f0412066a715c5130a32176a711c2cb05c5387e2488047006d386e78382271dd9382e0b6860f05cd38060f482369097212c0cc4df99a7e06626f9d309021537be32482149bd7158c32f4de187ca12826eec5d1191d376686a90d10bd2434a6e8d30102d905262d781489b830a543484dbd817e037a6dcc0a504311736128874e836316440c8417182e217340d846a18b621a826dac5b50335035606a810e9b6315f43004da987720bec1b04d99890e125c1c44d8f86b643ea6c4c277042536162da92f69b0702dc9f04d81875a0c541cc4d7d828605b26bcc46b07b2194252ac0ed03d62952699d3f726f234ca6bac135042535c6918802b1a7535b632482169a6712cc2cd8d329ac700240324d61857a0afc5764d5d848e2c126abc0610019354e3e1873c989f32cc6274d4f857e0aec5824d49839607445a64d45a60a03fa0f6c1ed0515198e28485050cc535063d986ea9a7f05d40334d3b80ce48c263ec3d118fa433a699c03f074e4fca698c2b1009a067a696c595282d1c1e1b187350e0d34ae05082ad0201344e156921a82930aac0a48d0d82e6066a2ebc5d70bb21482371c2c30dc51dd61958774801f01bc0074b4985922d22451c55f1145341625293fe82fb0a5c0be424b8aa2092a4d7c021135d27760e589dc99fb0f64a1d46438746190a67ac2ab27a1087600b821c81cf0074996402981ce00a23b6c5690ed933be01291ac99d714dc8e84ce7802e44d2671c29f27f5338616581268f7f0a543df4cdd872e17b42ab81a90b0e175266dd2eb0cd219c4337912884170a9c07e41978a86065a043c20b010d335e2a2934c99a7132ca234269859606520c6c2690319334626e846f09f1333e3eb89990331332e02980fe998f0abc0528645042d33160ab9312998312ec1e584f4997f15bc21e927a997b0ac49ea4cb79992331c2504cb584f209b40cd4cb3855a03f2658c1cd25852d2691c82e093af1a9c93a490b89ba1aac27d48c9859a4842463c0bd059e08da462c27f04de050c0cd48c3837e00ac00648c1852a4ec2459c4211ded22962dd86a0832f065c0a5415d8ae649ec26f815d021d1b0626a83d70d8210ba043c0871ef5228e01193570a01221629f936e90a71a5c3abc4f30d5916a677f81528a9f0cec925406d8b5201b2070c75701c1123606e816c886b01cc2a740e181c20114075848d0022266438e84351ba20cbc6d8448d891a0112070c045091a214c02280eb00222664070871c8f8f00943e3487b803214d495e4853808a214c29b88d10b09214e022801101d203bc027884b8b6a0142246c48d00211b4e29a86d2907f14a4180476d8b1218142ee40e181c237ba3a7c0c101bd1b463688115023a214a368c847022e24922d4c0e901d616a2367c8751072048c44245a9893e21d408f8838893f044c08c8846891b0dec97a40e19a263762022c04501c10d4e4e0804113d1011602287571bb901161a98e1b01d61c740228df3065e36f41ba92f486a70a1413980e901de05a4008819b009d01160228353199e0a14139819b01d203bc0274045808a04b407680ef2536003417a8dbd065637721a9c03901c10c6e08b8b0883b712dc150869280ef0e6c0ed4071834e1b444c8401181c20a14139827b063600440cc81450b5204b40b388d119c2148403882df00d901c60708077197609cc1428011033223440a2812d19c20c6c2d4852105ea059c0b485b500e209ec16f848d1272075c485401181c201dc65d807101da) (q (ReplayFast.packedGroup 6 0x3aac2a880250b5215fc0d187ad0f5601ac3a3875109ba008c76884ed16e9008e10e80231cb6032c7304b7581b21544012857f0b521eac0d1875126ee01ac97380050066107c24680d302ce11bc087827704da09f43c391ad0942052c28483e48daf025436b439b873607625b9c1852579299e533832f066a3a82533ce9d06763aba04ac7d7061a0c2ca6c8545097205b406b9025082d005625a8e670796015474686070c1a179c00a8e591dbe399c36b87d7012a39ba36bceb9065e3aaa040c0730101025673381851d720cbc19a80951ce248b40d28435886a1bda04ad4d91da100561e58055073e179c533852b012a154c36b857f1caa1eb40c286e9002902562958e791ce606142a880950029299e1e585e714ce39e472a8e6b0dae1f5c2948ea494cf179c2928a671ce6393436bc01d0dad299e72c85250bce007c73d86d7834a16a225ace670796015474686070c1a179c0af94db1d7239bc2a88055073e14ac2bf87ad0dd200540c28ede802b2dcc5338b75027a4af443d8345096a0a6400a86d706bd536ea6d83351d71536e75c832f29b63b42734c1851cd153761cd81dea9b711bc1858eaaa9b311bc1854e8d8c1a3a32524d4d91492166c51554d98b32165c51654d7854e03e22d4c5530b515356087871ca9a71374165810ea9a3087c364515fa2be46448a883372339533e86d90c1065a42c296bc025034e264496b81d8a2bf457c8b5832b2385457e189833122bd4b9e2af92e6a99b44541969106a997442419690faa2bf457c1969190a99345ec19691aea98f07fc8ad5065a0de0cb483254c589b64f32632cc6514420ed45154c6587860ef46324a1787820f1c50b5025891e13e280bd025065a405aa61c6a90d3d48be25c8469245d517625b84e524de2da2814d45d0b7a1a24814541d85521aa41724dc184b25072348c7cd1b81098e230863509661a0c1eb84cf28061e743cf877d24520fd4348868d04c60d443c854c1854a4a2aa5fc1d305b552f625589a4a9770aa435386a0a973090c16d53efa77a18f49f74cf384a633ca77fc4d71dfd214e309885282130b0c0844a9784aa2a5a6c1c09d1b05334625c8cd0850b0a14070859104e6067a9e9c29f27a5420e25e908291874a34461418d852e06329dac2bd05762e7a83ed07d1e163d6c0d38f1aa0fb41f49da9052a96f0a7c34854b584da08ea04bc09b012d52ce9fb89c486ff0dfca4754b182f2163aa57c2af0d4552b60e38b70a957072c0e88b50a95309dc1368214a94f0014029549f825a527aa52c4cb0d45528e7d180f31d7952861ee80c8a93f04c40cd549d945e0ed45114a658b22038204bc3e1012d298ea4e8a650396298aa4ec1d1038e29caa4dc4a7094a289aa4cc18503063afa9a4c4cb24c600ac66547718a7e4d242e2473f8ee21cfaa4bc9d313c2071450a54958956129c2528aa6965f116c2308b2e84130aac104549388b6118464a4647882a105c323830c949f00f4527489191221fdc0e287f0912307440e58890a923143428d85c4812f07ac04b48618a0a21826c7cd8f22350c6ea48831b151d524608e812314ad523e2a08308a88b0aaca225489941a18d4509547b807e00ec52b54638196043a9e1d34b2785513631a9410a7fb294ca268123023a263a9f5c4a9094e2c826bec25b1af9286e230846514354f0e5698ae3038e26b283ec1a9034a41f29dac1ab21a94dce28885050c9137be09681330a3e14346f7469582de18d42cd8694a6974d2c56781cb134d4d2e0e281d113514cc6742818b200530e62328461187145e610b86231adb45e46b652ff8b360a7c998410989ae02b40845275876e36c2813c51d0a16193a218c4310f2d3f3608c8afc9c0b171c6c690f49b23151c3254d8d9b1a518c6044d8d8c6e522267ec4c519f931f60da82309867150c0a54a839ff2052c2a18380914b44847e6842b22111cc626284148dff0344087447f8b0a05b2135ca83023e2f9a132c1ff03fa3e22103cac5023e316a0fcc245227d06b66548731035a22949c08c7d18b906b63988e05286a334c15a80e90d0a25fc4c18ca9171e075404c81ad18ba046459e948f18ba2e3c0e08c0b052e50d4669945724c600e404793f90b2218c46548bd1276a05bc9fe8705052e09946c88d8d201607e413541ad971e1cc47028ca903aa0704605829724c600e4a1a808f27f216446698631056a47f49a58c33167a078c072947b14322f440b793fd00b2409c37f870308fe1b74919871b021206b411182069c0b1cc45638113023e2cf462e82cb24e91cc66548cab2702317408f8119052a075c5638b3d25fe487c9428c8319320efc2598595278637745e882d1032a323c1e88ca3068a135470283d70e614bfe9c08c5d02322cf408f8ac71952075c6558983171e165c97f8c8f1a66320c9be8c0b26e64fac3df52ff995632a45c7859717a243ac97f8ddd21e131f60eb8c7ca91f522c1688d57010e042c1458177249d4e1614c9384a91750d404c8d57289d4e162589384a6e7513ca4588c6952f02e49b94a5d952e047c08c8a5c952f2a5c0898b0ea91704cca45548d852a090c9de86bd8d7a4b0aa45c1ef1aad29e6576811314f1522631a8c00a90f00e493154798b2e51e2a42c1ab20ad520e14782068fab165c3df412b82561f540a85481852a1a4aa3fd26319964c14a2a52c58ade) (ReplayFast.packedGroup 6 0xb645d3845d01a6383a11fc687051219740eecdbb08760cb4707414f82d2057c6af80131bb6059c6cf827d050608dc69286d504461be43958d7f1b3e1a1c13a827d0d0a0b7c16c9367183607dc31b8d911c49004e0b48d7f02be357c0b3814f0026357c6cf8d2504460a0c13e8237050e399c0dd8d7f1b3e09d413e81dc829f053c0b4815f1abe059c6cf83291c4e0894141827d047235fc14382751cce06ec0eec2df05b22e620a7c1691afe057c6af8013834e399c710400182d20004009814f1bb5004e00081690026178c0b38d9f02be357c6bf81dd1a4a1d44012855f19de1b24973899101ce068c10f83eb083e4d44710414f800205a400985e302ce367c0af8d5f1afe07746928687047e33c40d2801d01ce053c978854d043e113c713423f82be0a1c13e8e6703761f1a0eec6890042140411189910a9a053c2d48e208003000400fc49304fa5352000c16902be059c009823f04961eb43a380010a9a154c00f876c8003057c0b38013047e178c343800103ba48b40a981550346087c1f5831d0ade113e2228666863b1d442f1899102aa087c0a981a30cc21a2420f831d0e890fae10f80130bc626443a8816707d6369c6d18e671b2e156c0698d9c87d7004c2f189910ea2059c13a849304fa122c9788cfb1c6a399c16f8de705b24b9c20f80cb089e346490d8a8d1ae203cc66a41dd8002057c0b38013047e1d440ee8d55063a107c3d7854307d51ebe6a6828704ea09f40dd87ba87d7057c0b38e6083bb057c0b38d4d0652396a00fc15f05ea1a24343812d051214846a885471aca339c0658d0280030fac19483eb02d2057c0b38013047e092c3d687470bc61a240008025003e07740d3874585fe378a0eec74504ea09f416f81a185b22e8200fc2870d0e09f40d181bb02a215a410f82890cce36bc21d8dd70e86032c687400182be059c3a283eb000205a4009823f04961ebc38a87ad0e8e1a24143827d1aaa007c66f8b9b034606ec2b482891aa220fc1a682d9034207740ec807902f64c1465c4b9b8e8a09d413e87bb85be0b64249827d0e3a281c03c8d7119710fae0af816707d61d1472d80250ce2379a3a2cd97004a35321f5c15f02ce1d1494e83eb0f75214e27b866487d74a7442983eb1b4d214e94e82250cf6385a3e3c06b0f5706549484745850609f40af816704720a1c3a28b9b1cce06ea3a2c15f02ce004c11f868903461d146b381a71c6a15ae2b585e48e8b059c94e83eb8ce219bc6ce423f8bc6352c6b5933d1a3e19c46c5867b1af60c8421d8d7329a21982009c16702d21a143a280131afe35ac33b8d870a8e19c46c5867b1af64cfc6b792710a520f9c181840b002e341a009c7ab0e8a059c0af81690496367c6af80131bb60fac9c4823f1c1e034c69243eb82d2057c0b387ab0496357c3a280131bb6157c0128e2707d6054c37d875525ce107c3e385438ad2150a3e3cd5f050e09f40dd8e210f8e33c4033802b0bbb33346cf827504fa0b7c03c82d913a9150e343865c8a4f141432e43eb82d2389c0af8d5f0d12068c0d38e2105ff15a42f242898d121a1c09682f30a921482009c16902be357c0b38689050e1274144849304fa122c24c812d05ea150c6dd85271c4e4b1419085230a8e051470784131c4a0fac9a382ff00260d346669305037233c40d28bae8a4f05a40af816705ea367c344868704fa0a0c09686530472149c29085470cda38922d4c1a30bc9149e6af8225050e09f42b585268a870bd46af8d9f0d120a1c24e86870512124c13e848b050604b42a492c50a42389c11c856b044a149e0dd8e21034e2e6a125c689093a0a24249848b025a092c17a85270a924b142d445278d12149c6a68d950aa640cc90e8da30bce4ba2293c2f50d12127434382890926122c0968527258a14842b585430ce2372a2a1d0330ce238d2293c5430a8e149c2a986771ac9149e3ee86771c5d092e344812d0a4e39ac3b685dd034636841258d511cb648742b481a0849719dc3ee824b1bbe36bc6f2921d0cf617ec6eb8de910a6374a125c68719de1bec3aa92e7083e092c33892d91b95092e33b87dd0a52487433d824b0ce2179c372801b1c2e380c72188531c7936863b686890d0a365c6ca8529243a092c2f385f724aa366c6d58da10d5a01a42de45dd8eda17746ca90e924391db62a885531aa9177634487dd1cde15a42ee85e7243a36fc3b68dce9cdf19dc3ee86711b96006c71e8de70a5219ec1258e171c06214c7214e6b8d121a1c09682f30a9214842b485a89cc3353472dc6711acd16a62d48e598cf619bc6d345a98b5236746d3933f1b4b19a46d245a98cee16a436bc6711c2d16a699f86711c79149e2938d971bc640cc33b867b1b5e379499f8dd68a4f15442938da30fba19dc7168e330b52370c99f867b1c2516a6294867b0496384c6fe88531c6d149e2a885f1206615fc29185250a4e1b5c2d48d951aa236fc33d8fb31b6e373c4298db28daf1a24343827d05060bcc29085750dae00947d989910df61d54973841f0cc208dc708867b01a62dd2708cda11976366a5bace11197637b236bcd4d1aca19ec99f8d5a8b5314a42938dc4896b157c073821d8e1621ea04ac2a9298500561e5860d0c16015400a8ed6804700942d440158796015430586070c1a179c73384b5002a3b7c02a86d7012a1f6c2928eb91cf6))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc48a837705f216440708d91094235ac40783d29b231464285868504ea0a1c00081990b7d203e004849309ba01946c880211d0a3c6c037880e9b23002426e8065092600846c88e5100e6203a6c8c493004201e44074d6b85e636dc6c84a6780420bd4179832f14ce35ac8524d9585e636461e98d1922d535ae010832f0a32144c1798d6b1b22176c8b24d918be201e44154d6b80420cbc179861322d524562c880e10103020438986130f47479c010832f05e645aa395c2f505e608fc70747138a32142c2de86850f45020628586110e561e8a010c2f5004241a40b2919305e6451419c918501021c4a3d1c3d51a324f12040c2f505e64514010906902ca464c19c918502be406c29a8019216a00240408f690f462dcc757817b1b21020617a919d05ea0bcc8a2802120d242d40af901b02ca464c19c91850dd61ecc29a8dd71baa18343098d19232e46540c28d6a80430bd417991450102406c6ca8d9d221605ac8c98339230a0bd485a82f3228a03447ee8021233a18343099197122a46526cecd9505ea020485a824105ea406c0a682f3228a05b46ce82d90bce14d400c807f230a182c3089197232a069c0c2839b16e5367617a82f3228a14d400c919d0bce18243079197232a069c0c2807716e5365617a82f3228a144c2858713230a0ce42c291929b23014c1bd91948103020417a82f3228a05a48c98339230a1c4e17a8dd71baa4674294cd1907a5020617a82f3228a05a48c98339230a059c2f382f5232642d4885850b01023d04294814b05ea442c85a82d91bae37548ce8d1900120f34033937d25d6211c4038121124914a617a85e7221642d48c982d905e645142948dd71baa05ec8ce860d0c2634648cb9195034e076438987291ad7167c1a683cc9acf434419790a49acb430c19590a497bf0bd41798bdf015d353681a818523bd352e0c18ec89a8335048a9832f23713506199832b22c1349e8de832b22c924560c2821d132123de18a8914903325b431d88f690270fcc10188e8901f3464407881d062a204a407c77309b6206461082fb0976203a426c4d11099348e16892309a4312eca294d1f871a258268cc2f705f213ac27884a09a2f1c2c3a94d0f8c2a1612685c025034e4dac4c84d078a26142c2c24d0385ea0bcc8a1833b230e11448af850b26c933ee6a0938699cf07a466fc2ab27b93356168810e999313bc2748c2099730fcc1824bafa1b210ac7e24b9b844a069c0a8408185b202025b0c3d91dda4f32546c2a7274d268626e84f88d270a7c2cb84a90d2520fe9dd945e8f8f14fc34b931c8f7b0dec8cf45338a6607fc16c94dd02791eee20a93e7082d1ebe33991a48edb1db43d787bb067a3f7c0828f428f773f740828f408f5f0cc419993368edb1db40828f4d1e960cd479f476d9fca3f6c19a8fe28eaf12e427b46d185ce0b7c15486ac8d9f1b44367430380320c0a04ac4bd012901a603484f883bb07747144409834610223aac6890d0a180c2de456d8ada1792116c6870ae208b23a8c49304fa1d1e06994d48e8b1a143ab472b8d121a1430885bc8df713cc34286150d591be66ed8dbb065637c2378c0dd1af5167e2c385e90b3d1b5e343856f0de1199e13a827d0b5313cc16f86648ad71a1c2b882350ccd150e3348d6488171a1c78044098d1215aa203c6870cba197c20f821f20ba4b9a144c43b0cb9067e2038648829f09d413e868505be1aba009c6871bd500060af81670002004c0cf828926fe053c141827d046e124c24c84490cc1053e13a82830642102c2a48ff3267e102410b814b029e16a46cb414f8642102c204933f0eda0a0c13e8237050e09d41998661083e150c7088d9b0b22053a2a1c6771aca345c3de8d2688171db4141827d046e150c1978d211aa2365434386850cee197c3308dc50a0a107c32487bd0816342a2a1c76d050609f411b86870d0a365c6aa8d230cc2107c3de8d0f0cee197c6f28505089f102c3244289802600040b3844f05121b5c37c85430ce2365a2a1c32f0a851be66f3832f1b951b5e99f85dd8bba369c33b8e3c8bbb19c46d245a98cee3792144c2891cb2375a227c19f09261264227855b88964a422a9c6711b35150e6e585018ce23652227c19f02ce124c13e810f04fa09d416f848b01b2486c18f83eb88da4a4218fd3fd14ba26dc5078115134107766d586711c85067e0cf929d03b9092e72c824a83bb059c0cf83290026092c0cf816706523964009419f82be059c000801303ba034c0cf431d863a0ccc19c8dae863b374c1978db2833f0a0c13e8239050e09d411f85490512365c6b98d551bce375c112833d1ba632ec21c82df1bbe067c66182d903122d82144c33504971b5c6ce41dd81a608fc14481dd1ae60cd46bd423f847e0cbc19a8db6847f375c19d8dae83bb14142b481dd050e09f40dd8275065e0cd41998d5b1b3a37b47098db7034e32ec21c8b7505be067c66482d903122d1a0eecd970cf6375a0a7c439033d004e000816702be05a4143827d1b3e357c6bf80131bb600942af814f047e087c1128e2703ba14142b481bb1c42069c4c886fb0eaa19846bf841f08760c7c707838d065a37c46dd84390bb90776343828903ba199a11fcd7f1b3e09d413e823f05be0b6460e423f9abe376c143827d050608e411f865b0ad206ec7108d7f034e367c13a827d05be) (ReplayFast.packedGroup 6 0x9e17a80210676009c80e8021067601b428582f502be01340a58135100e226c0da937d2626211c01d8eb0836b226c40382f500122444029803f1d6104d617a90b720d60a8c9238a1905ea00240318f43034a1fe4434805b1195013617a8021067642dc835804d054a491c6b18f43034a04d403987f8826b0b24968404d85ea008419d806d100e013403c8eb0809b01b440382f500420cec294910d05e60be409a804d036a3e7c93f83ed123506d642382f501963f7c24f8121044621d449293bb120104d603682f305f20024488805105f6246c0518730804f0bd4010833b1bb60bcc03e808100da002429a8019216e009c403855f1d6204d40bd887b0dde1d340da891100a20bec942891a836b0d340268379060a127c610845f10ea1374492413585ea00240da889a804f0bd4010833b0a5244340ec906b010242dc00c853505e601f40048027026a05ec0dac1850f7a014a09ac0190a6a0bd419d8ddb001221ec377874d05ce346409a88a900a6117c1a68304826b144c60f94c1250d009e17a90b7026a0bcc03e808100da3ac40c186ed0dd61b2c38a855f0fea077c0ce82a50bce06649238713036a0d340138f428abf0bd403c90b68a53008419d82f501ae3e7c1f680d700da008412e891b0baa10d6232892483b309040a6813502d9020601082f503b20204196833b066e461a0ecc02105ea0bcc0048435065a0cdc0b4816b17be532c85985350032076443d86d323da1d4c0a0817b1f363ab48c681f7009e028c81341d9804201b421a832d066e05a45ef82f521660bcc0b290670a26142c37587150b0a457c68185e70c1e462c8c481a7030a076221ac2f505e610d48a1806d004205ac850852909c601fc8a58807104a17cc366882a8a5f1b342c2452985e60bd485091430a1601fc403936505cd10d617a82f322be0bcc01083311a0e183c8ab860922b2179c851806d02d205945ef9061030a4b5a036c0210a520cc4036843501020bcc17a816b29960b648514435804214a419a806d0d9e0bd4179843500fa36ec68c852f0abe039a21ac4350d9d157e16c90a68a530bcc03682f50d9e36b46d785291a321c4487c852f8042034406b855f08ca118c297471185e601b417a82d9214114a6179806d05ea008404090a102d60b6487c406d80420cb419d833705aa0bd403687110a52461c0b591088a53008419d832d0d9e0bd429480e71bb6034406b8d191f3e157c1f684650a5d14a617a816b0c2a365c294471185aa1b3c010832d06760cdc03682f50e220b6485b8d730c2a14a2388c2d921651b3e01086cf02d61bde17986f68d9f008417a82f30d9e0b64a6746f78dee0cb419a91728def0bd417991510676469a367c2f505e6533235dc4dd097e13e22eac2f305f24cd22afc45d004114be17a82f312ca2d844b9452d8a5e2dca073c2f301ce0cb419a90fe81cf0bd4179910d067643e2040c2f505e602048a3833d2285020619a833122a9008617a82f3004202046a081651aca039c831852d22be179c8a98d410c12183c6939163071a161c1bb455782d60b9a296c02105e602046838d4081cf0bcc01080811a82144c285858500420cac04080e723760bcc6a082f50c1e457a073c02101020bcc6a08165065641c42af802502d22f7c6b28009062e054c37393531e95020629680e702d240f401085d5004a155c29680e701020bcc8b591ef062e1b9c2f1899123e6182c71545d58a5a039c0b290808aaf436c296c0e7086b144c2858d0e862f061443d4153830a12d2073c08100420bcc0a983170bce039c8b08f5723be14b421a860d23c243442ab8587072e06a466e8377122a1edc83c82fd0dd2057c5b99034886b479c073c31702a6020401082f3065e3cdc8b190a50baa0bcc010832f062e15440a98f370102458c29286bb202a1bdc073906302c643f439582f500fa142c28e86eb027a4ad40fb81ff1f2e459c8b590270c9634640b1851301961f3c05194050d9d039e2f382f3214a069421a80e68def008419782f3062e054c79b808122c61aec80a818521491aee2a8815f214a418c07386f70bab1c4466e8a6722c90c5e39582f305ea01f40108317065e365218bc15305e602040108f5723be38ac8f0839712b617b46b3415385e6054c18b872b05ea01f429491e68b3b137425041538012019c010832f062e0bcc0a98e2b22c9054e0d1808105e6008419791630aa20c5c00485e90b0e1674831802502a61bdc38885d5062a01944ba859f85a206522cec2f322c6058c0af815721fa429480a8903030a22b468682a5055624a412188f0862f020401082f30012179c3d1834d0796019403381a3062e0cbc85291630a4a299c30c91650b3a058c0af90fd202a06142cf87b50d761c5c09e824903b116768b285870a4a15440d182d120c606ec012815304e21bd492387290b3a1a2c3584a678c1a45aa18bc00900ce008418b85570abe47840db9078862f020400487a300ce01942f383170c1a479a18bc2f322c2477c29690d103460b441a680210a16478448a831714ce057c83c925f02a6052c37a937d0e524c7c3798ec694cf477c29690351a9a33ec43d4915a3be161c1bb85d520f21edc0af87291a9a4e1a3d1c72b05e60bd403e87a31a320f321bbc5571a1502062c880e106ee0dec040480f890a486a1bbca6706ee184430991e686ef)) (q (ReplayFast.packedGroup 6 0x5442048e368a2715a4203450b84da486a24fc3d908d2104a17cc27f04e2084a0dac1b505f23aec1aa8ea085f30d641ad9152836b46ec764835722c5009e05093dc8013144c28e849f01d20be4285802708da12fca1c90270cba00249dd84dd036a1fd461088071c790026004888f023220da285c8431305127e40c8983004e1144237846d0012217c4b88115111e4eec0da89090fea2634123944c892b1dfc3b242f99966142c28e80fd0e220be21cdc1d70c010026004893281eb0a8407a42f59e42521487840458592497a004c009054a491c02287bd130500861528a1880130e6c17a8021008a144c2858009092a014ca0d814b093e0f4224ac39b05ea0084289850b26fa052c24a849f84ba077c1738615226912561cd8495054e097402289830d5a388c3de449584160a9c010800924c6132c0e0805306f6409c351439b873601144c182cb0f690e6e12e8021073e01144c1922305be0aa43da826907361fac41887ff103a18dc267845b28b90e6e15480451306048442c839b10a2213418bc4a905ef1e5c22d93be85eb0b2412e80451306410440c42f3a77e1a4a09ac0dd01a21132010c2f5128204d417b82f30012013c1c18485106e00840048e4900ce0194164946e85eb04d44a082a709920c5c01041df854e4a2a09ac0451306211c24a8165026a127c17991570a3202bc29a81df239a0bd48c49075004a431c0d389910dea1ba43768ebf260a3d3c0de87488a3305a424a449f8a32142c2e285c1280a05ac24ac5190a16125424f85c0892b04d40ef82f505e646248e69157238a0cbc24f8495218d04d630e889b0b22077c09a85f7260504d630e81df0b2204d430b889d113601144c1850b05e600244a688ad109e20e40c480af02964c3c4b382fb00a63a7a30bc6a70c2d04d630e849f0269187645c89551a0e16440ef861d0b361a9c4c6489b893e077c8e382f322aa226c862489d913a24d42cc8938913704d42c8850b0bda253449c88ad05f606144b380af261e052a41cc1850bee22b23f7c18b0306431a24fc1df0a32142c30f861b0d4e171221ac001015e06146bb404583be146428582f5004e10d435586a909de13a4279849f0b7e348409a80451842377c7168d1f1be9127e1528027086a13cc27484ef0d561fbc2c880e11842127c0a747ef9136348497a8c210c070a1c3f7449f81ba009a21ac027060b0374173421b84a61b320efc8431306077c013846f2872409c24f8cd3131a25044218983004e11bc0ef9439204e12fc24f830509ce086c21a449f83be210c4c184bf01d2009c6648275062f036490d43059086260c013846f03be50e481382f505e6127c8c091db065646d20efc8431306009c71585130a1614740ef83cb1a420c5c302860308da11bc324865d01ba204a0efc305107238ac42189830d56009c27684e703be308413e827505c920e641c8e2b1086260c18286ab0a32144c28585e5279e0b9c2e2816b0c4120e6715884313060c1435585190a260aa441c4305860a24ca44dc011184209d41438001033121fe1298c1e889f113c1094843908624cc41b811b0242223c42f8875854e491a434d11921f60cbc8844847908e2552427c2f505e60ed486290a3065e42ca423c3a312c1210e09288368d9f0a8c3674839a74e179220dc2fb23010be617982f90146106a415c2a5248d20960c28532903320dc090885e9027204c40c92070cda44ca40cc6690cee4502409d13f243219c49024807893e20623fcc25d20811fd6484865712f11fbe000819a8f9f0004143827503351ef641b811b111d1ed63da87eb023620e23dac1170f691ede14a8d2c8f6b04843f747a398ca0eec50b47858ece1e823bbc4e527661e7a398c5b127f11cae25887298c762fc238bc4cb056a4fe43508716862f131c18b47178b66332a38ac6a70b66508a389c18301e91c4615a864a8def0ad408046cf849a1dda20dc4c5083514a615185288d971ad40d645d5852a1e122cec29b246e4ef22afc42b1fd914be4628cf4893f18d424f452983d2093410b428183d20934163823684e70e8c1b3421b804e086c610852901b20bcc6e6827301d20a0407582f9042e346c20d825907e6213c48d811510fd14a610d8c2104e61a7c1798dcd05f2036468d841b07e625b424fc63711d1086e14182750002009c10d849f0002351c1798dcf05f2347420d8812893f00046a380db1b5607fc47e421b8436036c10a443585ee0be471f8e4109410e6e15382a310850de63cf84e4862f0bdc179943e860b20dc08f885e836b12f434282f705f206d20efd2f5002106d6075859c826b263409a894d0b3622b209ac5950b2e2282040c1e326e101f65d790b480db136c22440279282008609a806d0a26142c010816b0a5d00860108027065a0bcc19a8081026a36ec17a807d1a321bda09ac02108ca260a036c06d004210d4013806d026a01b401381b500420bd417c844901961754231891a83b31a1435741b589b604d647b891e81cf42e47ff818b1d01013615284fe804f009c285851302ca05a404085850c16184430a85e7009a01b401082f505e6405ca6794c9236241940c28317034e0e6a026c081004e144c28582f505e6161430a9150804f01b404082f305ea01f40138daf009a039c4928d1922a1039e2328020809b009c17a82f30042451c12e867b01cd) (ReplayFast.packedGroup 6 0x49a004c2d1001114060e292c289274ef49379402891714e4938434f895a0d3c3c8440b854e12fc904921b29a6102c670400989ba00240874227844e088c82a444f9f9208947dc4435897a137415a921b2412049c087840b80560022204c4db045d101e2aa8b9a87230dfc18485450d4502162c5802f06950026004808481870024061438f8012493a1c6c00929150e2e0048d5687030024461431d801232f2180c0090bad031600480c485d3002494142e18012168a141c0090b5909d6004863e8497002497941dd80124b820cfc00905d105460048520801b0024006414f829e3d6c1c79196829f0e341c88f4081671ab40d64013802602cc0a8824b029e07743338275253a09d413e8283046e1b5c170819f0602380c19c8dca86030c0419c85528603067c28042e184ea09f414182370dae177213ac28304ea15dc181933f0d0e09f416f80d30cca08dc2ee865f0cc2141480092c6829f053c0eec7510495053e0ee801301660544125827504fa16a42bb92890606053c13a827d05be199417086890ad9077600980b304960544249827d0cce1d1c2bb92890606053c13a827d05be19940ee81b705c3186c237880883bb4a2413e857706064cfc180814f0bce000414381bf05c21814039831d0666366c0578dff03ba14ca18ec0011b2e34d46f288251bbd0c3e00480d326b50a261eb824d895e4fba125c24d02a202cc1448687092612645d9824a85134a24126c0b3000205442bb816c84074dfc22441d98b8e4c6c20a41a1834207645ab859516b507662cd859717e906865fb8b5d0b3230320a8c1a10166004c000827504fa0a0c16f81d9042a054412641d98342004c059827d04ea0b7c126827d0d0a004c059827505be1ac4191801304fa02cc13a82df03b2080c004860f0df6122c24e83810d0e1a2414485830b021482144c001050e09d40cd88dd11be225447183a103b9080e343868503ee4d7410180d904fa09d416f824d8926122c34286af0cca185427b42038002080c6978d4304023402101d2cf03fe080c684422d8c1e16fa0d0c0b3002608b40d080091a2a000414182750426505c6bf8d9f092609f424582df24360b6453f80f3199a2794039811319e22bd4015924f021d0686116800102da34f46cf8d7f04ea124c13e868505be0b6406580d929aa383c12681a102f6061470e89991b760cdc1c58df0834335fc16c824d061e06841448dba861f122c4e28b5300e62ec498f8cf0849b35fc0008d3d050e09d46668199030601e44e2422d800234f46cf816d03fa34541168dbb049a03647078289865a4a246ed424d892609f406594d4845b000469e81ff03fa38949538d14816705ac059822d1bb6124c24c80d101ba035c69284491a2a020c0b18d5f04aa0c3c3308e26847f034406e844a816702cc116c49309324dfc06880dd0ab502ce11680b3049a0cd411f80dd1c2d09366f3823f8926126412a866101a2037422440b380260a24126822d047e058c143827d063a02cc20384090c1a06ec6f181a716a110263a2866f1bad101e0008d350d0a06140c18ddf19860e2e30992ba81670934144839f066a02cc06e80011a7206141c540b380260a24059823f84ea180c0d086130e8a08fa1c5cb75047d02ce197833500260a241268163063a15f433480b30e8a13cc306866505aa4b5c719819f1b8502ce24e82750926122c24c823f1c2a15149538439243634440598cb6863b355419a832f1ab635440cf8542849b0a24009822d063a1bc43428335067619bc33a8d731ade362c6c3840b049a4c6a18ec66509e635ec19a866f1ae64dfc6c5419f8d0e1a142a2819e86070c7437c43019afe35dc1998d7285c30b8467842898026037414442e199da0ccc67442898926122c12e8852845b124c13e80d129a9077621a8df483430004143827503322664301401f99162f342e88ca48027004c00f816b1c5104fe2b1865c803f068470c813f002608b46b4801f1bd20a2471b81a11c320cd40008d470a560772144c01f1bd2068470c8687092612641448d691766068409f8e18851304fc19a851283bb177c6c9401f803e38640d0c0dd0025007e9bf83250aca007a09fc66f1c85007e721866f1c51004e00f813f00260594343827d050608e411b856305110546000868704ea1a141418150802704fc00f800104ea1a1c34282830026054629c844f26b9004e0098e431b5619b4720413f9b56007c09f80011a8e1a140fb81ff03fa390491e8d1c827f38a400f81dd064237a42a880011a8e14ac6c98685027e4cfc6e78019065e050437786e90e9a1eb418183010afe1f741f3834d0bce2214718413f9c5236ac33b8e40803f04fc6b492890d0e124c24c801f1766111a00fce191bd2054400f8dab0ad610220a8c009025e1a243438335065a38a46e785670a76148209fce191b56054469481a11bd21b5445186f50dd204fa0d0c27d0506053411b840b029a0004249849908960c9c0b641519c3236ac0a88329081105466d58d931c32054437a86e9029a09d413e82e1050e37a428c84071c6e06ec0d381a1027f00046a38331066a0cb47038e291b9e0e2c65d8cd9027e38c228cce191b5610263398e42880f15a4203856906620cd41968e071c523eac6e741518d1205446f4802519de264497881a31c6e0bfc72141518652390c2ae82251736))) (q (q (ReplayFast.packedGroup 6 0x10d224fc4b9093d0dc629c931c810b0dc4042462f8d064f4a2efc2a921050c0e14b947885eb074c3ea42e58a6e51da16bc4d51b0107c65298a5c833307c431740e187ba1052022c1731a61008e2eb82e5116a177c01182a505620bd2011c023008a234a011c63f293e164401188cf117e1fdc08c812510ce23349dd84bf287222f490d88bb011e18dc16b4023826204b431f949f0b2203842da85e70a2a1434097800b250a0c2434786f705a2065492081bb24f606646a38d691b9e1d5430383031bd214d40118e288d1f527c2c885b50c7e4a14348850d0a3e12fca1c921b0c960a3404789890dda0b34168886f10d621c416bc2d70d1e1f7c38d86f88ddb527c2c880e1001649040cc8e408d23040c3769261097e50e4166921b051a023c348892b023220b2348c691023220ca348c90d11b223fc259893c8bbf0b9445a85bd0d22177c378883d0fee044c92388668de316f43a245df8de2177a348c5bd025e04c413682a50d22177a378d4590b9d177e32688be85cb22d417281cb10650b96172892e8b9f16a4326887085eb193449742e5854a527c2ef8833034604bc03f807305ca0b2c2e782f50c1e0b74a0b42f585ea181c7aa4667a72a035c36642e5825e199c17286050c2637f40d38d588bbf0a9437885bd1066073c92385de85eb0bd47b881a521111a863429472808b1a843e7812f008a19943028a8c8e8b04bc0228665288d1d0612a88008e4b096c29546f18d0a199c9c082dd0a2a14342c294168ccf1bc400845d79066175c333892e8baf175c092897e8df3090c0f194828ccf175c333897f0236222a350c2c90de1175e00384bd0df20ad42eb93c10d4a1a8466545d78df21454286812f025a50d42eb847f0e27033430e45d78bae046444545d78bae1aa449745d78df20ad438985d7125e4e5400882e7243e036c9e24713a4c61be2388c8ff058222fa37dc46d1b791be637c888b0226216a37cc6f90ccf03ac34286668df324bc08f885a8baf1a942eb46f78dda21c43f6812511051bb6376811d0236200a376c92102322082361c249048e235a348d447037514ae099812d0a55193642d811f1065180e26e81310016001c4d092fb0d5e18340df8d3a8ad712bc31a84570d2114ae10980a51bdd06ae47581250ff506a60d581a920a1113e26586f6844f089c30187f103a6209a113c803124e075444b40118ad614ac00882c9058e09b428a851f026604b432f88b511a6113c11382590196084a113c12f04b2089a227c1c71065089e3268227089e3efa113c229044e412a326d09d044e3f222b5c011058e2412295c0110596222c00882c9058e0b2c097812d000e23e445a890511a60974031883300b2071c77e8f051e26088c77781fd01963ba217ac5c905ea06a40d38f108023004c008422d8a5622bc4558595113d0046116813102660aa4008422d84ba08b2008c0110515157674580f31f1108b645a822d05bd14ae29589850b32253a295c59b0b2e2522116c22d05460a9ca0b852b0aab145428685848a57147ca0b935d025a001c366852b10821bec027818a8a5704b4003804f03161a2409086d6831714ac0c58189200d14ae73681851d150f5687a8185208d0a362ae86370aa908b6070924105460a9c1ea828d04ba001c173804f0fd220b40ed87e30d8612dc3f887fb0a36143428f812d282e08b49ae85570d1214aa2abd00f212e060c74b452ba1ce40fc0fe871287ab038492082a7000e013c151856b0a56155c744807b218e1934376816b05ce1854a2483d48c9b145412e82e7282e185432645578a361434376822d0aad1bb612e94168a57038492082a3054e15ac003804f0a36143403c80730dda16fca48852b0df218149c046f980fe04bc03c8e75026206ec37c8ec08a5714540978131025a001c308860706e606ec19280671c8e394c7268e451c96395c29594668ddb01fc03c8ebf0e221bb41e94711825e01e473c813103763b6437cc1a7119a048441e46ed8c1a3b7a2b5c007009e143409781310a3e192c37c87110ad601e403f80731db63afc72a86ed002a06ec03347118a36143400385bf292212ec1e5890b00ca39222b5c6f90a1a147c3258007009e3a24873807b0dda15ac863803f00760f2c42446f98a1a147c3258007009e146c2f385bf0df23a24873856b0076210437dc63710ad1be628d850d0bce16fc28f864b00f207542b58eda8023001c074804f00211bc60988133054a527c532828a8ddb23bc31b89848daf23ac31b897a8d1320b431b87fa8ccf0b2c15492408ccb0a9431fc131025a001c425949e84cf1f843f287050e824d3413382da8c3b137400392b1021e0b4403340538562014a30bc4bb278d16f628d850d243e0ac42de949e8c0707440eb88aa8bbf221c08988548bbb0aec15e88bc8b47039426c85a28baf001c9e086a100a516c625e8cc1079616c440545ad9f6a1de480d45a98b52045408c87e88b53211408988028b470d1450e458b81d21a1415a92408aff0c94226456b912a18dc457455d91e618ec4b4455b84da08da2aac63511cd154e1d293c88aa30f043928a2087830f0c1e083a91469150e01f803d14e10a1e52489c9139e16544e841bf837e4a341c5419980020a1c30181990a6718141c045218596507228ec0ad048a195c1618b768a330c549d0448186be12041fb451385a2) (ReplayFast.packedGroup 6 0x479c8ce939d22d5190617582ed0afa0eac19f462189b61882300c01309410f5608c888c86cb0c3424f436187aa0d844c386a506ca180435d86d68c03223408c883487ab20d41ea811f10ba257c4c58d33250a22da1eac3d512dd001e15886d9008e001c90d451b897a18021eac51b06c21b0c320851b07a91b0e1b2834d0d851b5e41a811f10b91b0e175830b22d51a3e17582f1277a18f496646418d4a261a28dc51b12dd180635284f88a37118c49f436586c20bac17882ef08a2261c36b885d08de25bc256943911f6155431d898b07ea1a949fc92630f02164401c8364885b146c21645bd8efa1d6a1eac55513150d8649f83610d861a3c2de87130afa0afca1c88f5049219044b59285116216640e983d51aa61802320c57d05d60bb425684630e220cfc3ae876486c31c4c361893f0e4a16f415f834d05d60bb42be83610b221a44987864111f60a3c1248835061a075c16d873d0ebe0cfc22e8cfd12ed0d86361871305d61d043e0876306c11d0649f857d0d860e6c41a472585d60bc417682ef12de15f42568463067e1d6c3b1877d06ba0fd42c886310d210d86a4383608d1f0bac177868e8e27217408a85bc8def15f419f45bd8dae217437b888d086a0b442f3834d0b7a0f3c2f385e112be23540e685d121911bde37b898a8e2324ec1db82eb05de0d741af859900721b6445846f785d60bbc2ca84b3052a34b43f087670d860d72378c46301fa21f236bc11f10691b0e1db83a5126d1a3e14a84b30b2a4f5c696468983964b0a332c51b0f1210ba326c7e106cb1d9c1b245dd8bba223230ec6ab27e5180e26e84bf09f51776187885c8baf012400645bf92de0ff634182eb05e20bbc257863507f916f62de85bf12960ecc40645bf874e0e9441445bd928625641df88108b53088c83445a789b2257a0edc59503b5155617582f10c6a12bc96688c0890712bc241452b8c6a12bc1fa448385d60bc417786830c6a11d69d4848287ff18c404a43fb87f611d41ff451f8a3e017402c8b288a3f2ef402d8aee8a370bbc178872e8a2b169c098450d856a132ca3f450b960627dc08d8c18891b12f4351440ba9321a3a061c4dd0186043a1eac291297d0e3e15a9348871b10942108fca87170ac407f431d9f963f442108fce8013054497b4007800e0022187c00708150c06003830e8187001c06142e9800e0e3a170c00707190a36003838a8507001c1804275800e224a062c007018908b600382e8844f001c17041ab800e0a0a0cfc00704e90546003831c8267001c0cf4131800e0542006c007001904be9bd869e825b2cb455b81151899014e504899b022a26c2011c485021d00460798e7c801712a423284d107521dda003c50d0bae147c2d487250c96004400380530016138409281ab105a1a2412484a90baa426c15d8740802316a4008892e8017004427081310016008c0bd8227025e200c0e388bf05a2244c0df83b100221ac4392892b0a1a147c096864b0c9a476c1ea8607241d04be3a3883280a716a4008813300a624843a3882080a7001c2d48011045a014c2de822680a70f2c30e8053025e033c35d412f819a04ba116c5a9000e137425f85d70022403427d802302f6089c246826d2436036c09741338bae001c2d48133045a143428f87250c9612fc008848d04da03f490d828d21ea035c097c12f025a05b430a80d92019123626e810f01a6180a116c5a9000e137425f85150a1a04bc096847f0e26486c13686fe82670044286851f0e4a1ac432586d721e9001e2d480110a1a147c00381330bae1c94325822d0dee01942ee828d21ea44fc7ba82d900e6200a116c5a900221bdc2d481330a1a175c28f87250c96146c09685dd051a411c87a802302f60f540c1920f1dca17141bd942c826708b42d485bf025e04b40b680130c2a182400885150a3e04cc2eb852b0d6212fca18865d091a08f411c80cb0a151236286851f0c9600442ee866504da0ac4946855511161b0c246824511fd199625f80e9025e001c90d924101b20b4c37881bc8b7f16a4008850d0a3e175c12d86b10c9612fc2ee85bf27c5177625f850d08de406405184170832123c21c84f68b7f0ac413680110bae095412d824124c215562ee888b091a24bc08c8891105a167440a448d91b204643fd422d8b5200442eb86af0b521554096812f282e143428d85bd0bae16fc0088515044e1bdc875822d0e3a123419280d72652533c1ba90108c9b18dc46c45cf897e50c2008c0110b7a097400882a5293e04bc0968e0a8b53175c32685a904ba19342d48011025a199428a850d025e11fa2d4c5150a1a04bc09685a92896173c47f89210e2211fc097812d02da137449588450a1a147c3a489170c9218d43a888f92952518c10c4751801607dc1228091014e3e42388d44b12421c442e7474989ba334423786150ead1c46068861c8b5316a4a258871277624822eec5dd0e211d1e0e880228e8b12a49df93bc80a712fc003921b00a64042395c2d109ba035435d4725855a1c9238dc2490ba918861ec8469089514ae156852a898f131c35145898c3e162431045c1901e043a296c5170b8101de296818500ed1bc697d80648ddb12a431b87cd0f2d1a4615a94a487c711b406c83e30cb91a3e3f78e828b7b175c2de45b18d4a16c231fc0910e55162e00b8cb8881311a420444358b16)) (q (ReplayFast.packedGroup 6 0x223408d88348047008c4bb427389a209ca175d3f7038a1af2080c3af09c9008e42e83410722008c17694350202133c17582f1011e028c1cc894507ee1df43cf83f509c90bb61c88101099e008c17582ef077a129c931803907f90406011880d085e50d404780a3102e521c19f40238046169c24182ed0202133c1fd880d085e0bac17784e506ce1e7c1b087f287f7133c2d382eb05de049448783bd09ca0d9c3cf889906c31d8c158942906bd040617684830046169c11d8823128e08ec491836112c6131408083fb0b364a1445343fb85d60bbc3269480820308ec01c803f02020ac445342ed8906008c2d3823b05d60bbca6b803905da208c4a383fb09620d7a1fdc23b04160fec4b142ed8906535c10580230b4e1a0c1ff82ed101a098c217c3a310210bb62d3842f05da0fd61d8894285db0bb408d887885db4bf424282ed05de0fd416592310152015c3608942885f133ca6b803905d60bbc34743ff899e00e417582f105da0bbc40b8945077a0d7c3b0876f0f2210bc07280a907fd120e01185a705d60bbc04780a30142120c2aa852b007216fc26785dd128a1a3e1de83fc8c831d8c1bc45dd8b7e133c2d382eb05e20fdc3be879f0d1e13941de88e08b7f08ec4b18947067e12c61d3895689070284051823b0962028c0508483011e169c2df8817024a24622dfc4cf05d60bc41fb877d0f3e1a3c27283bd0ff914ae05080a3004615542958483928a120c47045558142028c2aa88168a570284051823b0a5612c625889628a57499c24280a3077a14ac08d826310f914ae165810f019a4102011c23b05d60bc4176882f12a225f41de84cf094e14ac04780a312d60fdc19f877b007200fc3b788b1085e0ac40548125023603fc4968023111114ae11d897d0b7e535c29545bf847625f425384cf077a0bac17882ed05de00e41af87610ede10bc0548125023624b41fa88888b4f08ec25484b3128d0e6611d839912c612b44a344b1890623b21fdc7650efe0fea23ac2e907e90e6625284a712890e461c883410732082c23a811b023a201223ac39904160d0441a8475024a21ca23ac0fd203209bc0248d8300190e661a084cf08ea12c41cc881726fa155624187fc873325bc1a084cf08ea12c425484cf09920bac17882ed05de4df4092848311b621b497e9267011e01241cc88e4896322244b5882f096214ae092892c8963129426482eb05e20bb417792fd24ce023c024895d07330fdc17483b10ef64bb49398057073111d61a08475023620ba23ac0e5099e4df408d881708ea1ff2085c2d1051a042a241c4af0d1d11d634182eb05e20bbc257863d08e90e4624194bb041650d40478341099e0bac178896f094a0fdc3be879f28060e4441a448384762604216c931024a20d21ffc3f510f90ff61fe84e480470b2c01143fd8f0a0d7a1c8c3c707622562184c2b509960e442278cd70612150434843f58596008c97e43d5a6c213921b0c23b0aaa248a1a0c98104770d044bb823b06c2120c2df82ef127e21742ee82a712be20d402d86e323fa241a19fc2eb05e20bbc2d3423b8d7616fc1fe852b09ae0f540568907058e02a419f84b101c60d8412991fd284e09bc4c5842d04750f5619f84b101c616fc17582f105da10bc1ea87890d061df44c583ff07e914ae22b833e87fb0cfc295887708ae0ff2295c33f08aa22341fec4830b7e0cfc17682ef19c2534c02b80a90d82257a1b0c48307fa16fc354833f068225dc49f898b10ba190422a93af06c214aa1fec5bf067e03c425f92fd011e1b0c35d85dd01ca135c1fe46c38b7e1aa44c544838b7e120c49f8641078a20d2241c93f073e13f422885bf067e1b0c27d84cd09ba257c44683ab074203944c389532976120c4c546c38976257c1d08952885b1a0c329842c86c348a43ad433f86c224c436b896f10ba0cfc23780e3127e0d044bb84fd0d5219044af898b08ba1a0c25b86c2867f24fc1a0897708de0cfc4c594270cc2241c4af86572522146219fc34112ee24fc22e846f073e038c34184b7067e223466886410d86257a19fc34112ee24fc22e82eb05e20bb417784d707aa10b43c880ad0eb2241c295833f04a61904338912c885b0bc4176842c8daf082c4b746bb868225da332c45d0e39169e256849586be12541fb452b85d60bb437b43fb85d60bc4295434188da0d021aec4bb079613da1a0c4db07f6169c25f84f90b7e16f44a9830f13161904259871d0b2a20d42be83b905d60bb4177835d0eca1d741a046418d56261a2dec4bd0d5213e21fdc3fb0b4f169c41a811310b9169e1b0893104d222321fdc4db097613dc1fd85a70b7a16fe1b089308b7b12ec27b84f9061e01a490f836105d621cc43186a9241a0a9c444837506f61bc42cb91628b4f136c25d84f909ee0d842d3893101ca03a400984bb09b61aa490692fd06da023c25083d90b7e262a1fdc3cb130d0d861b086d687ab0bc4176866486c30d844a983d5127e1aec389898b286a023c9be846305d623ec4af863b0c8216f41fd46bb92de0f5449f857d0bce0b549f8846f0d5e33443b986bb08ba1c421eac93f0e4a1c4c25f8361130e254c4b78835079611bc97d83d48e4b1c944c387410d4a262a3a0c73113151c961b089528e27118c2aa47119102046440d46c385e20bbc32084d50f221d62034c4bb00d213da35dc2eb05da) (q (ReplayFast.packedGroup 6 0x1c5c4de84d3243e5274526849313e91d6605d809901bd1c5e38b8755812e1d46a0d8747808e003238bc11b0896487c042871707ea2c8c105811b166a046c5a0811b15e6046c0628b2c8e2f046c0428b430236487c0428b2308960214378c20b02362c0459a84610b662cb2370c4d10746500a2d9c4d107461d12225c0850716112c2a3c11d1379112e1c58a1488370e8c505438b810a046c0928b14818b0ef426885530ed6500a042c4df010a0b44918810f00c20312172c47b0499021613480848573078c12186e083f3011c01b8489071507369bf844a810b065413c82770c0a0cfc06384df039a049427081f904b6021435885470d69021612d80850b8e04946308c5317d618dc23080dd23ed07e601384e10572151c35881f885731ad404281f98b8e2fac60e8c5103f1073630284e1067e487ca4d8195057209e413b80c709be28bc51f81cd05ca096c4fa85470c761ac42e38a230616106a0e6c9e1140a285435a8a4b039a1bc412d89f5010a0ff452642e5804e151c35885c705ca280c4fb89e30c6e092489f4547a43e0ac407585b30996498c34887a90336011c2a3834b2771021607584cb24c64fe466980850b724ee2378c2e5004f0ac401342e585ca171c96e90f5227e0b6412289e485cb03ac265926327f2334c04282e527711b0e32086428d1f4dfc9a1460584d21814326c12502422a72302c2690a5b2854241c12313490efe1ff80c30d52328c32681f581860efc9c04087810e07d434885090a590efe1ff80c30d520efc2418a4087030e0492b81f48907120c6514475850606ea1dfc3ff01860aa450c80c307fe132c16592fd24ce032c6f942e385c6033497640c3818611d452040c39482030c1df450d8d4a1c5a061c3ff24c6030c266943481870ffc36180c3286a10d61c780cb2561030e52080c3077f1bc462c40c387fe1b0c9e082b31482487c93181390186011c347801f0bc20efc878943509ba03ac25e86850d2e1ea404c834b256e12849f883e4877f19849e08cd321da43bc1df84f30cd643521dfd0c9077e3292067c0cf256104e61688434826f334c34886050a19000e09b813900051c9601f8599032118a62e893268b4f18a404583e48aa7134402e84c58ba2154a1ffcca70b4e29041ff84c50e4a1c4c52085a7098a1d065c481d519491c963a08b888d7b0b34a0444c5898a0a9450c83ff0b4e131452086bd0e271aac9c046bd979a073c65244c598b2290437884c507fe290400384758e2631621ffcca31482169c35e847507fe1b5c25843ff87fe2e1c0e38bc887ff0ffc0908a6b038e29da1ffc2a7248e046c1ff4475994611d4326c4b1148111d66518a4108ea120e08d8b3888eb290435e921f0906082c23a864d19151af63928a4118b21af408c8b368e4b29043928747024a047c5604747952a048462a47258b4e2904392874183a23162392c4c517120a36168817305621704085828d05d2387c91845c1816e02642e044c58b4e29042628c588d1f1a3c5d381d717951a3e0e581cf18ad169e1558ca68aab14248154503897613ac30042ab85561a3c2d342ab8aaa0aac39283990a051c962d38a410e8232945c48c710f3215f42cb83c517dd1a3e3928a408a070aac2aa86ab0b4e03c452082cb27f63344a1080550a061a3c2e38ee4877f0efc640474190561552392c1131671169e56185550dae0aac2aa872515860aac2aa820b2872171ca1c820b0d1e290403585a71eea1aac2f0801f1ed91c961878ac28aab3164155855507f61c4c52043fb89ba0b441fd92308aab290462c811f18b20aac2aa8ac28e3711bc3ab455594821554389c11916711556a1c855509ba4eec3888713095e3252389c68f0baa0ff41238bd88e2303f480c86f784da35c21afc2fb06bd1bc608f8ac28dc70f3c30142ab994629040908ac30d860b5415586d7854e2862361cca30d7b31640928a408d77042c247809925711a3e603863d19290aae62c82ab194510be99587a6855729040908ac31482046c347842f055613242eed26925fa133604c85d6885f290408d868f04160b2c35d926926fa35c4266842f0bb91aee5208b8919021f145e6468f9672082c520847519160ec4326c4d10bbb301ca498745192911d6a0d80a103db011c23a4003800607b22dfc4c924d24bf4024809905d2042a2d3c5a715d6017459245038a0600fc01e8a6a8a072dfc01d8aa885572bac58d87c515b1098605080de82571a1c9524007897e001a011c0230255097e011850283db008c3ca40038046000a0dfc05d0ba216541df81cf123a17f4130825f2469052616880eb0b6a0aac0b9814903da1f3c1418a55037d169e02c805b177111ce2e8805d08e5155615e8bcc8a570a3495f44c583962f32258c1211585120e1d883bd18f5113e2e390d6885f0ec4645442d89a2322a1ffcad9038e2baa1fec6370e350fee08780b70519030e90482cf018600ac09343f78c7a12bc49e43f589961c521ccc4bb0796242a1a0d4350132498c085804905d1063e01c818e84770aa4945402380460d040908834804708ec011898087232a5c006437f884a453a177cc230df1008e011885c85db0bbc54f82ed089d0d8629c85370d210cfe07e826d0329008e011833f041610b219fc46112dd0bc6015800c85df4a9c404869085db0dfc348402384762604011842d04d2) (ReplayFast.packedGroup 6 0x82c1b3811b13c10d9e4d48ae515d20ef4230826315d614042258367159d22f613b9222917713846e048b9916a0a5445c811d02462944659937d15d22b943708ae691732b8c08d89d4916b0a5445a8bd4916f22dc08b811b132522de5288121135122d65798117038229f2457c2510182196c11e85730899229e3da89d4852b0a544538b971dee2eb2314c1c90c5122b6288936e914f22b445389f4819b0b2c36880cd1be522b645788a7115922c62829286915f21d4457403d807a00ec5ab48af914e0a545f548ad82422a1a455c0cb26124bb23b4cc3302d91c363b4870c914f0a5477b88a69153195c50248a7942a048477b88a68ed31e0c3b4922509c9229e54e81c1055a4df407e8a1518c2311462983bd0f8a098c5b8808507fd228e03a93051eed22862e88c4c88cb13441d48464913f091c449489d88b6118455c489b8746139244ccc930ba232b244bc17525450a5614a8895824a2782449c6570ad50a5614a8483824a27d214ac125052a0704241467f87622ada148c29114e10abe15786451e0e1e6a14ac1250ede19fc9be8bb1090a2d5414a8a4c912307144e5429593a6281414a8a2e8edf0494241467f8142506c6898047090a0ba4033810c886318dc33f87c90f961dbc9148430840b0b149ec418183c60a5c39c81810e320812393c51d0e4e51aa447c46b0e9d00460088f7c83031a0c39b87390e5a48a40c0488d81724ffa046c26f0119222e6c6913e8f170f5c3c58efe911352ec62e458d8d4e4eb20eec58d03b9221e23583d90f31156e137855a83df07bc04e93e091070a74a0f488183925052362cddd17a10a6631f86c505310e1e1c38347868e003243fc2b5099650040a541099dfe49ac084487d8e321ce417548798b56193a14cc29927a921de9c293df0c7d1b7e36f81088e0f12b43834873849232c204dc09b001908be235822e8ebf0f5c3af4871857a0ff2437c65721dd1c3e3be863e86bf12b41a283a106bd13661d284d90e1d21b625c841690d709c40bb8cca8b73089c3c342b3856616e429c86a290cf136c93d46ed8cae1bb2179c3af05e5218e1d88c7890bf17e44df485d849e3802350cadd0d422b5a42dc17710892166148828f16bd215e13f8271042d215638b84e490a7195c583442d899e10b2428c599109f0f448e9484d89a23132425c4e1286d212656e859b167d211ea598a12908b0b349724843931e01044d348418d42272a41ed4750f3d1c3e0e4816f058a0d142e8870e8e6b129c3c187352819119623284e49073166456448378b3632b241ac11b134920ce0b793928f0b0ef43c24831949a4fdc4e945b3807e293a0d4c5b303523c640d38f08905316542cc8ade9047150c4d2804113a520860e381cf17211fce27086d08b67432483b81a51ea1106e2d9841a8fd31fc4410472583aa1c92004c0092609005e00b93968bf3208c41445518bf21fca1e0c3c10aa1098612c8260804f096c013458b857e1fa2155c68b055514c6298858a8c5f092431742678522099a417c2bd057e2bca38bc717293914062688ae685d70a442804295848e0a5417546e1918249bc370482d972216545c9482990522eac0ea8b469053073c0e38b6e904f52aca568bac8837106c5044349869252c2412cbad16e21f14622482383ae27740e88b4e850b4bd4142482193c226f402f8a38903b1594223481b99b6478a40cc7d7199e066a40bc3610b092056260830708292016402844c9023160c098480f8ce219dc8ec480d8c762cca405c48526a9201e2849258900b0f7c32f42f982860be463548038ade10720ccc3df03312006944937f0479066632c81988fff076420b47fd8956129455f47fb889a0f7c929461f80b2187a3f8c7fb00b21fc23fdcb2d00ba2bca3d4c7a921ad1fde2828fb08feb4c0c3f991c50be247323f9c5ed0bee471a30fc05b177d179693b93010899162630f85890bc91fc602d8bc083f305d40fc47ef8b0651b23f6cc17182a0bec60947b58fda1ed458547ed80b6017457147eb806612823f4c2bb160d1f7e2b2844c8fbb075c0e58bd28fab28e41d48a228f9b072c57947bd895212ac54d47b580b22e8a3d6c63718051ea67c283f321491e6605f84df04064cba1e0c3b107820f1c63447958cda47723c8c0ed23a11d6e3ad804b00190eee1dd83af074628aa1ddca35077628923c2ca37074628b23c0c2b124350d2e019834a8ef7050c910477998a22fa431a8be48eef289c1d18a308ec31d8467e40b5890e02d23b2ca15149a230451f4761a7ce35e23adc75b00191d7e31a83f88ebb0f0c1d88c6c8eb7092c951471787860ec41de8c62870312941c046f18952129c64345b387620ef46204381894e31fa042c085022e112c1c089a4810b02144de844b82420e04042838b823629821c0c44b09c216cc1c593cf07021ab2350c4610e2d0e2e1c5875d071602144de438b8562112c50c838a870321fca0c82c902e603a4a1a92630d4202641c045b38de21d6c1fa8a4d08961d6ca0c82b10de203f451f921f145e27d423085b314711d6e378875b0ebb047450a475b810a26f4378c0850896046c1c5941907ea2d0c08d921f0de22c8a3aac0bb00191c5e1dd84a70c6a165496087df0fc21f8c3bf87670f06139423e847b06c6502c682444b8eaa112c249d43501321d1c931444b8896082c38b8a3f010a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ec26484a5018a07d4216949307ae16fc14a82b9058a1aec97e808f049a324c39483b107a90b1652686f914290ae606285bf052a1294a1a808f05720d043cf84e5058a0ec464894bb18990d063be87288573129450a94bb0e52292c3be82c506f103fe11d84c9094a0d040ca859f018e09b414a921b01fe023c01c858d024a2934502863d0571163609289d313c206c4502434185aa08ec25281f5085a524c1a082950b1a023ca1a867f057a0494526949707f916362c682bd11291636062885905aa1294092949704921ca439f82da868308eca4981f506821634241863f024a1bb450246f9a5fa023c12645bf8b7e0d0450a8beb0d77318445b8c4c8cff27845e088b717a918fe0928a4c89070314241458d96aa02f435d4243a6c21ca20d8c16f038a0a3c121887d05d61be439c86310e0206c434844598c761c3a1d7c2a923f90e8e5f58269180d0c6e12a944085e719fc4d2423b90aa0bcca4a831b02420ebc29682691482133c1eb8459052a024412683a3047628b43c2858c87470484296826914820a5431f84cf0b1a0e8c14c89fc8c7f0a644fd445986360484296826914820f5c1d780c513ea0244126863f08b10c6e18d852d04d22b0a18dc7bd05e6525406284cf08a614b4558831b0476216a18dc453099e031442d829500aa107c330845306ce208c18d86a71dcd1ef62cf889d085a031442d863f8f7a14b2302cc5304d232522c6c4530b190d9e32b8a8a85e71ff41b3812302420bcc1d78a0d04d2116c52043af8242114c3028a4085e70d9c0908a3f05e60d9c09080c5075e14b41348a4107ae27d4048824d14990ebea5d852c85e70d9c0908a3f06ce0ebc296812104d2290409084cf05e50ebe1b3852d075e04841348a41099e13943cf877d0f7a18fc14a4367957e14b4134889d116a0d9a45bc3b10e8922d613494bb07fe133c062885b934a2a1c566867f0e890d9e2968269158614b41b382cb09c2094c36843678a5a09a442d83671599216e29687bd052a0c6e26789a511a60c6c1e3863b048a195c9f647bd85522862387c24528d51bb612286ec8b1b1394387879e8513114c14442af88a61d1214cc1e3048a0a62062c0c50956128c0fb8bb1297a046c157829514c10abe06284a31762129c2558ab10b1a5064157469384b24bba157c0c509462ec4a5e812509c20aba2c6c0c509462ec43fe42af855e1ef2062c58d03ee031414a8193a6fa506c5d8848505a24c1491840c5818a064c326cb15024a26f22c6c0c50a5b193429642f39472274c52582f31499031615181f704b216340624367916e0c6c34583ff0d261f8c3c1836708a6215651f8121157d0d9e26788d4818b22d49be8cb306ce1a2c0c981f710b6031420f84cf165e2b84467885490b71a2c270885a916b064c34a458da5de0a5222cc12114990d9e77b819306ce16345a14367832607dca0c80c508b222d41b38b4288b3116438e436786ce064c12c8b35117a331a1b3cc3b03262d040fb941906ce07241f380c50326107c33084e1160e195c23890d8916b07dc45a9419052923561d784e4916f29c409089d2916b064c570470da4da3bfa0c9c8b50e1a064c6598103116e04746308b71188a30e41398c4c918b046c50a48b5918a064e38688b503ee138442d836726fa096415181170236064c517485b84b2216c173470d8382231427082590b1a235446c81f728320d9c2c681c10e19236608b81c114e1235e08d89d291ab331c13b86d084c311c413048cd855a096c466800126bd234e50281211515233e3cf922916864fdc59148cd855a2a5c3a5800c905b20b45c048cb8c6a2a4a2d9c5b328f62b5242dd2eb0d61026e04d874b81de216a351d41b26fa529c06440178a621d2c00b469f8d3e184c35148bfa51e49ea45dd207234e10ac7f848b99fc610ac8c248419bb221042f685f123bd21068f485f723c120168b4842b1fa91cd640284488d4305dc95143af858a0c6e525812115950b161e383af147103e61128c34818b03e406282c50b1a0ffa162c0c501f20a5445d8b39022e070456140c581f2112c14a8735018a0c6c1518259022e046c04286a103270b14072883513a60284a0d816f0072064a350c11b022e07044d2431b852a1634042844b168626f43e28ae0818b031408d8117054626940e0820b283600e4525811b022e269404286a106362102350c08513a2136451b40c58d2a506c01c820b0382021415180c50d420c6c3e289b8818b2cfc4dd8b33018a2caa0c9ca4d10621a0c14f859b03251cd639a811b117228ba386c117058a134c5658abf156e118402f8629075e174438648b9a6fa22d608d8847822e269239ac29516464df434a46e1965a17445a04695937a10be0908a60863705bc0e4842f0d25064e3ec87e10e5a1c140f08d75032503e6061831b023a0c6c07c8cb3119503e618d88bf022e046c54e86951412021415680a101f2070401c89c5141a211c2cd84610fc6106c39a46958382284a18dc8b5117e112c14a831b196622e218dc1250246233c46693eb0d2a1b8418d46959362021415680a101f200e49e189b50d2a269a370ca5b0dc22962467cb43119b070445c48cb822e2a72462c117023a2a72461c05f00b228da45fc295116d22e60918a60916f4df49fe48b5852a2c52280c3c1219d112e5cb8367852a22d445c88b726fa) (ReplayFast.packedGroup 6 0x2c02076c11b18be2c540059285051a13440428c53189a2eb462281f508a603b43b5855287830f0452689a5142a14ae1fa800a878314ac52689a5142a0f04a1a808f083e082c0e09493147e090c4fa452b89622902280c1d703a6274a272c0e9014209449af80011089134e425800a8747077c1d142af899e0aba252c9bb094a2bc223ec61f08f9134690f800a8983095444687468963021400542f785ee0ffa255c05f00b22672253c4a905ed129602e8059165512569fd800a890709540ab8cc5047218cc06092e289030d9c561447d9186277a23dcf531dea10ac79f44659ea63d2c2108f3e88c30f1c1de8b1e88bf066c0ce854b02ea0dd4028445b8eaa5094006444b84de52d2217c657183904ee341863d0275102e17d871c87f32eb41608c1c8787091c5ee42f7899e0bda139c27300190ed62608386876312bc3af4137826e1dda076c4a701d90d1e14783468753028446642e5851e21ca170c44b17290b160258896825f1a1c09740b794fa174455b400b816e045c00542c3881602ba005c2e1016e002c1058834816f0b8400580b704161a52080d2550295002e00588d702010a7e1da871c82030b14005c1010236002c05b8b348203002c51f40c581ca27841618a04801702dc38e800b02360314080800b07860b841fc80b7053e18ec172808f25fa535c2648039075211f45a192ff16450ea622f84a509ca1d143cf83b116410b9622f82e516850a7e2528aff053e4ec43f1878308ca2be2172c2e50e89090e25284cf04850406005811b05c251f41fc800b05c202dc252845f168204043d087c307860a9c5a081d50afa28642ff835f8dc22bca005ca2308c202dc062835f001610bc269845b075228e222dc745149910be25289f325ba52dc3f1878308ca27aa1afc3f9286a023c931803906be28bca1a80990bae498a005c9ab1376002c4d943f987f202dc08d842e87f302dc42389bc87ab0f5499881891cd10f5681b8d4b21a50eee87e912907e63e3a161c2c3106504060808b2c87630bec81843818a7e192a1bcc63b048a1c9a1b1c05b18950d7e25383b505f6117c1af879f09ca11f423d849486bf1d8c3be848085df0bbc1a3c2bb29710cfe2cb8c8685e709b431c42e185c2231405b864c85c302dc08e864c83df47148aa835b1d7902e605c81ee84e703bc13942c5816e2b82080c4d1020103b6268889a8113029c076808884e713041a384a0816f09cc05b82e1058a082c17942c584e6030c16280b685e709a425842e1816e09cc5208269058b0cfc296427385e602dc13993f1018a1bc41628b5f05c20d7a162c273016e4fc417982c5041604946228c61062f34cc62642c585e609cc05b901900724fc44e98a2f106229343f0859b0ece0b12179c0b704e6082c9f8808d052a0bcc3ae8125099e0c5c63042f3899e293451c8a2309520ea417b42e193a60ef45c0427384e60b8438b427384e60bcc25581210a5a0b2c26780c513ea0bdc4eb8a4c85e714b41658273018a275c179435f899e0bdc5c942e184e614b4a5d82e1018a0484179c4cf150e2b3425482e985e60bda170d4bd04e6031429694bb099e27d452687d505ed09ce13982e105d202dc105836306be049462f4363824a2dc21afc3c7016e082c27093f10d66170c428812518890ba61708273016e4fc4143820b09c21acc2e183bb109d0b86170812104e61e8c2678a7115962adc558845b094e208c2cc86c285c309cca5e87a3099e28bc51c8a4b13a60ae41a2859908b619041b142b9904628ba139c0b709c209cc9f8820b011a1ab442f83d30a0109ce29682cb04ba1fca11dcfc32186108c85941b19fd24704211918e8217042c04e80de81ff446c0c29090819b18ec8ec40b781fe02dc06681b1147e327c5c28c7f0f8a2f1a0d8c23b01fe02dc066838f286a023ca27878d03ea28fc267926300720a541c08c7f178e30bca4981b1077a078c1608657048a139497686c70f3906c65c28bc7185e06c462940cd84e6033405b829501fe327c5c28c89178e12a40e384d107620bdc4388604819b09cc07f823b016e498ca1a84e1024a314ca5d80cc84e703fc51f4137877a218a05bc0ff047602340628087147e327c5c28c891a6631fa043c08d05a203ac342943509960b8415a8099199605dc1458f7b026e021a046c08d016e14ac174408d85a2042c08780990b82123c04640ff847603fc15c827304d21e342cf8c45142a2dc45d6838f0f8a3182139c2b901fe08ec0fa84cf08a609cc14a837906bd0e8e2678c87186e0ef422c87d128050d7e252871709ca1d143cf8a4d1726321c6498763007e0d7c63b4379847603fc15c81f5286a023c139829508a60d0626784a50e2e090e12184e4858b28e43218a2e84e70f5c22984cf094a031438b84e50f3e1df416282730e8a1b5c6304273818a2d7c5ff8bf904e63042162c2d101d61a14a1a84cb24c60b8415a808f0132332c1fc81770c620a2c66986910a66021a15cc0ff04760b140fa878d0b3e031c1c78295024a0b5415c8a4c858b0b5407f84a50476133c22984830e2e13943cf9229058a04943b242c588a61294267871709ca1e7c3be9435011e1ca215cc9e1292e523450240ff894a08ec06284c901fe0ae420f8269032a031c1d18c39109a28545b88c4d04da307431d82970762486c0f1824509ca023c41e42b981fe)) (q (ReplayFast.packedGroup 6 0x4b0c23b873724e62c5c593805d05ad000e0768119001602140768d610276039414d868313b6207c31b82491466017c9429019139a00e40b781c505d60ff43df87370e7211dc2c986dd24661cb438087190052081499381e703ca063405585d3000504ee08c800b03ee1a2c2e38d8d13b628ec1248379140201ac5198255285d03b609d818f0cce03b209dcb15031e03b4042868b03ee04ec50a81bf00d61ed441281d988de12fc05183cb06ba123c40a865103b20a7c325842f0a223d4c7af83250e3a0cc47a3429fa03202e42eb41bf827628544138bad010a285434581f70ef2171c02c93e482774a146298085031e12bc1eb84bf0562486c047921f09ae0394622845702760d14626418f823a002c10581f7031e02120d7c00b00b601645dd418f8d16107c6c685c703be198409290f304c601cc03c8f73260e3b8a092c00b26ad03b604280ed024a063c571820b272a0934574418f824a03b40c78085272a023c1058155178d063e09280ed010a2eac34581af10be2d1c2cb83030fb21f8439087c30a3a2e6412a818f174a11bc9948ba1073e36c20c7c3030fc21c142cb86370d1607dc1f381550b8e023c84d901103fa063a0d7d285053e2e92092c0ed024a06bc9ca808f041602140aa8b34835f04940d780ed010a2c440df8ad308e62c2a0dfc4bf05624a1490d824d161904960d780ed024a082c04282af010a06fc9ca808f241a00e41058155170a05bc31b928085cb05bc62441bf841606fc157cc9d049a4e520dfd21f272a023c0aa820b037e31fa092c1af00b203b404282af10be0492157d28518a60a7e25f82b1243609360478154835f27840768085035e4e54047820b02aa28fa0d7c0ed010a0a6c50881af141a4a1480c885f138a00e40b78709060506be2578a11097e1e5c0aa87e1011e1c14808921b00720ac442f89c502de1e9a076c00b010a1a2c05980ec82ab0f5c22b824c81db002c50789b7041628ec1bc81df140102160aa80ed035e021214bc00b17a105564f080ed810a03b40aa81191685055652680ed852e055404282430d4a4f049f89263286a4fe401c808f0b2203b408c8b23165a2b8459a8345074e1c1ca2140ed945e274c51f9443095a03b214bc08504c60a56005828982322cf2131c00b148d05560aa8b4304c604640424263949a0556042815513c206be08c8af282ab02140d79435011e4fc44de81cb057a0a3c59a8b4105ca18ec39b873d05de48cc93987c302aa2cb20d7c11902e3292c9f88a3f04920b9431d84570e761afc340857d1445055626a85d100ba0ecc31484c50bfa06bc2ff8171073a15e429285a1004a51940aa411b80b6046a121c6a50e6104de86c80db2139021604284c90bba04da0f6cc9114720f14636413798c2002c04282b518ba482490f80490a1a28544138b15175a0164092cc5f00d617844508f1c824730c4090c0590211046e1eb83a7095a168c2058ce4822f002c64740858016021426a806b02360a9c1058121022e32ac5a18c87193e1fa435580e5068a12b41eb8cff23fa1cbc36f8c36822f082c03584d516862f546438cad193e1fa42f080e51132045a090d47d00d60484354943501ae0b9a090c00b0bc20f446548a47261a2f4208dcc6100d6498c9f880390236047435293f90b22285458a8c53188a1fa41eb84ad074e33fc2d1411d8016317208dc06b09aa2c545d68c53188a317c3f485e101ca228408bc3d7095a0d142628cf70f2502160428117189a324c153841f24c61a9c1c794a723fa03243f48b2d185a02b477d4117822e0fd46494117989603c600593c118b902160428c4d01e2082c64440f19926082c0fb9435011e177c0058a471952320c5e88b8f095a0a5c0b7872501db1c0c3bf8728810b02149428c88810b31340ef8b2d06f230b2005c00b0ede03b2005c08501da0494005811d051a26f2042c11701e20a540768125001602145208123134a4a1490f8a3f0e2e0aba08bc0f1052a03b4092800b010a29040918a4d134a50d4942921f011e286c1a08a3e81e303b4092854681db03b4078800b1056048408b89bc81e303b4078852c81db03b41d1811b026e5064345800b010a0ffc26784a905d22a1a09bc3a3001603b408d813705960a94345808507fe0a540f6928b05be19841b384a709c601fc06e90d883db046c4d241378716269208dc3a301da1a2c005808507fe4a1490f811b04860a540f6808f051204dc254868b0016021417b41bf837e32220f6c1ed29ad046e005921f01da0a7c08d8263077a2c8a131c11b0016487c591811b00164a141318b34853f002c90f8a2f053e002c90f8a2f00164a1451f80ed04c7002c345808504c60ffa1d1c0ed153a002c1d1828d142a046c58a43a38016487c942868b010a0ffc50a811b162a314c6228295077a0aba1a8c3510d19090e146800a81db0f0408d80ed048614b45668a610d4e1252121c11b048631845a1800b09a2082c1468269193e0a541d181f4848714aca1a808f00164a140e084d1010a314c61c8beb0836090c0fa40ed8782046c27080ed18c22b346568b4309a60f1c268820b04d22f542f086f1190e327c1e88c93085a07d444c855307ae37ec1a28df70f2503b61e0811b01da14b4530882b001503b607684b103e903b626883c101da50d4047800b04160704415841f2926046c59a84610486) (ReplayFast.packedGroup 6 0x170c54b85d720210486158921b011e055462940a3859a4eec25f93f1014611bc07e90190d5e09c427c848f082a19442a2864b24ae4cb206dc0db00524eec0908b430256498a090c1210005036e0b880db0232292a06dc171049200a40c6901124c61abc2e38c9f0c76115c8fb80db227d06360b8818f02e2070c15f8249051e18ec22b850105b61cec35f93cb0d02194c2bb818d0d5e171c12a88128387000c0148121883e048436c418f823228fa0b8c17118c2498c0c6c0290257000c54b85d70006055ca1a82b5059a12fc20f80e91a8a21ac0e1812b25b2032c18d417182a200a2090c2cd28c21b9426040f1859a055c12a823701a644a2014c1e700061b5c01440ed801632aa022c00b167900a6005811d0052000c07680f127a2048404680451a9e06340b881d1031e18dc0c0c29b05b606042ea418f80160464582418d8016000c0468a01136e195c26b80ad143e11742184121805218dc01480f104c61a2c20f81210d62198409292190b8e406445183cd23b9060623c8180824303c4014868b083e1ac4330812524324a142e340f1805218dc00180ed01e20114046811d00521a2c131817103a204820b8c00b02322b6a078c00b04c6047401480f102120924641813783a2166c01f826727ed0486166815704aa1ac487a86330906189c2c1864a8213002c5c740f180060b3407680e9056205cc095946102ae09543f7828281db047401480030c6e03b4005868b0d6e06b4521808d136e0afc17a921f139903b6005868b0d6e06b45218a290b2a28cc1e883a5262d021e0ab93828053002c0018205051a021c6554003800600a4a1c8b97005250e400180ed13ea082c187943903be2c04601812117b903b60149439000603b49dd8137021205c405180f082e3300c44f8bdc826f0424001802901da05c40e594391822107c01493bb00061984a1c943527e2300c5ee84570cae091c09b4171a87227d2084c02900060422076c029000603b40848029000650e4091c11916010426a1c8bea81db00a4a1c800313e9033657d845711824b2c1d8408580162cec06681708053002c001802905c2276c0e0941b176232cc5e78485178602145768b55173a227c9258ba8810b002c0e08bcf19662f0c31a84570d062ec4251937d176e506c01c80e509ae04645d481df173a04243c58eff00ea1e24818922906a100a60018029010a0b2c91181e6810b107c0018029010a198409281230d161ac40f38cb301da04740e590f681db002c50780ed1475048e005800303ce0704655408580162d542428bb1181500a6001824d0052082c042841f02461a8c1304123a44609dc01340858016063460040298052063c09d80848053002c014818d03822cec0918a44849b077c102c00b023a0a2413141e78016302a0c7c00b031d00a60058029041630040e08c968053002c0b8802903ce002c08c81c11675079e0e08a44831f063c15681bf03ca046407e8b3083cb002c6598a3a837f002c627418f801600a45f3418d801627bc5ed812115f905c60058c5b03822f9a09dc00b01da04645828d5d112503b6005889f1401033608c8a44810b002c5878a0f02423062014c00b1f9a27ba001c13b0052021400180f101462f1a014c13b02e203b40018029010a4eec078808f014603340e5889082e3000c042830f027603c40518c528277000c0428029049a03c625f84dd20221bdc90d40ed82a20212066c29b0c6e0bbc6174085801602145e840c58016309c3e28b64810b00a43458003083e021416a86b104c6072c0628661024a43da062d44f018a4c2480c40c58016072c16a868b0d6207dc7024085800621d408e4029810a2f5400180c5061e4eec042802903ee50d49f880f1011e2eb41478bc717a62e7c31d81d705dd03160058bd1010b000c04293bb09ba00a4062813b01da0f2c1ae846f03ee171c20f8661186e324c63b8c9f0cae0eb406640ed8006021407680c502e20af414793bb083e198426e8b93186e321c32b816f03c6324c26a83450e2207dc2e38c9f07ae18ec2568e391c761cca0b8c4bf27760ac4942921b03ee171c20f8661186e327c124865708ae18ec8fa80db227904ee014808501da03140e580032776178420f8661186e226443740ed810a000c18781f701da3184078c4bf09ba03a49f892630d4a4f043018cd327ea4fe2076c003010a4eec187842f083e19840fb80cf018b50d493184cd0189033e3578cd10b8e1de490c40c5800650d40a884348167073c62f4085801600a40428cab0016000c9f882d5051e07dc20f80b3024a4f44344873b0d7e002c9e58c988167498c16780bd1be502ae00586ca810b000c042800b1956002c0558889286a0ad42658d45023a0b2c35382e28157132c38a80f0810b00a4001800b035a02cc931943511561ad2014c9e10006098c26e84bf0052293415a943504864f0428d8d45019d00a60148171149900a60018263061e2852001c029000603b4417808505360924055928526960ff416d84770e6e49cc3f48b2d05ae2c62055c82f0f9a09242ce8b34805326f4001c0ed0232000c04280ed105e12fc014928505aa525c00184bf010a03b44178029250a092414d868307fa0b6c4e984b30e6e28bc14f80c48053092416a8a3f02aa16740478781292d000e00580ed010a0a6c6b0800315da26dc0e5824907fa))) (q (q (ReplayFast.packedGroup 6 0x12fc1e79430800f00a400181f5000e03ec07e80cd1af20dc494b8135007d03360b5800b0b8e363409793d1019a43d406080e500f20e449bc802b1dc903f600386b101f7000c0fa943524c64fc406c80cb02660d8407d860f02561a4207dc3610271001e00181f5000e034406b80fb1af203f480c8cfd04de1514186924d0bad03ee005800701ae03740a885c71b1a05c490291f718e60cf419d80fa82fb002c5b687d318b5001e00181f5000e00fe80c846b0ec21d642eb4007801605c40a88029000607d42e38d8d025e48149e8803f0182001c0be867b23ed05f606c8437236a0ccc19780fba3b6460409d80fa800f002c09793d106360394003417182a21ac20aad103067644a20a8d43501ae4fc4a1a800303ea054466993f90a7e0364065812a82a350d404c802924c6000c0fa81510f1a175c1c74151801650d406580d9013200a443f9263056a1a1400181f501d20034016815127a220040aa4151a4c650d404c800d005a00bc01485d7071e1ad406580d927e20bb443f82b509961a1400181f502a205c4944816c82e3002c17682b5099611349cd869f0e3a1db44349375136d054600181f501d20554221831b01ca05420aac44d046205b20a8d095211a0f248494133a7f2334c15a84cb000607d44cc8cfd28a2141c099857e82770dd41854139902e49743ef412f8016171c445412ba8a2193c311857e8247217c95440e581ca002c6a4411b801631ca072c00b141e27340e289da819b002c4f78249141d00fe0058c3d04922fb2014c0290562286401f40a3a34645bc19691e2808f01fc96a403f8052000c0fa826900d607e422d82770ff100a60a88029023a098c14682948053002c15880fd0926171c6c6800303ea098c08e86b1023201143c6946921ea01e43a38ee4800f002c7024003800e0ab40018693000e000c02381930016011c0148007287207dc0018085007e4df465983a9014604640df8c4316da142c31a870d19c5028e0058b0f02762cc201fc00703ee50e4014808500060ea401f40478052001ca1c82ad03ee000c20f8173051a1394042803f2836011c09286610d6243dc03980651eed00fe0058a0f02760792014c1c1000f000c36b8007000602340518b0102e2046405189f4800f028c0148007007e04ac09789f518222fe45808b5f026e4eec1e1403f800e028c07280a313ca001c5a98be1007e000c014812302724fc43528309071e2bd45f293f917c6164408d4007800600a409180a3097e001c15892852782486c0478beb019a04be08c89f48247028c0148003025e05c409586af02aa0934091412b814600a40018139025505c60518bea82ab06844f989e913e227044f387b703a648ac93a412f814600a4001800717d604ae09189f481e32bfc5688af91a662bda072c9e517d22f845f18d3316a503360668afe81b7171c3bc8f45217a463403c83cb00123ad2067c4eb0941028e05186d70005028e05180cf083e000c014866101e2039406d8637049204ac09792852032055404693050a2505562c58b0715c207440c0412f8c6e1a2c124841f0cc2171c097828d011a05540f186570576227c71c8b850c5e31fa0aacb67026e30a2097cb07113e2cd2095c41f0cc222a42b58a3f147211bc94885191445036e0148003083e04ac06d93f108de03f461b826d04e2195c64988bf0a3231da06dc12f186e2d0c64f828d01b607445c9412f82724f045708b0703a205c2095ca4d027226f2072c0f1019e04ac0c781190c6e1a0c15f80e504920a3c502812f03c61474942872313a61c6435c817d030104ae07880cf025504be5028379147d03c600180cf01e204bc50a8b15051a02345b88317188904be60e8a1503c60914115805b189903c601480a3019e10bc20f866101e23184001802902722c52078ca15083e318408184bf056a4f04a1a82430d4a351404c8f77019204140398fc8819f04bc001802901464eec06780fd031a4062067c1c3000600a416680cf0b8e076431b8249277612fc59a815508ae023c90d826f01e1076601481c30232092400182cd097e28fc0aa856b011e194c90d826f02ae095411c41c3800600a416680cf27762d0c0018029059a033c0c7412f80524eec58a80a3000600a416680cf025e28549dd81c301724a1480c8b71189a34cc02d8c4505e207620e1c003277612fc6298155011e404490d818d84e24b24464412f800600a405182cd019e3182090c62b0bb21972067c4bf01d20ad49f893c104861a94435812f19a621e49fc40a3800600a4067868b0d5e09340e180a3031a195c0908b06849b02343714121986a12fc15f812105ea30bc9428b668387028c217818d8052107c0518661019e1a2c35786372432171c2378cd10cca47e2067c0cf083e028c3308029000609240c686af031e30dc32b91410e562d0a0c7c11914990636001813927e204ac58389bd02e2075c5a0417181b62cd2095d3f102560de40c7412b82322812067c0a3085e107c3308029000628540b880cf183604ac589417182722c549f88c1d06f2314a095c24503c60d8c1154121857e092444f81550b3a30d4047811903a6486c15889c281b711649ed83468147048400180290146036c34585c70d5e092431b8255227d048600180290146036c34585c70d5e1de40018c5f097e04843458b7118a6165c0aa920f011e) (ReplayFast.packedGroup 6 0x198435891b7062a045a17ac4612522338413194bb07fe04943308117062a3d1c03990be85cb049499042c184aa0d82150c3571d1e0d5474841c183823bdc345803f07ce098a0e0c263038203c20fdc2630346167c18f82590235078617d8068832300cc006416fa4ce001a08dd2eb025501a608d8c3f0e3a09a4034411b8236490c551411b85aa064c08d40e382de4814071921882df05bc334867523f105be903866b23cd038e33791f680d310d438e811b10ea14841658aa318ee01a430e86ab07322de4668942118ce31bc9c58bf280d320ac63a8a230236534c054852118ee503c9dd8c2510ea2a8c26e8c7116f200ec0ea80e3176a31b426a941917e631d463b8b790b2e3094638811b0cc20bd4122801b0862170c228806881c7165c25b82a101c60b040b782e51102064431881fb03c2023c5f982a304b2085a21ac435248a2a8a21ac00318e10d4e4ca8543150100f601e835287fb16cc42189b0873b150c553803b16f902064fb8a0d1426265c04089e485eb0e7463842eba22a441c1959122810f0b3404342e18886204a082c10504c506b61df803f0bce06b2135c435181d06be0d7826a840f194c09280bf09be035422641af823e29c202ec1af06060174103403f84c60794076803f05630ac4a3e81f0856351f41fe428b851a071c181424d849a071c14a8245055d0936175824505c108a61148ef0807f03b4131803f03c90606158811f049900fe0c0828b03ee00fc09c428b8552491a0c0d47d0302070409c4181807e06020f5c2f5022607aa01ac0350515118626f8d22855b0a3443a8a7083bb0944156403782ee515401b81b924aa495c0ee445b9f6e49549b28459829605b222bc8531671114e31d8abc888714242934437915a4da221ac6370c76326a217d0dd0bd6437a06dc0db24c90aee1588119057510b6a0d800686e305ec1b882b8883715649c6435b9d5e46541ad9144882b1604408440b8f6213e21fec1c1000d0bb61f682ec825f1ac409743f58b6e1452177c0ab05dd0f9e2f380aa87af3a040798f80849f093c6734093890e024a1e8d06920fe10ac7dd438d871a444a1e4c42108463fba159c4bd05650d5e880911b06ae3a5a1e3c80906162a7c26343c38912408a1e0c0b528610ef6052888e8767136c23685bc876346a42fb91a08753174461643a5885e31621d1c4fd263213da1cec65718490a7605d809d24990986146811304c1064614e940703210e4615d811304990e2e282850e86f341bc7de842b21150dc6411803b15610cfe41683710b320cfa1b8c83719090d9e5348597155d0d8e4148ad50b2e2c821a0c849163d0c5e53788391559099e0e781c704cd0ba60d68262856b000c0fa418d854a36d2062c11d06c60d041238317023206340b881c1056a000c9be82e903ea03142cf82ea86c704741b1824903cd0d8e131811d0482047c05182ad83d2000c05082ad196607040fa935f22f203040af823c86c302f49bc806107210d462a887f50be617ec8fd4347a372464c432916085db0cec3a1878f05d90c3e18781928017002c36241ad801606b21a2c00b1b190d0600593d0801f002c007431780162802184c00b16990c0e0058aec85ef002c5e742f580162b12177c00b141d0bb6005846685d7002c5ce42e9801630c2171c00b17850b5e0058c96857f002c56042bd8016328215dc00b16390ad60058b048563002c62142af80162d6214fc00b18090a6e0058c08852b002c5b2428f80162e32146c00b15b50a260058b8284d7002c5b6426780162e2a130c00b14d909360058aaa8487002c646422b80162aca103c00b164d07e60058bfc83d7002c59d41e5801632a20f1c00b19050766403925c83a74dcc55041c3814a191420b41bf937a298408f8b14834316bca384193897e2ec4003418f84da4e8a0c6c00b1512047c60c4181801609aa0b8c105004e04e20aac0e502e634fa0a8c00b040d04e60058ac7023e3172095c00b14f10416415802701e3028c089804481cb1dec6c28c6a804f00a401381eb0ea1036e2ab81850312398a051c00b158d001e014800303ea001c23684db097e13e401f80a30f1a0654357826d06ba3512051c007000607d426d846d02560d743b0803f000e000c0fa846d09b604ac1ae802901ca036c0728007000607d426d846d02560d74185803f0b8e12fca1884f90c1a185401480a301e2034406b9011243609b417994d502324f0c0a840a381ca001c00181f509b611b4095835d061600fc2e384bf286213e430686150bce0e7c01480a301a2035c808921b260a09b417994d50f6a3d947758f5d1e7615ec2a740a38b8e033438e937f01450396003800303ea136c236812b06ba0c2c01f85c7097e50c427c860d0c26185401492dd027203c406880d72022486c982826d05e653540a8934b01ca3fb40828f5c82a3054487040f1819a1c749bf815481b71de408c80f08147028c0a8807301b60cd4197916682ab028c0a882d902a9054686b833b215904e65038a13138a282450682fb0b3645da099c77925ba046407e412b800607d4003803f08da136c25f943281fb03f457d863515fd03c607880fd8c6e2032072c463147d033606680e481f719bc86b403fa86a498c04c85d7007d039640d8cdb225e19cc90140cd8c621e9466d91e50cf244c201fc00303ea001c26d846d0a36)) (q (ReplayFast.packedGroup 6 0x47408f825b0df602fc14a93bb0f1a179407584dd28d2065413e8191061e02cc1ae92f704d20abc101847d0c2a05b4108818b058207440e58b4a85832dac0e38ba4831701e41e082c0823f03ac08e84dd017e1e3414a9469032a09f40c8830f01660d7497b82690a36029c37d8167055e080c23e85c714c6184c0c58079023e1de41e08ecc8317171c1ce811f0ef22dac0c58eda85834c2c74942af832a1e34a34826d04f20abc17892de832312e41ec819109410abe0ca827d04f21e3405f846d09ba1bec006829f006631ac20d888701110ab601983cf1c9102ce14a82ad0fba02cc5d642ad852a20ac4108bd303aa2d4208ec295055a0a5c0e5810502390ab614a8109038e0a5a133c1e504ce0754184429582060b041fd81e503aa075c177810504d23bdc1568741055e286413782a9118e0a3c14a86570c6e09141d69410892b195c61a440b8cae036c61b430181b20c02160c3fb0b3e01fc03c840b020a21d4160808d024a198402a83cd1d89102e1fd859f0186000c09c438d9d9e0cb475442ab823e297a12fc1e1188104a60948559003a161c37a86fd04be4e6214fc02b2592167c03341ad84c60aac0d642018402400c14f8fff066a401419880af071a0804801829f1ffe0cd4802840b02d63fea205c20120060a7c7ff8335200a0cb47fe853b24ba19cc804429f864a080480185650ade40143379008840303741009005053e3ff41978fff06424d62191d27904790a7e06e8ffb0402401499f8677200d080694b8fff04020a7c057832b06463ff214fc40b040308040b58ffb053e185417380c4853f0f4c100c16b252e3ffc057832b1ffa4cfc80389f91ef24d8c7fd8219040211ac14f81f9829207e2205c4f320150e3630a900a863b0c741c6910b085644aa1c6c423071907ae20581ea83eb12fc00193ab03e90e6e1db827f0735124e8c4832d22ad122627c860d09ed102e205855f23e9120e13f8a4a816b02d49d5447da756106e24380b526fe01b217bcead1d76108c72e422b84560bdc4da422b8226106a029c053023e08aa23cc22b0232295a23bca9314b604644cf447588ea044c08a948888eb11d408c88cb18c111d617b8635134511ce239847522b60cb48df447586620cac8b34473a332453419b918c88cf12e43dd446386660cbc8ad4461a2de0cdc8f1420389b6024c10183a488bb0eb41e4445589b60d861b093cc886b09fc1e09336886304640898a9c885f2c2c08f8a588837047c586440b884610847fa43f9a14e42dc19690d087cf429419a90a087c720148a243c98292466a1e2d04f065a413219dd12922060cb48884069867601a21dcc3b900d10eae1d5806887430e8403443c188c601a21dbc3c500d10ce619c806885fb0bf403443ad88ba01a21a0c45500d10cd619a806886670ccc0344331866201a2197c32f00d10cb6196806886570cac0344319863201a219ec33d00d107de2358340835f07dc0d742eb90460baa1d2c46d07810e66413949682df34ac0b741c38986070a1c8c2d5000d007600e841a86fb4ed41fc43718882169a0c1c183295d0d8e06983e286c34dfc310435388fa129219bc33700d108a61a982291df2088c7974229844a08a21a9ce1b1e1d0d461df80c328460ffa1a0c3d9268602ec13942f7933e045450642e5934a0b8e08a8a148577282c08a899c851b2a640898b1084572c240898a8e80fb01f421184211f9107de1e48feb085647920f5d1b323323f842268425018602541ff41e39f8201f421290be835f3f7c8c98425234906061728a4a82fb136c2054151875a01a209bc36d06f9046e1b18340810b00e412c86cc807304240f18137010a096408d81c10072054497582f682a300fc26c82428073166c12c941b007232cc3e293f70fc24bac3b382e31b5201a209bc11b02a20112042c11b02a207040fb811d0232021415d828d018a04da0a8c1c100060ffca0d93050f19046e08d81af0382046c0a8818102fa34cc08f822a8237070412c81091dee0e4408d87c503d50c5684680731e450bee1a887f5085e1fd42f785f521c90bd62b9886685d70dc45c0403d807a0d4a172ca390ba2278213fc57d00d1081e1db806883f703cc55f41f386b2363a0c1c4bd0381052618a806881b718d43d640d591522902046c06905a2023406d84bb07960352073c0e7029239940c28eb28293060c0c4901e81ab137406a92fa81b7023416881f301b6052433041f385a24a440a4c4df0dfd036e2f3803f011a0b4434580dd040e04d41ff8519022d023617a85e705a2036c0a4808d032a07cc131803f018a1a2c08283ff0cc2049408b8315217e01e498f8eb683e70f2c25d82fa831b120408f83a482930b443d540db8bce0d8401f868b011a036c948937f09be02fc13481fb268a04ba06dc36104c6036c17a8149031a0b9403f8868831b0184006818d036e056430d8809035607cc6c1418d85a205b47f9854904fe360a0a4c165011a179c1b0803f0d160bd403082d102d2160c006827f1b064b1c175931f029205cc0c6812e84ff09fc0f9847485d7036c1c2860f05d50d8625d80db05f71374168946f25f50b9684790910656423206dc2e50c2618341e582f50bce00fc34582d10d6221d460f92ef263e09c40dd815f01b60422172c3cb0b3e0b9217ac2d1024e118417a80c32522179c01f868b024a) (q (ReplayFast.packedGroup 6 0x11c089825d05ce1c4c0ec86a901420eb41ff80c502130424339866b1e5904267b986791e5d031638981d9021102860ec8f271e163d7c1128a8a813b016412e82e70e2600dc0ec86a900e6011c08e80631e4e3d7c58382251e15018e1d683c107fe031459a403780b20974389807f00f201cc023811d00c6008492482a504f201ac0e38037274a393c1b9818a806f016403180210e26047401b809d004e35f403585e100e6065c0508f0d1ec23d8c0d385ed06be044c53d40a180c600dc02c811d008e1c4c12e82e7195e0084152924904f201fc03581c709760514000807301423d2c275843906da06e425040a180c600dc02c8047023a1c4c12e8caf00420a94924827900fe01ac0e3800100e60cd40c88ff306ea02840959292838f01fc0398819079e3d2c7a680691e6906e603981911e6e0cbc7a08cbf1ecd0646034867b0629062e7258e5100d2394a0acc1591d420cbc7574159866a01a474e41379d3e3af40348eba80c7097404e805905ce1c4c03182c92832286413881bb08b606e2031c25d006e000402c82e70d5232bc03f8073008e047409b80df00c601ac7b386610882484426d80bb04e6119a031c0cd223e3ca4330844109d613c43f58062826f097401b8073008e0474a2b806b1e51033e40380cc813b057c01bc05904ba0b9c354871300f2011c08e816d002604dc1648021283228640ac904104e202743308807083a00dc963818b019e05c47668ed300d23a9a067c073273e3b74067409d80b204dc12e816d00fe01e4023811d013a03320c5c0fd04d6044c0ea8a70819f3d147b2832f1e75021604280de806f008412e8caf0e2600dc917409da832097417386a90b8e02749448408813b097417386a92832171c25c8713004206cc1649041195e0ffc93c818b0c96151404e80df01c2032204ec4b90026032c1168405013a064402a82ad019e0bda0c5c25d05ce1aa41ff94190b8e12e4389802103660b248208013195e0f6c0c580cb082208b404e819100aa0ab417b84eb256d064613984eb1015062e50c827104ba1c4c06f80c925a6495c9cf413780b2097417386a91ba244d409b9373115a488c15180a51b1104de12e8047019904be9b980cc8257136c80081f7079d042612e82e70d521c4c0e980c5a52e1022050c6610766136c25c877320020f64050849d0f9e140c81440a18cc20f64800877309720ecc26d84a1014209dc16e829d018a04dc1b5818e818b40a49d2802f0019028633083d909b612e425090010766201c911931d093e0da41b2403789720b2426d943107b2128411692ad006600da042d22f294221b202cc1090bce04ac01f868b00b20314082811d00e601e40978085041602840f3412f823a04bc062412b821201640628105023a094c0ef808502ae032c9c74109818a04140f281d50211016602c80c5023a04ac181812f8592097482080f082570474062805900fe01e402381130256094c0ef928b0e9e0b9c14b8271057e232435e83ad02e2183475d412b823a03c42f3803f0d16031403c8073020a082c1539341007228640f34059818a041408e81a3038e0a2c02c807904c20ac410581df268200e40f340c5823a0312042c261038e04aa023c047025e04140c882a7010a28641334085808e04bc0c58191041601e403981050bce00fc34581d103ce4df404241e784ba041408e83450b8e093479693071d31074615380dd25dd064608e80f08317011c0978105023a094c0ef928b04c209bc0e3812b01a63312076c1e70c6e03b2097c46d056a01fc03c8073008e11b408e80d301ba1b3417384f3077e04bc1938165271e076423d81711cba3ab42158ec4825f11b406e82e7077e1aa427980d308de04bc0b88f4d25223cfc23d832f08864b1c79a4171a63e0084983412f9d223af472e812f1d5a0cbc2158e9f1d8a110c963412fa4f64dcc33b8ec282430a3408c82aa818b07c4024c027000e4df401c4047823a011c02480c300060c7a024c11d08d603140978121012e05c400681f100720124216412f81b20474a1a831e824303740974047808e048423680c3032604740c883eb031506460a480ac831701cc2798f48815b10bc08c80ac8243011c23680c30326037408e929100e601fc79281211e7d05ce0bb8173009d011e23680dd008e064c08e807f00f2030c94892c91d5a3a44090c14905b210bc056c1131521011e0238013023a034c06e846f08da064c03584ed09ce01e494a87db25924b4c25083e5282618942848511063616140c68e951dc5011e08e80d301ba11bc236819300d64a4403292c902ee039402383cb061619840618079031a3a6c7548e5f1d6e0b643f68149015a2c2a072c08706360484662404783164f0407285c70266011a0c5c661263e01e403f818d1d89047e1908322823b0a5408e830f277602cc08f846f08da034c06e86612562534c02b80c3031a01e403f93091d363b1416c83cb25220c2c0c88ea90292097c623411f81660474389811f252201e4039811f023a1374059835d27760c3c0c5874926c619840c68191071a4bdc79e832d1ebd062e03c8073023e047426e80b306ba4eec187818b0cc206340c881cb83960cd4196917083974794197916883233adc97b8f468317047405984dd06ba4eec1878295205e0c2c18687d70eae14142a291350dfe09b422f8398823f) (ReplayFast.packedGroup 6 0x4f492a8111034606a4059806a8223061408886e70bc6050482d8cef221105060c281110dd61ecc37385e3028233bc8a1918d231607fc00e85ed0de64e1c79f8c0f1d5a0d34297930482834184833832d008e41c209ec5230a7214dc29d822902d600cc29e80af030a044437385e30a0a0c942c18a4b0bda49548ac918b20ee447419686d5237a034c7f34111809a04f4a6390fa81ff068c98891cc809b006443d80ff0ea6432c0c291ce806714f429d85370b0614140198165064a05041318a4b009a044465a819709ce034c087901324be01ac0a9818121e1054e2f691b1211241148be81531ee1065e0b5804d0066160c52581410a0a0c9429d8539012a17b492a91f3227619e490a4111806601342c181410a0a0c940b5853d0a7614dc29c85232026098c34e83cf069a292c173824d0bda44ec82282d9030a271204ad0b121820cb486d404d8066098c2c18505064a05940b5853d0a7614dc29c84f3012a01340cb85830a6e14f40b5803304c60254130804d809a274a04ac03304c613cc2c183cf0976292c0a08505064a05940b5853b0a6e14e42cb81a7049202541398111202641f44ef424982f6098c2798165032f098c809827d0302065a0d3c26307820eb41a8849f147d065e42f82ac8283141419280330a6e14e41318141235633ac19691eb09e6483a0a0c5830a6e14ec0b5803302ca1414192826302820b9c2798273202606048f491a9065a45d20a0c5830a7214dc29d803302ca1414192826302821a7415984f304fa217c0cb41418a6e14ec0b580330a0a0c941318141221e4404196912709e644da0a0c5830a6e05943578141210a43ac0d181a72622482a0cbd0a921720cb486941418a6e14ec29e81650a0a0c94842917b235e410c1508cee8253458c81b91951eb212d483d411184e604a2019c141022200cc0b2905700e63c420a0c1110066160c1e9853b0a0a13cc0b2832502820a441e241419e1601cc82941118b060f4c0a084f3022200cc0b2829120a5050601985830a7614dc0b2828d20ad04462c1853b0a6e04440a080330a760594148904c828311441e783d30976065c14541118a0a0c94019816b0a720cb40b290590cf241b2019c58300660aac0a08110829b435c85e832d2159050629b853b079e0f4c25d802b029a14e413e8066822300cc2c183d309e60a5429d850502220c9414b41118b0614e429b83d3006604440a082ab029a09f20a0c2ab0b060f4c01984f3052a05ac29e853b0a72141429193110f6a0ac400e86f50dd20c94100829d0492050400c943c85630c9415642ab8b060f4c01984f3052a05341e7816b0a7614dc29c82730252044415542ada17642ac19690d4855714dc29d858302d6053413981290a76141419287f1052d04a625d802b00cd00ce0a6858307a60f3c25d816b0a7614dc8098129055600ac5a48066805700cc015838885571414192858307a614dc29c869d052a0f3c1a6816b0a7a14ec291824da1ea080486090b1213e07fc19680190282093437780d90e9a14c47c541298b060a5409442a18032345a094d0130a6e14e429e853b0a46080479090eb216243d4878801902510a76846908f065a424a14bcf1b1e2a0cb478b4295829a160c0b5853d0a7614dc282807305220c94809828d1e923dac7818f711e6206142f682d925ad0a361e983cf09760a32149cae3022629ca148c58307a60a440b59013037a0a4c14a826f04da00dc11c82370182110a14ad28b006d0a4e13085f882233384088848d0d5d0a462c183d3079e12ec29d8537051b02cc145d2c9252a0e2213ed0130d5e1234136923884e70b2416f90132471098615986ae849b1abc86d422b845611da114c2290b06093412fcc850772292a126c24d0a6e14ec1cf85830452079425d880b0a7a14e412f84f7040205ac856908d01b207fc10c8c0e84bf08a42c1807f149509362c18229149601fc19583370b0608a452581510a7a14e42828325040242f485a816b02ca034c847904f1f8207fc1118c0f185652a442e42298756160c0f64225a3660cac8bf421182ca06ea0fbc453150900d601a84a083e706e48b641f1842203320f5c473065203320f3c4951949077e1ab81f30541077618b8a710b320d9a0ecc29305210116022846d0182106a0eac05527860ff473e8e870cf63a120e8c1e122d5073e08982e2808b077405182630226031c02241c7a23243ec1979108837301a4196919e815702ac13141b18292461a0cbc4bb13410646751832d1d8d062e1fc83e7065e01a485a417184da4e420a2c6a7075d04ae0d888b9084a10847ed408d811a04ac212842b1e8104ae4598ef2811b3d1c7af84231df101960158067011a0192062cead066a3af204ec1591d6102661d680c2810b021404c8f4d06623d0a04cc33d066a3cfa042cf4b1e820ccc7ab406380c63cdc7a0832f1ead018e0318f3300d23d0a031c32d066a3ce201bc059013a00dc9ca920d01320bc201bc09d006e016412e82e70d521c4c03c8047023a05a40ec81710142496c09580cb010a018c74980c51d99018e03183c102262afa095c12b252e1132095c3ff064e0c740f583ad018b19b476740a1a4460a8c13b94a9042602940e9409d806e059401b805904ba1c4c039809d054e4e54a1c80291432032c0ec8229186a07540e78b44813b027401b805900e6))))) (q (q (q (ReplayFast.packedGroup 6 0x451a024c11b02f228ba01fc2c7244e4a2a005c00b04c500e61aa83591d510046866832b215d002e005804900b209a40d680110cc204941248116801703c400580390091002e024800b007e082c2e3403f807e012443a800b0416051a01fc049054e4bbc12e804880734df408280388017002c345805d05d2179c01f405d801607d2014c07d00e60232005c6d710ea01ac36b86a90d4e07940e0887500ba002c2f0802904ce3c720cfc27f232506661f0806c81f743cc07d90e082f3081c12f4175a392456c03491be8243048452540c183c2021e517805380a611e2022c3d5036a2e0201ac045002205d40438035018211ac06c82050a520f341e9826326821834353928b068a07fc179821e8183030412a8801008a05d404380350332113432d817907b24f342428417082632ec1e683d3060e18340988349045905e60228011040a30ec0ba80450022095410282c7006a030436886a702f101160ba8013010e00d406084db08da13c412a88010e9e4f340368045092e0f84044800702de086c0c1c5d7079d05d606080bd267601220aed16723320cbc8f14087810e4fa4024933b010f00d4043846d08d6057406c8011040a14a4060826302ea05e61a2938f02ae087a0bad43501e105761298048828f0d1410f40878182080c0434145a24a0ccc88540c7a216466433b9192810f098c02c801104aa031c060844d006a06640a2808700d6017478c8f1706623c6a043c08702ae1824141816d0a92062a0a2c03503ca026c1db911e818f030412a88008137006492e4035828a026ca1380c70069026e0a2846d09b6030404d8361006b051423680130b8e17349538034813705140c9846d0136030434c815d078e051c0ba9451064a01b20bac3e1028a11b40a380a704aa1d3a0aec0c70289051e0a2846d002600d42e64145828e051400880c1040a094c945938f0552112c9448174828f004461d8204828b026c2e3850728a21a5c02486a703ca0f4c55085db05f5026e12a809b028e0ba402482c7284205142e3414781360044060846b028e4a2422693cd0cb2196c242817502ba0aa41024147813603042ad823d0cb2196c2358147279a12140ae817588d619641318059077a4c6c9ae818a82bb1e1c11382e8828f030440040ab8f0e02ac1fa83ce813711b4060847c808b01149d580c108da094440080452862113432c88af01360f3c0a38c3b0d5d051e1fa818281370114128846d01822004a1c84db2776086c24480870d4a11b426d943106ba1854185818b00d608ac1e08f2906a601cc31a8a2f012f07848b34035818211b426d82511002112424d8497089a11f44578097041e4db404d803504a2200455085e102ba08cc118824b05be051a0aece01050209e4357858f033d051e42f818a806b11b432d865904a2030401a885d008a115405581472952122c0b64147812e051c098846d09b650c4244800d0c260d2201ac09703d2003407782330cb2196c10d943908da136c9dd825100260114118803502ea05e401683d9026210540a3821526da0d740ea822b039e0f041ea8a7081571a940554139949628bc0ed87e10e0a04e44e98883147e27849c5941913e904e651f813903c627d209cc09107ee530450240a384c61aac366825902ba028c4de89f504d2334452081391409057613186cd04b21aac27e846d08de290450289f502730a6451f410ba8720e4207aca0903c22832076c47f003205b2063c46909b603041b040bd88da11f201dc54316f600ec55240a38e260f34131811301460a9ca5d810304164df42e383451432087a055c4bd0b71017e15d810300be264c08a88a6811f3e041968f7e80c3018419b806921890186851833d214d0046167813904a61b44131813910ea028c063944f04a6016408280bd059e30ec4eb928b19e60ffc225815d088610dc030930902960804008808f01560a24121803b01e902ae0a480ed217900461eb801104ca07e2030c139017a094c945826f16aa123ca2780ab00c20c04085413984c602ac09c8cb3000d03d625b80f50db61f940768b6882b706ac0ad87688157093411480aa849b08a412982cf0da108a6167819504523bdc0244229849a02f434582cf009233cc93c85c7068a098c1ff8059217a3f1c2118471045109361318049049a095c082828e84af0514024424d809221d4051803b009230ec43a80a3059e031c4eb82bd05ae21dc14d404984c6012409c4249a522052485f40498092098a114c05924460d14227421f84c601ac02c805d1e3d07fe05183450b8e01642ae41f380324d920f1c2a304ae488c0a194a9110a13fa0eec635137501f603e81e2834f0da42019362832f182c1e7415382a6124c19b83312291054e8dd9163065646520a0c0190b0904f609e81b903e60cd48a4413da2c6477c197919482370edc1dc8c8482230774089811a81ff0b6403989ac809b3d7c3368f5c806740e4336903a804b0994100401982ca1414192816b045200cc29b804d223614e48e7853d015e14ec8ab80190ea61b9c2f190750b0646240128cef027a264407f404d822200cc28283250a7a08a4057816b0a7614dc29c81410dea1ba402690a2828305ac114853b027b4244851905121660cb401286d50d92430c9788fc3043e433421d8662822314f41148033015e05ac29d85370a72160c2828523064a) (ReplayFast.packedGroup 6 0x30685f91b3016700dc96e40ad83260bda030d0b520d2442c80d8f9d232e466c369870b080d014e060822a808303c41e7401d8082007418d820101261e6410a81ad020a089c15d8311005b171c17b813322cd007610082ab012e0afc00e825d05d2012487d91530cf6455200ec201042a06b40498799020a0aac04b82bf044e0aec17b8087003a06d40ee8051005a081c0ba877b0b8d010610080930f320aac04b82bf057602cc020804905d2014c056830080a7080410a82ab012e0afc020804905d20cdc0498799035a04140098227057605a418880450b8e50ec07b929705f50106059820101261e641558097057e089c15d8035008228bc03080530637080404982e90565018615582bf145e46e4029803700c102ce10080930f320aac04b82bf044e0aec01a857706720c6c0208a2f00a6097405942fb845604cc7d083ed23310bb687c806922150b0e87c910b221a0bb47c642478b523f72122d1e1252e465a10ecf57252e3d02022c19d0089081e0278055005e0afa0f7c1ef067a0c6a0f7c1ef06620cdc8a341ef843a45520efc1df065a01a47cf41df9f320cd47c94137966a2fec02d89ec81f343f419a90f88167447c40192a0815f025c1a682070b2a0c2c8ab8041803a0aec0f0899f069a0c2c04b8201015e01544e582c3008205a409b40af806a27fc15d8097040202cc0ce80af00a102ce0b38169028627b4122911900d2445a057c02d0576025c65a819b032a03e200ec34d0616025c15d83b9003a05a405781e1016632d40ce819500a200b40cd80f9854a08aa059c2bb012e0d3418583b9003a05a40b580af03c200d402a85430586077c7418b63006e091c5b540af869a02bc74f819d0a8502be85192f700e63cd200ec3b9069a0c2c100801d015e399c18d40af84020d3418583b9003a46e48aa832d1cce461a00ec3b9069a0c2c01a80970576080400e92f7036a04dc0f78543063601a4944937f22b2455c830915d0bd206740b390fb0c3603e200ec3b9069a0c2c05980af05f6007494482dd063608761969186803b0d3410e806903de471c839801d1e9908761a691bd036a41c47a5801d80aa00740bd821c85f7454c8aa831b26fe19bc8ae40b387720d34185815f0c3606f40d482fb178a078479a90a30166147a18dc2dd066a01a48a1431587da08aa056c355015a28ba188d297044e08541008093088e0934082848b0622096c94d43118402085404980cb08910426a2d8348809b04240268f26861f0eac0a88a4a81df03c4077923a856708540a0809b103908fe1ec82d682eb05d4230833d0672459a01ec39d0c7600f20f5c14101361f7a04bc201049a075408280f1061e093411381eb062208040ea809301ae032c159936d047e1e6404b423f8402024c10a81eb01961124159856f01ae09340788105045a00d440392b30cbd025e100824d01e20aec04b80ad223d025e100824d01e2041411382bb145e08ac0ee82f7012d02b602983a7015907ae18a853f03d608fc12680f1020a089c18d94450ee10c6e18a822703d60934078810502861dc218bc2e5037d0c5611f820101be09340788227291e04140ea830f062a0c5a0f5c201047e09340788227291e075408285c7061e07ac11687f7064a0c5e04682dd0cf211ca0f5c24d044e08fc144820101be03c4a4781ea862b111406641eb820a171c09981ea847f09340788227291e085410081d5020a024c15d823f04b605ac12e87c70f3204cc17b817522ce0ce48f1430f8c1e4eda0eec47503ba08aa17bc3c10455023617b830f06620232187d0fb065a4422184c30906620cdc8504309a1660cb4851430386060c248de833523150c2619e8333232d0c0e8f091a10662471a180d1df22da0cdc8e2412f864a4dfc09742f7a216445c19590fc85eb42d4861832b21490b7616e9153228a0ccc8b042dd85ba461419791b885bb0cac19c919283330b8c1ec80cb05b9002e0cc800a817b02f400540ab8156002a10dc21b0015042e085800a85e3122400541f583ea002a177c47d00150ba6389800a85c7531400540b5816a002a036c06d00150b76233800a85af4cd400542af855e002a167c2f50015064e0c9800a8407080c00542c18e3e002a15fd33300150af6436800a82fb05f400542bb8b9e002a159c3a500150ac61d9800a8127024c00542ab8786002a154c3a300150a9e9d5800a85471c6c00542a187f6002a14dc50300150a661ae800a8013002400542958a36002a148c5bd00150a3e3a4800a851b0d8c005428b8c2e002a144c6fb00150a0e4d0800a85031024005427d8b62002a13cc5130015099e41f800a802b00540054265a72a002a131d4d300150986a0e800a84bf3384005425799a2002a128d43900150936a18800a84974f040054127824e002a124c7730015090e994800a84674eec0054231a562002a116c6cd001508a6808800a844f4004005421fa5f6002a10ac4db0015083e274800a8417139c005420588de002a100c46d001507fe25c800a83f31a9400541e989ba002a0f2c6ab0015078e354800a83b70f2c00541d589fa002a0e7c4fb0015070627c800a835b13dc00541ab89ea002a0bcc4f30015051e277800a824b13b4005411b89d6002a08bc4bf0015041625e800a81e312ec005408d866e43e202ecf19216643141cb81f3219101667eb91710856)) (q (ReplayFast.packedGroup 6 0x2be04482150576024c0d682a30f32041400781e5062200b2056c19d1701029e0a883a1145d024603d8049011228bc1ac8153011f183c0ea408983de0b72037c30905e901b607883850706183c24881aa8067063406a402b82260d7a012c0190626080400782e30502004c063400f80320c4c10a8201006a02b4005829104d2097403680cb001e05940b4901303a60864139806b005600dc14e82970066009409b402b80d64b740c089e1210e05340d28f6c801f002c12e806d040200640568013062600c4007833505ba0f3c06386710395003e00c8313015a080401a800b04d2097403680cb00560224007806325920644079818b006e2692007c019062602b410080350016023c1008019015a0c4c005825d00da032c044800f0322015c10a826900560a444d2806f147a0d4c048941913e501be10a8201149602b4005825d00da02ec148813900320c4c10080f10eb609344e9837b0b2e04f2007c201042a002c12e806d00560a4416a806f01e6003c52589a3069a0f3c057408983be3e9a036c00b006a0854100829100320c4c226921100da080c1e7873501ee07ac13480ad00620224047c037031502265258089183e060413f91ff0cf24782044ca4b0716274c6cc813d0b2e4b2451e8435137500c60189125065a43fa030c089062d00ce0a687a907de023a018c313065e03e2015c0bb01960aec0c18228801702b400c83130402064c005816503d6026c15980cb017602fc0be8093079e1d540a08561062608ac17b812d0056033c1568397052d00ae0a085610566121c04d816902d600c4015806b04221abc13b826d0d2e084c05a83bb00660b645f5863b03fa3ea2005c2150402064c056803500320c4c059800b0b92029c115812105ee04b4030827f1c1238340789161224a070407b80cb01de3e9c97c83e907e2072c22383df01ae1d5407f802b036e40b429f8d7d0c9d03fe1878313058a018c8168393072a04f439787c10bfe0b6407f8073020e274c4fb818702fe088439940f78ff601b2053c215017e4aba005c019062602b4100819300160a8417b812104fe02cc8928347024209fc17b80610316210416c837b1d8e01e417289ac801702b400c83130402064c01a80d70196002c2f280a7031635f442f40d7815a02cc100801303260a2406f806b017601843ad80c7024502ce00c83130402064c01a813504b6035c9cd818b016603be115812105ee09fc0ae8fa707e64582067c75b037a217a063c2150eaa110407740ad84024b1c54f9363006a00641898807026a033200cc215040200d400c8275018e0a64056810104ba4d8c9638a9f019d031e00c8201061a0c2c4e38198815b0854056801904ea04049b1830b10124b1c0c98505064a03c4126813b00260da43c8811100d614247f98035018e494c0db813502d9031e06380f702410446006875b0d42217c98880c68203089c12483d9079e03ee1b4829a81ef0ec42f885ed233d031e85d90b7217217a409040ad803208541008269017e06543cc82ef04da0f641e3830b05321aba044c431037d0206176910c80c308ac090808705ee09fc0f09160807b0444143401980320074030937f042a080404480c7032602b47338035007a03c414c81c1064a0204144859f0f1a0abc120825b06fa0a7c033802b10be51442c880b518a6076416d873d0f8603dc07d8f870cea157207dc99f07362aea07bcf8503f63a1205ac3c10f510206192819304560bdc090884104fe45847d383f323c61a5c9b9403d879e080404480c701ee034405a816704b6090410a8193015a00d414a86130b8e00b42cf878d055e0a7c01e89d301024b741ea80fb078207144ec403d823a03ec01e931481ef085410080ad079e0a5409740c7842a080412e82e901be1d5421f801301de0f3a044c0ad042a080406b8089052204ba044c215018e126424b80ad090e08040c98089087a035c94481f102d9031e065821504020732016c0870456078401640c1810e08ac17b81d0815b080410a83d905ae032c34740618402018404ec3d905ae032c1714061803208040c58035013a047401b8060813b02b40af8167003208040c58215013a02fc3aa806105220ba406080f71afa171c96e80c7229a01a48d140c185d205dca0c8c1f020250aa04ec0ad02be059c00c8201031600d410a80df089a01b4005848703820274060880702ea052ca0c80f682eb009c6be80a681ef292c4e980e783922782060c0190402062c0c980610167167c157885e813b0064100818b003a0ba4309819300c204f42cf878d055e0a7c4e98189013902b600c820103160074056825d01a2064c030859f0f1a0abc08e82ef053e217c4e9861301cd02b600c8201031600d420f80ad089a032c05f82c300c20ba401b8a4b033e02cc8a7866f228d02ce03487ae815b00640b68201031600d410a8dd10ae20a84030829105d200dca0c8c1f25ba171c4e9865f229a40840ae81850aaa06e2030c019040208540c980ad045645148c9827f03c2021c14c81208033007410a8201003205a40b5806105d20a5430a8193252e09240be80bd24e2032c05f821905f600b2030c16b003208042c2809b0aca01848a790f90ce64512030c0190b0a159404d82810ac2144410081eb017e032c0b2816b02d200d410a8061015a0a440508649018219cc84780b30675) (ReplayFast.packedGroup 6 0xb4c0b2823c80a351a4033841507ca0422017c017040200440ed817901ba08b415a8051031e00ba028c5170a1209ec13682010022076c092820b01ba08b406982b500a2171434f92b7069608c403040518022144441d801702f2037406c82050496204c17c85c680730ad4017c2eb00663b9a00ac2010022076c15a802f05d60052017c0110c0e076c0cb8017040205e406e80d901a60814125819d031e057c01788130b8e08241068d6d01624d3a017c6610ad219743158236802f0374008820b024a076c10082b500aa0a14028802f0c0250ec10283e50c4a18b467a94130496034c004823102f208b40198133243100461009291002e0374102880901c200441078147045a034c0d3823319aa08c4a348065070d005e08280e10022005c01c820101ba08b406980590c1e0e140b2823d00ca08c40d24059818600cc02c403981ba08b410082b5040a0c84330844304664b1c9388107040a080422192c70cc208cc06980dd056a00e200bc01101c2041406e822d01b2034c10082b5040a005c1908661088608cc963927100f600e6307856301ca01ac1c2828d0eb6081a00bc01101c2041410080dd045a08140199121002e4cfc9b180c6802f080406e822d018600cc10282b52522463c0a480d31fd203647d2808322420d348ae810d002e183c8ec812d070a171c1188155040d004606e822d002200e403f40c7901e472a03fc205061603741008205006644848ae90cd008e0b6407a40398022081418581050402037411680c3056a0c843308443046649c401c81490276463203dc0c703060404115867707e64552008c0a7002200e610086610466037411682b502590046102820101c2007408280dd045a030c06982b5023e00e4318803306161144008801a80b301ec199832b00b101ee8a7833923490046008914f217e444c1aa807f05b22822008c3330656004433e8dc7220a3f646e4818700fe1f243e58429084e2834517877d069d00e61008205056a0374069811f061600e401982248073080410282b501ba034c08f82050616034c10082b5027608cc118803925ee011c03d8188823f0c2c93d811f064e4dcc09a80390772021c03d823125ee3a5201cca2f01aa077400d823125ee00e2070c2012522038410080dd045a030c06982b5040a179c0a881a703d208c40e780f10616029c97b80331dce46dc8c1807b06321dd20d3c201034b0ad403041518402048e06e822d056a048c3304107820e07740a8812c81c3041410080dd045a030c06982b5040a4a440d385c70356038433082330349038607088a483574b1c9b182e0834f081410082b501ba08b406181052522034c06c81a503d23354087827704da35b4109851102d216220d2c1752321041610080dd045a0ad408281f9039e067e0f4806081c31e54070419985760ad20cac3db0c460af20c6c1490d8103868c091b50656476a04fc1ff013e038202dc05b14e902de05b8aca82eb052409640c782ea031a0c1c183038d062673f832b1d01060e0c1832b067244320c3c2d9215d060e87f833321f1028e505899d045a094c051417f85ce01820bbc1a7264905d60ba833306723e4a0bacf9f06563e620b3c1cb2335054e1ff810506a105369bc82ff029902ee05d8eba828b051488b414da6f215b411e414b83ca07520a1c1ff01e20c2a09ecebb1d420cac75741399d5a0cb474f40db81b607da09bc31300324a42097d1af22f60cb48f74115842a07fc1ec8600812f15940a04021a4921aba00ec02101a60072010c01d041e05e401081e50c1e07e48178097040a0ad41df80dd01b204bc09c8101006604ec118810f054208cc13b826d0cc2085c08a813700fe4b7209dc205010e08ac0ee83b903c2011c8514033856a048c0194139812e081406e80d9025e0ad493c927b064205b4430823d028604d496e8047081604de85790cd0672438a09ac03322fe480c19c91d8825f14fc99c85c719be1dc2091c23300c104060808107820e0ce419591a2820f4534199916e818f031c7d14101a392118c8c640218042041c2e1838f0201041e00e80d9028e1e04080c02125ee40bc0808107003a036402481790246461ca518ebd218a01e44ce820102920efa091c12f065e42cc0918eac825f3a7c851812380f2120a08ac06b04c6080411980330cc204368c791cb065e4572083c01d01b2051c3f3814102d21e043fb92f70d3633e46fc4021803a08041df82b5041e0434024810102f2041c08881e30042170a088c12d01ee06c2010c01d04020efc15a820f021a0124080817900c25304330847b00421fa2083c01d04020efc107810d009204040bc853724ba07cc0a0847b1daa1fa2080c01d041e051c0098107022249ec08087f68223080400e410781d608c4087929105a234dc219410183c6064c030401d820200740f281e30fee0c92080c01d03ca078c3fb8141205e0f3c04440ff84fe478200ec01d009203fc29b925d02820f3c2b287f701260414159821f077e04ac03080cb286903fe00e902f079e022404b9290803b40bc309860f01120c4c00e929081f30eb48f240f784fe0482040c031010103be1f180ef0842108c7ec40ef86fe3f4a067c0cf01af26a44c9811513a9033e0eb8292818f3e6c1978f9481773abc1998ec6815b0f5405640b3814e02cc1df40b5814e02ce0a483ad2309))) (q (q (ReplayFast.packedGroup 6 0x96417381e30002178400691f1227219ec33c920103a6484a016c66121aa426433990ee803f02dc0158180802f0964128801f002e00b4134806b0fd20ac412c800d0002074c026402d803e000461d8010803f00042f08c3b1dee01ac00f80d5006e1fa478e401f801a003e000800e802f00040c0801704d201ac1af929f022612ac02d401780020044119806b0fd24a7a008c01f0cae079c1d48b9e801b00d401880130022005c05281ff0002096c13a802d02360da41ba84a1081a0f7442b800d25461abca0c8ef700d500b61028035002200040129291005a07fc121821f283201ac3f48084806b005c0088205261e070c1b980928063096c0ff8205054e1e6c1ff8257005a0944000929105ce006a016c25104b600b412b817e805b005c00880a5040a00040b4821904ea191420080a101f6090a00bc0a5040a07fc16b848f038210643228001002e1aba00dc0f7025a05241d69192802f0294102825b01be027c11f8ef71876032200ac27f1569004600083cf03fe081405280930c8d00261e780018022000400a80170c22054c000801703b64c941d680150002005c19386110c2a076c2f3801b145e00240d1916b025e02540b482fd00ee40f2004c01b075a00040ed82e9002e182c3088015056a05a40b2802d00aa002465a812720fa035a016c19d0059006e1d680150002005c193860b0c220ad40ed85e702d205940188055015a150c1ad8e851d923b2c00d8e768063005c0b28169075a005400083270c16184430a857703b6179c0bd819d0012025409480731eb60874785801b8b0e05241bb4017802a4a4400a801705d2030a00bc0310036005400082b503b60ba40198087025a0eb400b8149232619848a2825500a6020433b919d02ba07e4309843706b602941278054806300040ed8015056a006c186854508860eb407181e500660f24096401b803608cc00a86610316006c119800103b61f5c18682a10a0a01f40689134803708cc0f4800103b600542f3811d0cc222a400b902f06161f5c186801b03fe151417883ad019a466c81d91f102c60c640c2807120fd005e0e58167229e01a48d24001800200440a58015002e030c12a80d102d619840184001845a005c00a801101860ad401d80f1043e0004019845d025900c60d7812b06660cf4017c0332335000601c8011006a00ec00a8443258e00c433080b9001a00bc1da85b50b4a0dbc000816d0ae24da488f400180224b1c078821f002a0ad4017800102be2a0c0528195026215a4021820d0e9601ac72480850352017c4d44043814a0112018c03b002200bc00a866101720ed42da85a500720dbc006830701e2087c06182b50026010c54180a5032a04c42b48031008b024c3dc4031841a1d2c0358030808700d400a80431b724da42b8816c808700ec0088035005e005433080b9076a16d415a827d056e004c078821f007209d4061816d2646056c0728c7d269e00c201dc039002200d4021801501860ad401787d706160c342a281a11b720eb488f8145014e00ec96d4035806a00e2021c011005e01140b481650085011605d80c506620cf47584043807200d40b64039802a00440179291011205a401c813d02720cc419b8e9c807300440178089002a030c01c83ad00da011430791c2807302240368090806b004415581d5005e4d8c992860f20bd00be0088015056a005c01780890286266410f8351259202140ea81e5006604b41d6814923364614330807504aa28540a282d9216900be0179363006a03c4047880b035900d60179363002e005415a805504960ffc174816b011a01bc01a80b505b20474051402f802e005415a828f005e0ba401ac1d5016604b2017c28f03fe005c00a82b52592023c1a8802f0cc2158c01a821b0172095432e80cb26f2145c0a6875b073200c411d402f851e005c00a82b503aa079430783bf03e64b24018846500ae04ac3f48173265a00bc1668042806b065409f4031825a0eb40a7402f837a0bcc0b981610335005e9488015842a080414c8015002e03a408b819902de009c18592ad0229005e00a8017061500b61ea89d2802f09240f2888700c100561008215052a00b400a81db007200d410080170b8e4dcc02c801904b60144018802f05b228bc50681e107824584338841d0395016601c801726e6171c01a8201042a016405f83250e6901660288251002a076c01c820105ee014c852405184b208b200bc02d002a076c01c8201042a0064189805103ca184c0c9818b005e016405f878d0012005c087818f0571005e189801680b30bdc0ee815c80a3080400a81db007207d417780bf01a208b4060402d802a076c01c82010c2a07d417780bf019603441168215052a4a5c0be848b253600b200ac0150402085494b81d5053202ba00ac201002a022201cc201042a027414a8201047e02940ff83d9082622b4192402f862601e403980630012005e0ac8190802b0c4c00c401184020044948820503b60c2c105817901ba08b406180d3056a00540878087045604b40f0814922a10056100812304da09dc00a820100224a44092817901ba0364102802f002e184401c869f015616ac327857502be084a01cc26d04ee08146b683811025005e017826d002a005c1008011040a076c092820b02f2037411680d300a248fc01c405184f608b430c80510462) (ReplayFast.packedGroup 6 0x62c1ba82b5000a030c008801b1f0a42d47428149000203cc00a401b800200940028098802f0014000800b004a030c00683ad2185002e0058019001a002400b400b81a2002a00cc011001a0014000816b0032030c0128289264a08fc00d83cf001a00140cc90c321460c547c1401b800200940244019875a107c00680050002026c01990d8802f430c862867b21210046065800a801b034c008400b826e004400580050002005c1e7802501860ad400d8001002e0f3c01282b5000a030c006811b00260044005857702d607cc0a081690136037c0b2854d11a216b418e8177025a04840778149075a14d4122824707a2466c2e885cb0caa008a00bc0110016080c00b800501860664000809b0031005e00280110406030c0cc800b0002005c0954011801600340028001040208140bc820f028e004c0c980c32522007c0a0851111a2004494a92d31bc100460008201252200340bc800b000a030c0c9801f02ca07cc2bb81bd025a0484187805d0352033a005c23103d2043c1368cd5001a0014000800b004a0ad4008931f003a08140bc86af078e34dc160401d83d2335400280010022217c0058025018608cc948866100f90046000800b03d208c40878cd5000a0034033804b031e16ec357400b846207a4087826d0016045c0138d44801707a466a8231021e08cc00680050002004406182010f320f6400540118002012400e92f7000a107c0198661031e217c8668179252201f2006c00d002207a466a401f800a000400cc111002f0c3c0964011800a07d4030400d817a4a4400680dd01b2081405e80050186004408181e90466043c330803304ee09b47d791411fee46dc041801711760cbc4d7918306f222c49634017a2823ebc0b4816521ee084c824908b05b207f41118bd6802302f400280c303ea05d400281f5000203dc01991b70136469a006c00503ea00341418060801b07540008040800b0014008800d005a00c412e802b002e00141028001006a05048098c3b0ace4dcc010801902f200a400f91d4806b001401a8179006d00d6006803504ba00ac00b80010052178400f91c70ce2447201bc005005a081401580310d9e00842e380170002178400f9214801b00b4018825d0056005c0028205001a0004207809b088649c4014801f006e05e43678021242900de8e3911d0cee475201ac02b002e00d4002402d80560034016800d000a19840158017006b000401485e1003e475c0bc92168063078c9c0402d81aa120408984568057001406c8264802f0b241308005002e05e41824017802e00a6000830f03d9005e002801704a628640ab80d30ab5008601892dc802f005c16480010282404c2b392391431005e000800d000a0814a0c80170056008401490cb239e17dc8e4402b800a08140154021800a0814010802ba832171a010c00d000a1984a0c802123b2035402390ca8043000401093cf00550086164800100420004015c38b028200a6002820525ba011c00686612555005e2e3866103ce09ac8ec401181a6098a002c00d04ba000417383bf000a292c008801725160a944e981810bc2039c0144017801a001406a8661002200040c085e1002e01ac3f48f6e802f09740068661000a03540008011030217848778a4b056a07a413182cb1ae2032c16f8ee11f5a0a9407989d30392264a008c25d05920b7c1388c1f25d6000400881bb24aa09cc22c4011800a097400682e7077e0004525816502ae198406a800f84fe03e2002c00d04ba0b9c1df8caf000200ac0788005035a004c9488017001e0b2497582df04e2004401a802d006e055c006825d195e0b9c1df802b000a03c40d680132522005c00792eb05920b7c1388011000200d40168037007e1b9494c4035828207cc2b3942a805b03c40c58ff906d212840b681570cc201f404580c880230a84007c00d2522097417383bf056a00042f0800f04660b2c133811d002243bc86a84212175004600883ad21b1003e2f0800f00d600a41d680731eb500a61d690d4802f097400682b500020a9460f928b05be178401b82cb002d001612e800d056a00040f480350bc20014152928b006e005e00f802c800b0974173811b03d200d400085e1001a0ad4002866124fa005c01c938e802f0974173800d005600d400b80050cc2046c0788491150600a42b1932280530974173800d000a198411a802b006a005c08d80f109222a0c00080ec800b0974173811b03d200d40358e49001a0ad402780050002178401480c9007e0b3c01cc165001e0c0a014c25d05ce07a401a806b001a0efc9488028806b0034164825d05be307c97582e703d2078c15a800100724c7c17981710dca495492b864b006900e600682c90056097416f8271183e4bac173811b0922078c00082c10516150492881b30aaa0e2ca15865d006b0594066402b8056003412e82e7077e0ad4a1d805525ee0a9412f928b0cc200dc064807d064e4aa2015c00d04ba0b9c1df81e3056a000400e93a5006a00ac11983ad007a3b2201ac00d056a0baa015c1e30002170c01b833f1d110066163823904de47f2007c02b016d0036158800f00320c4c100821503fe00341ec822f05c6032c3ff403181b6044c07e40179dee0944000801f0062194c00b40318002096477b806b05ce078c61d85e1001a00c490887e91e563db433c8f5a8063)) (q (ReplayFast.packedGroup 3 0x416a800d055200240098003002e0b5400783ad110e030a007c0011472004c001800d149608cc44380d50cc229040078149012e466a001c013147e000c000800d1496167c05f81810bc207ac1e080fe8027005c16a80610216005a001c017002629044de82d500060b92009c00d002600042f08181148228fc51c834102924a448cb4013a52228e40008011148205241878a3f0682005c16a801301d600340788cd504f202a402b8015068612841b8802e802f001450a401586820632003c251000a001a008c005042a0ad40cf400b80320034002800100160094061801700220eb48684011801a006400080252522) (q (ReplayFast.packedGroup 1 0x2a002c009000a001c0df4001800a003400040098012003c00380051539000e08e80028003000400882a8801f046400140098226000e0028a150022) (ReplayFast.packedGroup 0 0x14000839f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31676 : (runProg 6 (evenMask 217) (s31676,get4 s31676 0) p31676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h63 h64 h68 h76 h80 h84 h88 h100 h103 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u76 (R u68 Z175 68) 76) 84)
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31676 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4002 u72 72),(R Z7504 u88 88),(R u1 Z3 1)⟩,⟨Z1323,(R Z4844 u72 72),Z7838,Z1323⟩,⟨Z2170,Z5633,Z2170,Z2170⟩,⟨(R Z2866 u64 64),Z6622,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z406,Z4231,(R Z7617 u64 64),Z406⟩,⟨(R u93 Z1494 93),Z5118,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2306 45),(R (R Z5806 u63 63) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6973 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z722,Z4472,Z7692,Z722⟩,⟨Z1735,(R (R Z5246 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u49 Z2490 49),Z6180,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3528,Z7091,Z3528,Z3528⟩⟩,⟨⟨Z1102,(R (R Z4707 u63 63) u127 127),(R Z7767 u64 64),Z1102⟩,⟨Z1971,(R (R Z5480 u63 63) u127 127),Z1971,Z1971⟩,⟨(R u84 Z2661 84),(R Z6474 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3712,(R Z7229 u88 88),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4030 u72 72),Z7536,(R u1 Z102 1)⟩,⟨Z1364,(R (R Z4864 u72 72) u100 100),Z1364,Z1364⟩,⟨Z2197,(R Z5668 u100 100),Z2197,Z2197⟩,⟨(R Z2892 u88 88),Z6660,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u76 Z497 76),Z4336,(R Z7643 u88 88),(R u76 Z497 76)⟩,⟨(R u29 Z1510 29),(R Z5155 u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2328 109),Z5855,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3208,Z6994,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z792 16),Z4534,Z7710,(R u16 Z792 16)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5283,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2521 113),Z6256,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3572,(R (R Z7117 u64 64) u88 88),Z3572,Z3572⟩⟩,⟨⟨(R Z1147 u88 88),(R Z4763 u72 72),Z7783,(R Z1147 u88 88)⟩,⟨Z2031,(R Z5532 u100 100),Z2031,Z2031⟩,⟨Z2759,Z6516,Z2759,Z2759⟩,⟨Z3761,Z7262,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z267,Z4138,Z7559,Z267⟩,⟨Z1413,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1413,Z1413⟩,⟨Z2231,(R Z5717 u103 103),Z2231,Z2231⟩,⟨Z2989,(R Z6708 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z548 76),(R Z4382 u100 100),(R (R Z7659 u64 64) u88 88),(R u76 Z548 76)⟩,⟨(R u29 Z1564 29),Z5178,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z6066,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3335,Z7012,Z3335,Z3335⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4588 u63 63) u100 100) u127 127),(R Z7732 u64 64),(R Z907 u20 20)⟩,⟨(R Z1841 u4 4),(R (R Z5309 u63 63) u127 127),(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨(R u113 Z2554 113),Z6386,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3619,Z7138,Z3619,Z3619⟩⟩,⟨⟨(R Z1199 u88 88),(R Z4800 u72 72),Z7801,(R Z1199 u88 88)⟩,⟨Z2047,(R (R (R Z5565 u63 63) u103 103) u127 127),Z2047,Z2047⟩,⟨Z2783,Z6554,Z2783,Z2783⟩,⟨Z3827,(R Z7334 u88 88),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z340,Z4194,Z7589,Z340⟩,⟨(R u29 Z1470 29),(R (R Z5072 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2254 60),(R (R Z5752 u63 63) u127 127),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6931 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z618,Z4435,(R Z7675 u88 88),Z618⟩,⟨(R Z1654 u88 88),(R (R Z5221 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2435,(R Z6122 u88 88),Z2435,Z2435⟩,⟨Z3463,Z7032,Z3463,Z3463⟩⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z4648 u63 63) u103 103) u127 127),Z7748,(R u84 Z1019 84)⟩,⟨Z1947,Z5443,Z1947,Z1947⟩,⟨(R u113 Z2602 113),Z6430,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3671,Z7158,Z3671,Z3671⟩⟩,⟨⟨Z1254,(R (R (R Z4825 u63 63) u72 72) u127 127),Z7819,Z1254⟩,⟨(R u109 Z2122 109),Z5599,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6586,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,⟨Z3877,Z7367,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4010 u72 72) u100 100),(R Z7510 u88 88),(R u65 Z30 65)⟩,⟨Z1342,(R Z4850 u72 72),Z7844,Z1342⟩,⟨Z2177,Z5645,Z2177,Z2177⟩,⟨Z2871,Z6629,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z441 65),Z4247,(R Z7629 u64 64),(R u65 Z441 65)⟩,⟨(R u93 Z1498 93),Z5133,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6977 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z750,(R (R Z4512 u63 63) u127 127),Z7697,Z750⟩,⟨(R Z1759 u100 100),Z5259,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2508 113),Z6192,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3534,Z7099,Z3534,Z3534⟩⟩,⟨⟨Z1111,(R (R Z4730 u63 63) u127 127),Z7771,Z1111⟩,⟨Z1975,(R (R Z5498 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u113 Z2708 113),(R Z6486 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3718,(R Z7235 u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z218,(R Z4035 u72 72),Z7540,Z218⟩,⟨Z1380,(R Z4871 u72 72),Z1380,Z1380⟩,⟨Z2207,(R (R Z5679 u63 63) u127 127),Z2207,Z2207⟩,⟨(R u113 Z2933 113),(R Z6672 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,Z4352,(R Z7647 u88 88),Z512⟩,⟨(R u93 Z1530 93),Z5159,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),(R (R Z5865 u63 63) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3306,Z6999,Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4540,Z7715,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5288 u103 103),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u49 Z2525 49),(R Z6292 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3581,Z7122,Z3581,Z3581⟩⟩,⟨⟨Z1158,(R Z4770 u72 72),Z7787,Z1158⟩,⟨Z2035,Z5537,Z2035,Z2035⟩,⟨Z2770,(R Z6530 u64 64),Z2770,Z2770⟩,⟨Z3774,Z7275,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z282,Z4154,(R Z7566 u64 64),Z282⟩,⟨(R u60 Z1426 60),(R Z4899 u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2237,(R Z5727 u103 103),Z2237,Z2237⟩,⟨(R Z2993 u124 124),(R Z6889 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z564 u67 67),(R Z4390 u103 103),(R Z7663 u88 88),(R Z564 u67 67)⟩,⟨(R u93 Z1581 93),Z5188,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2364 109),Z6076,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3363,Z7017,Z3363,Z3363⟩⟩,⟨⟨Z927,Z4606,Z7736,Z927⟩,⟨(R u109 Z1917 109),(R Z5423 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2558 113),(R Z6402 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3635,(R Z7144 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z1205,(R Z4804 u72 72),Z7805,Z1205⟩,⟨Z2053,Z5572,Z2053,Z2053⟩,⟨Z2787,Z6563,Z2787,Z2787⟩,⟨Z3858,(R Z7341 u88 88),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u103 103),Z4200,Z7598,(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1477 29),Z5093,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2269,(R (R Z5764 u100 100) u103 103),Z2269,Z2269⟩,⟨(R u60 Z3054 60),Z6952,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4444,(R Z7680 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5228,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2467,Z6136,Z2467,Z2467⟩,⟨Z3489,(R Z7041 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z4666,Z7752,(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1951,(R Z5454 u100 100),Z1951,Z1951⟩,⟨(R u113 Z2612 113),(R Z6448 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3677,Z7165,Z3677,Z3677⟩⟩,⟨⟨(R u93 Z1281 93),(R Z4829 u72 72),Z7823,(R u93 Z1281 93)⟩,⟨Z2145,Z5606,Z2145,Z2145⟩,⟨Z2841,(R Z6600 u64 64),Z2841,Z2841⟩,⟨(R Z3978 u72 72),Z7375,(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4019 u72 72) u103 103),Z7522,(R u1 Z41 1)⟩,⟨Z1353,(R Z4855 u72 72),(R Z7848 u64 64),Z1353⟩,⟨Z2182,(R (R Z5652 u63 63) u127 127),Z2182,Z2182⟩,⟨Z2878,Z6636,Z2878,Z2878⟩⟩,⟨⟨Z478,Z4314,(R Z7635 u88 88),Z478⟩,⟨(R u29 Z1502 29),(R Z5140 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3181 u64 64),Z6984,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4520,Z7702,(R Z774 u80 80)⟩,⟨(R Z1763 u66 66),Z5264,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u113 Z2512 113),Z6208,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3545,(R Z7106 u64 64),Z3545,Z3545⟩⟩,⟨⟨Z1119,(R Z4753 u72 72),(R Z7775 u64 64),Z1119⟩,⟨Z1987,(R (R Z5505 u63 63) u127 127),Z1987,Z1987⟩,⟨Z2734,(R (R Z6491 u64 64) u88 88),Z2734,Z2734⟩,⟨Z3733,Z7245,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4044 u72 72),Z7544,(R u65 Z232 65)⟩,⟨Z1401,(R (R Z4876 u72 72) u103 103),Z1401,Z1401⟩,⟨Z2212,Z5700,Z2212,Z2212⟩,⟨Z2946,(R Z6688 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z534 u12 12),Z4363,(R (R Z7651 u64 64) u88 88),(R Z534 u12 12)⟩,⟨(R u93 Z1534 93),(R (R Z5164 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),Z6030,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7003,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4551 u63 63) u127 127),Z7721,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1823,Z5293,Z1823,Z1823⟩,⟨(R u49 Z2530 49),Z6362,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3594,(R Z7127 u64 64),Z3594,Z3594⟩⟩,⟨⟨Z1172,(R Z4775 u72 72),(R Z7793 u64 64),Z1172⟩,⟨Z2039,(R Z5547 u100 100),Z2039,Z2039⟩,⟨Z2774,Z6538,Z2774,Z2774⟩,⟨Z3811,Z7311,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4168,(R Z7570 u88 88),(R (R Z295 u66 66) u72 72)⟩,⟨(R u76 Z1442 76),Z5059,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2242,Z5736,Z2242,Z2242⟩,⟨(R Z2998 u124 124),Z6894,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4416,(R Z7667 u88 88),(R u76 (R u68 Z599 68) 76)⟩,⟨(R u93 Z1593 93),Z5209,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2384 45),Z6086,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3413,(R Z7021 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z958 u20 20),Z4615,(R Z7740 u64 64),(R Z958 u20 20)⟩,⟨Z1930,(R (R Z5430 u63 63) u127 127),Z1930,Z1930⟩,⟨(R u49 Z2578 49),Z6412,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3642,Z7148,Z3642,Z3642⟩⟩,⟨⟨Z1215,(R Z4811 u72 72),Z7810,Z1215⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5580 u63 63) u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2797,Z6570,Z2797,Z2797⟩,⟨Z3863,Z7351,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z356,Z4210,Z7605,Z356⟩,⟨(R u93 Z1486 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R (R Z5778 u63 63) u100 100) u127 127),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u60 Z3061 60),Z6961,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z671,Z4456,(R (R Z7684 u64 64) u88 88),Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5233,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2475,Z6148,Z2475,Z2475⟩,⟨Z3496,Z7057,Z3496,Z3496⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4672 u63 63) u127 127),Z7757,(R u29 Z1057 29)⟩,⟨Z1960,(R (R Z5463 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u113 Z2616 113),(R Z6458 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3686,(R Z7169 u64 64),Z3686,Z3686⟩⟩,⟨⟨(R u93 Z1293 93),(R Z4834 u72 72),Z7828,(R u93 Z1293 93)⟩,⟨Z2154,(R Z5615 u100 100),Z2154,Z2154⟩,⟨Z2847,Z6608,Z2847,Z2847⟩,⟨(R Z3990 u72 72),(R Z7387 u64 64),(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4024 u72 72),Z7531,(R u1 Z45 1)⟩,⟨Z1357,(R (R (R Z4860 u72 72) u100 100) u103 103),(R Z7852 u64 64),Z1357⟩,⟨Z2186,Z5658,Z2186,Z2186⟩,⟨(R Z2888 u88 88),(R Z6652 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u76 Z486 76),Z4327,(R Z7639 u88 88),(R u76 Z486 76)⟩,⟨(R u29 Z1506 29),Z5144,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),(R (R Z5846 u63 63) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3197,Z6989,Z3197,Z3197⟩⟩,⟨⟨(R u16 Z785 16),Z4527,Z7706,(R u16 Z785 16)⟩,⟨Z1774,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1774,Z1774⟩,⟨(R u113 Z2516 113),Z6228,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,(R Z7110 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R Z1142 u88 88),(R (R Z4758 u72 72) u100 100),Z7779,(R Z1142 u88 88)⟩,⟨Z1999,Z5521,Z1999,Z1999⟩,⟨Z2750,Z6502,Z2750,Z2750⟩,⟨Z3739,Z7251,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z247,Z4124,Z7549,Z247⟩,⟨Z1408,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z1408,Z1408⟩,⟨Z2224,(R Z5710 u100 100),Z2224,Z2224⟩,⟨(R u60 Z2961 60),Z6701,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4368 u63 63) u127 127),(R Z7655 u88 88),(R u76 Z541 76)⟩,⟨Z1553,Z5172,Z1553,Z1553⟩,⟨(R u109 Z2356 109),Z6052,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3325,(R Z7008 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z901,(R Z4576 u100 100),Z7728,Z901⟩,⟨Z1830,(R (R Z5302 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u113 Z2550 113),Z6376,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3615,Z7131,Z3615,Z3615⟩⟩,⟨⟨(R Z1195 u88 88),(R Z4780 u72 72),Z7797,(R Z1195 u88 88)⟩,⟨Z2043,(R Z5560 u103 103),Z2043,Z2043⟩,⟨Z2778,Z6546,Z2778,Z2778⟩,⟨Z3821,(R Z7320 u88 88),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z308,Z4184,Z7579,Z308⟩,⟨(R u76 Z1451 76),(R Z5065 u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2247,(R (R Z5742 u63 63) u127 127),Z2247,Z2247⟩,⟨Z3041,(R Z6900 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),Z4426,(R Z7671 u88 88),(R u76 (R u68 Z606 68) 76)⟩,⟨(R u16 Z1623 16),Z5216,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2397 45),(R Z6100 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3456,Z7027,Z3456,Z3456⟩⟩,⟨⟨(R u84 Z969 84),(R Z4635 u103 103),Z7744,(R u84 Z969 84)⟩,⟨Z1940,Z5438,Z1940,Z1940⟩,⟨(R u49 Z2588 49),Z6420,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3652,Z7153,Z3652,Z3652⟩⟩,⟨⟨(R Z1223 u20 20),(R Z4819 u72 72),Z7815,(R Z1223 u20 20)⟩,⟨(R u109 Z2110 109),Z5592,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2820,Z6578,Z2820,Z2820⟩,⟨Z3873,Z7360,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u16 Z367 16),Z4219,Z7612,(R u16 Z367 16)⟩,⟨(R u93 Z1490 93),Z5110,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),(R Z5789 u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3068 60),Z6966,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4466 u63 63) u127 127),Z7688,(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5239 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2484 u80 80),Z6156,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3503,Z7066,Z3503,Z3503⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4692 u63 63) u127 127),Z7761,(R u93 Z1088 93)⟩,⟨Z1965,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1965,Z1965⟩,⟨(R u60 Z2633 60),(R Z6466 u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3691,(R Z7203 u88 88),Z3691,Z3691⟩⟩,⟨⟨Z1309,(R (R Z4839 u72 72) u100 100),(R Z7832 u64 64),Z1309⟩,⟨Z2159,(R (R Z5624 u63 63) u127 127),Z2159,Z2159⟩,⟨Z2856,Z6614,Z2856,Z2856⟩,⟨(R Z3996 u72 72),Z7493,(R Z3996 u72 72),(R Z3996 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4006 u72 72),(R Z7505 u88 88),(R u1 Z18 1)⟩,⟨Z1327,(R Z4847 u72 72),Z7840,Z1327⟩,⟨Z2171,(R (R Z5637 u63 63) u127 127),Z2171,Z2171⟩,⟨Z2867,Z6624,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z408 1),Z4234,Z7625,(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),Z5122,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2312 45),(R (R Z5810 u63 63) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6974 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z724,Z4500,Z7694,Z724⟩,⟨Z1736,Z5247,Z1736,Z1736⟩,⟨(R u49 Z2505 49),Z6184,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3530,(R Z7094 u64 64),Z3530,Z3530⟩⟩,⟨⟨Z1107,(R (R Z4708 u63 63) u127 127),(R Z7768 u64 64),Z1107⟩,⟨Z1972,(R Z5483 u103 103),Z1972,Z1972⟩,⟨(R u84 Z2667 84),(R Z6478 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3713,(R Z7230 u88 88),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4031 u72 72),Z7537,(R u1 Z103 1)⟩,⟨Z1368,(R (R (R (R Z4867 u63 63) u72 72) u100 100) u127 127),Z1368,Z1368⟩,⟨Z2198,(R Z5670 u100 100),Z2198,Z2198⟩,⟨(R u113 Z2921 113),Z6662,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4338 u103 103),(R Z7644 u88 88),(R u76 Z498 76)⟩,⟨(R u93 Z1527 93),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,(R (R Z5856 u63 63) u127 127),Z2329,Z2329⟩,⟨Z3209,Z6995,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z793 16),Z4535,(R Z7711 u64 64),(R u16 Z793 16)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R Z5284 u63 63) u127 127),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2522,Z6260,Z2522,Z2522⟩,⟨Z3574,Z7118,Z3574,Z3574⟩⟩,⟨⟨Z1148,(R Z4766 u72 72),Z7784,Z1148⟩,⟨Z2032,(R Z5534 u103 103),Z2032,Z2032⟩,⟨Z2762,Z6520,Z2762,Z2762⟩,⟨Z3762,Z7266,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z269,Z4140,(R Z7560 u64 64),Z269⟩,⟨Z1414,(R Z4894 u72 72),Z1414,Z1414⟩,⟨Z2232,Z5720,Z2232,Z2232⟩,⟨Z2990,(R Z6712 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z550,(R Z4384 u100 100),(R Z7660 u88 88),Z550⟩,⟨(R u29 Z1565 29),(R (R Z5182 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2361 109),Z6068,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3337,Z7013,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z920 84),(R Z4591 u103 103),Z7733,(R u84 Z920 84)⟩,⟨Z1871,(R (R Z5312 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u113 Z2555 113),Z6392,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3620,Z7139,Z3620,Z3620⟩⟩,⟨⟨Z1200,(R Z4801 u72 72),(R Z7802 u64 64),Z1200⟩,⟨Z2048,Z5567,Z2048,Z2048⟩,⟨Z2784,Z6556,Z2784,Z2784⟩,⟨Z3829,(R Z7335 u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u72 72),Z4195,Z7590,(R (R Z347 u67 67) u72 72)⟩,⟨(R u29 Z1471 29),Z5088,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2256 60),(R (R Z5753 u100 100) u103 103),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3049 u124 124),Z6948,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4438 u103 103),(R Z7676 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1655 u80 80),Z5224,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u16 Z2453 16),Z6130,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3464,Z7034,Z3464,Z3464⟩⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),Z4655,Z7749,(R u84 (R u68 Z1023 68) 84)⟩,⟨Z1948,Z5447,Z1948,Z1948⟩,⟨(R u113 Z2603 113),Z6434,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3672,Z7159,Z3672,Z3672⟩⟩,⟨⟨(R u29 Z1255 29),(R Z4826 u72 72),Z7820,(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),(R Z5600 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6588,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,⟨Z3878,Z7370,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4012 u72 72) u100 100),(R (R Z7511 u64 64) u88 88),(R u65 Z31 65)⟩,⟨Z1343,(R (R Z4851 u72 72) u103 103),(R Z7845 u64 64),Z1343⟩,⟨Z2178,(R (R Z5646 u63 63) u127 127),Z2178,Z2178⟩,⟨Z2872,Z6630,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4250 u63 63) u127 127),(R Z7632 u64 64),(R u65 Z447 65)⟩,⟨(R u93 Z1499 93),(R (R Z5137 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3158,(R Z6979 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z771 u80 80),(R Z4516 u100 100),Z7698,(R Z771 u80 80)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z5260 u103 103),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R u113 Z2509 113),Z6196,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3536,Z7100,Z3536,Z3536⟩⟩,⟨⟨Z1114,(R (R Z4731 u63 63) u127 127),Z7772,Z1114⟩,⟨Z1976,Z5499,Z1976,Z1976⟩,⟨(R u113 Z2713 113),(R Z6488 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3719,(R (R Z7237 u64 64) u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4036 u72 72),Z7541,(R u65 Z221 65)⟩,⟨Z1383,(R Z4872 u72 72),Z1383,Z1383⟩,⟨Z2209,(R Z5683 u103 103),Z2209,Z2209⟩,⟨(R u113 Z2934 113),Z6674,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z530,Z4354,(R Z7648 u88 88),Z530⟩,⟨(R u93 Z1531 93),Z5160,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),(R (R Z5868 u63 63) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3310,(R Z7000 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4546,Z7716,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1819,(R Z5290 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2526 49),Z6350,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3585,Z7124,Z3585,Z3585⟩⟩,⟨⟨Z1167,(R Z4771 u72 72),Z7788,Z1167⟩,⟨Z2036,Z5538,Z2036,Z2036⟩,⟨Z2771,(R Z6532 u64 64),Z2771,Z2771⟩,⟨Z3793,Z7285,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z283,Z4156,(R Z7567 u88 88),Z283⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R (R Z4900 u63 63) u72 72) u127 127),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2238,(R Z5730 u103 103),Z2238,Z2238⟩,⟨(R Z2994 u124 124),Z6891,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4392 u103 103),(R Z7664 u88 88),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u93 Z1582 93),(R (R Z5189 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2365 109),Z6078,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3375,Z7018,Z3375,Z3375⟩⟩,⟨⟨(R Z934 u66 66),Z4607,Z7737,(R Z934 u66 66)⟩,⟨(R Z1920 u103 103),Z5424,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2574,(R Z6404 u88 88),Z2574,Z2574⟩,⟨Z3637,Z7145,Z3637,Z3637⟩⟩,⟨⟨Z1209,(R Z4806 u72 72),Z7806,Z1209⟩,⟨Z2070,Z5573,Z2070,Z2070⟩,⟨Z2790,Z6564,Z2790,Z2790⟩,⟨Z3859,Z7344,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R (R Z351 u67 67) u72 72) u103 103),Z4202,Z7599,(R (R (R Z351 u67 67) u72 72) u103 103)⟩,⟨(R u29 Z1483 29),Z5096,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u76 Z2272 76),(R (R Z5766 u100 100) u103 103),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u60 Z3055 60),Z6954,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4450,(R (R Z7681 u64 64) u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5229,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2469,Z6138,Z2469,Z2469⟩,⟨Z3491,Z7050,Z3491,Z3491⟩⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),Z4667,(R Z7753 u64 64),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1953,Z5457,Z1953,Z1953⟩,⟨(R u113 Z2613 113),(R Z6452 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3680,(R Z7166 u64 64),Z3680,Z3680⟩⟩,⟨⟨(R u93 Z1286 93),(R (R Z4830 u72 72) u103 103),Z7824,(R u93 Z1286 93)⟩,⟨Z2150,(R (R Z5607 u63 63) u127 127),Z2150,Z2150⟩,⟨Z2843,Z6602,Z2843,Z2843⟩,⟨(R Z3980 u72 72),Z7377,(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4020 u72 72) u103 103),Z7523,(R u1 Z42 1)⟩,⟨Z1354,(R Z4857 u72 72),Z7849,Z1354⟩,⟨Z2183,(R Z5653 u100 100),Z2183,Z2183⟩,⟨Z2880,Z6640,Z2880,Z2880⟩⟩,⟨⟨(R Z481 u12 12),Z4316,(R Z7636 u88 88),(R Z481 u12 12)⟩,⟨(R u29 Z1503 29),Z5141,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3182 u64 64),Z6985,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4522 u103 103),Z7703,(R u16 Z779 16)⟩,⟨Z1765,Z5266,Z1765,Z1765⟩,⟨(R u113 Z2513 113),Z6210,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3546,(R Z7107 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z1120,(R Z4754 u72 72),Z7776,Z1120⟩,⟨Z1990,(R (R Z5508 u63 63) u127 127),Z1990,Z1990⟩,⟨Z2743,(R (R Z6492 u64 64) u88 88),Z2743,Z2743⟩,⟨Z3735,Z7248,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z4046 u63 63) u72 72) u127 127),(R Z7545 u64 64),(R u65 Z233 65)⟩,⟨Z1404,(R (R Z4878 u72 72) u103 103),Z1404,Z1404⟩,⟨Z2217,(R (R Z5701 u63 63) u127 127),Z2217,Z2217⟩,⟨(R u60 Z2950 60),Z6692,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4364,(R Z7652 u88 88),(R Z536 u12 12)⟩,⟨(R u93 Z1535 93),(R Z5167 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),Z6034,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3314 u127 127),Z7004,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4552 u63 63) u127 127),(R Z7722 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1824,Z5296,Z1824,Z1824⟩,⟨(R u49 Z2531 49),Z6366,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3595,Z7128,Z3595,Z3595⟩⟩,⟨⟨Z1173,(R (R Z4776 u72 72) u103 103),Z7794,Z1173⟩,⟨Z2040,(R Z5549 u100 100),Z2040,Z2040⟩,⟨Z2775,Z6540,Z2775,Z2775⟩,⟨Z3813,Z7312,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4172,(R Z7571 u88 88),(R (R Z296 u66 66) u72 72)⟩,⟨(R u76 Z1445 76),Z5062,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2243,(R (R Z5737 u63 63) u127 127),Z2243,Z2243⟩,⟨Z2999,Z6895,Z2999,Z2999⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),(R (R Z4418 u63 63) u127 127),(R Z7668 u88 88),(R u76 (R u68 Z600 68) 76)⟩,⟨(R Z1604 u127 127),Z5211,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2386 45),Z6090,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3417,Z7024,Z3417,Z3417⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4619 u63 63) u127 127),Z7741,(R Z959 u20 20)⟩,⟨Z1931,Z5432,Z1931,Z1931⟩,⟨(R u49 Z2579 49),Z6414,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3647,Z7150,Z3647,Z3647⟩⟩,⟨⟨Z1216,(R (R (R Z4812 u63 63) u72 72) u127 127),(R Z7811 u64 64),Z1216⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R Z5583 u63 63) u127 127),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2806,Z6572,Z2806,Z2806⟩,⟨Z3864,Z7353,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u16 Z361 16),Z4211,Z7606,(R u16 Z361 16)⟩,⟨(R u93 Z1487 93),Z5104,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2297 45),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3062 60),Z6962,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4462,(R Z7685 u88 88),(R u16 Z682 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5234 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2478,Z6150,Z2478,Z2478⟩,⟨Z3498,Z7059,Z3498,Z3498⟩⟩,⟨⟨(R u93 Z1070 93),Z4676,(R Z7758 u64 64),(R u93 Z1070 93)⟩,⟨Z1962,(R Z5464 u100 100),Z1962,Z1962⟩,⟨(R u113 Z2617 113),(R Z6460 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3688,Z7170,Z3688,Z3688⟩⟩,⟨⟨(R u93 Z1299 93),(R Z4836 u72 72),(R Z7829 u64 64),(R u93 Z1299 93)⟩,⟨Z2156,(R (R (R Z5616 u63 63) u100 100) u127 127),Z2156,Z2156⟩,⟨Z2850,Z6610,Z2850,Z2850⟩,⟨(R Z3991 u72 72),Z7390,(R Z3991 u72 72),(R Z3991 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4027 u72 72),Z7532,(R u1 Z99 1)⟩,⟨Z1358,(R (R Z4861 u72 72) u100 100),Z1358,Z1358⟩,⟨Z2187,Z5661,Z2187,Z2187⟩,⟨(R Z2889 u88 88),Z6654,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u76 Z488 76),Z4328,(R Z7640 u88 88),(R u76 Z488 76)⟩,⟨(R u29 Z1507 29),Z5146,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),Z5848,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3199,Z6990,Z3199,Z3199⟩⟩,⟨⟨(R u16 Z786 16),Z4528,Z7707,(R u16 Z786 16)⟩,⟨Z1788,Z5279,Z1788,Z1788⟩,⟨(R u113 Z2517 113),(R Z6230 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3566,(R Z7111 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R Z1143 u88 88),(R Z4759 u72 72),Z7780,(R Z1143 u88 88)⟩,⟨Z2001,(R Z5522 u100 100),Z2001,Z2001⟩,⟨Z2754,Z6504,Z2754,Z2754⟩,⟨Z3756,Z7257,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z261,Z4132,Z7550,Z261⟩,⟨Z1409,(R Z4884 u72 72),Z1409,Z1409⟩,⟨Z2225,(R Z5711 u100 100),Z2225,Z2225⟩,⟨(R u60 Z2962 60),Z6703,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 Z542 76),Z4370,(R Z7656 u88 88),(R u76 Z542 76)⟩,⟨(R u29 Z1554 29),Z5174,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),(R Z6054 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,Z7009,Z3328,Z3328⟩⟩,⟨⟨(R Z904 u20 20),(R Z4583 u100 100),(R Z7729 u64 64),(R Z904 u20 20)⟩,⟨Z1832,Z5305,Z1832,Z1832⟩,⟨(R u113 Z2551 113),Z6378,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3616,Z7134,Z3616,Z3616⟩⟩,⟨⟨(R Z1196 u88 88),(R Z4782 u72 72),Z7798,(R Z1196 u88 88)⟩,⟨Z2044,(R Z5561 u103 103),Z2044,Z2044⟩,⟨Z2780,Z6548,Z2780,Z2780⟩,⟨Z3823,Z7325,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z309,(R (R Z4186 u63 63) u127 127),Z7580,Z309⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5066,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u60 Z2248 60),Z5745,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3045,(R Z6916 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z607 76),Z4427,(R (R Z7672 u64 64) u88 88),(R u76 Z607 76)⟩,⟨(R Z1628 u64 64),Z5217,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2409 109),Z6114,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3458,Z7028,Z3458,Z3458⟩⟩,⟨⟨(R u84 Z971 84),(R Z4636 u103 103),Z7745,(R u84 Z971 84)⟩,⟨Z1943,Z5439,Z1943,Z1943⟩,⟨(R u49 Z2589 49),Z6424,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3653,Z7154,Z3653,Z3653⟩⟩,⟨⟨(R Z1224 u20 20),(R Z4821 u72 72),(R Z7816 u64 64),(R Z1224 u20 20)⟩,⟨(R u109 Z2115 109),Z5593,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6580,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,⟨Z3874,Z7362,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u16 Z368 16),Z4220,Z7613,(R u16 Z368 16)⟩,⟨(R u93 Z1491 93),Z5111,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2302 45),(R Z5790 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3072 60),(R Z6970 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4467 u63 63) u127 127),Z7689,(R Z719 u80 80)⟩,⟨Z1723,Z5240,Z1723,Z1723⟩,⟨(R Z2485 u80 80),Z6164,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3505,(R Z7067 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z1095,Z4702,(R Z7762 u64 64),Z1095⟩,⟨Z1966,(R Z5473 u103 103),Z1966,Z1966⟩,⟨(R u60 Z2636 60),(R Z6468 u88 88),(R u60 Z2636 60),(R u60 Z2636 60)⟩,⟨Z3707,Z7207,Z3707,Z3707⟩⟩,⟨⟨Z1317,(R Z4840 u72 72),Z7833,Z1317⟩,⟨Z2160,(R Z5625 u103 103),Z2160,Z2160⟩,⟨Z2859,Z6615,Z2859,Z2859⟩,⟨(R Z3998 u72 72),(R Z7501 u88 88),(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z4007 u72 72),(R Z7506 u88 88),(R u65 Z28 65)⟩,⟨Z1329,(R (R (R Z4848 u63 63) u72 72) u127 127),(R Z7841 u64 64),Z1329⟩,⟨Z2172,Z5638,Z2172,Z2172⟩,⟨Z2868,(R Z6625 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z434 65),Z4236,(R Z7626 u64 64),(R u65 Z434 65)⟩,⟨(R u93 Z1496 93),Z5125,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),(R (R Z5813 u63 63) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6975 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4510 u63 63) u127 127),Z7695,(R u16 Z729 16)⟩,⟨Z1737,Z5253,Z1737,Z1737⟩,⟨(R u113 Z2506 113),(R Z6186 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3531,(R Z7095 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z1108,Z4714,Z7769,Z1108⟩,⟨Z1973,(R (R Z5493 u63 63) u127 127),Z1973,Z1973⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z6482 u88 88),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,⟨Z3715,(R Z7231 u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4032 u72 72),(R Z7538 u64 64),(R u1 Z104 1)⟩,⟨Z1369,(R (R Z4868 u72 72) u103 103),Z1369,Z1369⟩,⟨Z2199,(R (R (R Z5671 u63 63) u100 100) u127 127),Z2199,Z2199⟩,⟨(R u113 Z2927 113),Z6664,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4340 u103 103),(R Z7645 u88 88),(R u76 Z501 76)⟩,⟨(R u93 Z1528 93),(R Z5157 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),(R (R Z5859 u63 63) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3304,Z6996,Z3304,Z3304⟩⟩,⟨⟨(R u16 Z797 16),Z4536,Z7712,(R u16 Z797 16)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5286 u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u49 Z2523 49),Z6272,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3575,Z7120,Z3575,Z3575⟩⟩,⟨⟨Z1154,(R (R (R Z4767 u63 63) u72 72) u127 127),Z7785,Z1154⟩,⟨Z2033,Z5535,Z2033,Z2033⟩,⟨Z2763,Z6524,Z2763,Z2763⟩,⟨Z3763,Z7270,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z270,Z4146,(R Z7563 u64 64),Z270⟩,⟨(R u60 Z1417 60),(R Z4896 u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2235,(R (R Z5724 u63 63) u127 127),Z2235,Z2235⟩,⟨Z2991,Z6887,Z2991,Z2991⟩⟩,⟨⟨Z551,Z4386,(R Z7661 u88 88),Z551⟩,⟨(R u29 Z1567 29),Z5185,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),Z6070,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3339,Z7014,Z3339,Z3339⟩⟩,⟨⟨(R u84 Z922 84),Z4595,Z7734,(R u84 Z922 84)⟩,⟨(R u45 Z1873 45),Z5419,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2556 113),(R Z6398 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3632,Z7142,Z3632,Z3632⟩⟩,⟨⟨Z1203,(R Z4802 u72 72),Z7803,Z1203⟩,⟨Z2049,Z5568,Z2049,Z2049⟩,⟨Z2785,Z6560,Z2785,Z2785⟩,⟨Z3830,(R Z7336 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u72 72) u103 103),Z4196,(R Z7596 u64 64),(R (R (R Z348 u67 67) u72 72) u103 103)⟩,⟨(R u29 Z1473 29),Z5091,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2259 60),(R Z5757 u100 100),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6950,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4439 u103 103),(R Z7678 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5226,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2456 u64 64),Z6131,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3472,(R Z7035 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z4656,Z7750,(R u84 (R u68 Z1025 68) 84)⟩,⟨Z1949,Z5449,Z1949,Z1949⟩,⟨(R u113 Z2604 113),Z6440,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3674,Z7160,Z3674,Z3674⟩⟩,⟨⟨(R u29 Z1260 29),(R Z4827 u72 72),Z7821,(R u29 Z1260 29)⟩,⟨Z2133,Z5601,Z2133,Z2133⟩,⟨(R (R Z2839 u103 103) u127 127),Z6592,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,⟨Z3879,Z7371,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z4015 u72 72),Z7514,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1351,(R Z4852 u72 72),Z7846,Z1351⟩,⟨Z2179,Z5648,Z2179,Z2179⟩,⟨Z2874,Z6631,Z2874,Z2874⟩⟩,⟨⟨Z455,(R (R Z4251 u63 63) u127 127),(R Z7633 u88 88),Z455⟩,⟨Z1500,(R Z5138 u100 100),Z1500,Z1500⟩,⟨(R u109 Z2317 109),(R Z5830 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3179 u64 64),(R (R Z6981 u64 64) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4518,Z7699,(R Z772 u80 80)⟩,⟨(R (R Z1761 u66 66) u100 100),Z5261,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R u113 Z2510 113),Z6198,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3542,Z7101,Z3542,Z3542⟩⟩,⟨⟨Z1116,(R (R Z4732 u63 63) u127 127),Z7773,Z1116⟩,⟨Z1983,Z5501,Z1983,Z1983⟩,⟨(R u113 Z2719 113),(R (R Z6489 u64 64) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3721,Z7239,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4042 u72 72),Z7542,(R u65 Z226 65)⟩,⟨Z1395,(R Z4874 u72 72),Z1395,Z1395⟩,⟨Z2210,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2210,Z2210⟩,⟨(R u113 Z2939 113),Z6676,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,Z4356,(R Z7649 u88 88),Z531⟩,⟨(R u93 Z1532 93),Z5161,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),(R (R Z5871 u63 63) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7001,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4547,(R Z7717 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1820,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1820,Z1820⟩,⟨(R u49 Z2528 49),(R Z6354 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3589,Z7125,Z3589,Z3589⟩⟩,⟨⟨Z1169,(R Z4773 u72 72),Z7789,Z1169⟩,⟨Z2037,(R (R Z5541 u63 63) u127 127),Z2037,Z2037⟩,⟨Z2772,Z6534,Z2772,Z2772⟩,⟨Z3794,Z7288,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z293,(R Z4160 u103 103),(R Z7568 u88 88),Z293⟩,⟨Z1440,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1440,Z1440⟩,⟨Z2239,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2239,Z2239⟩,⟨(R Z2995 u124 124),Z6892,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z594 76),Z4402,(R Z7665 u88 88),(R u76 Z594 76)⟩,⟨(R u93 Z1590 93),(R (R Z5192 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2382,Z6080,Z2382,Z2382⟩,⟨Z3376,Z7019,Z3376,Z3376⟩⟩,⟨⟨Z936,Z4608,Z7738,Z936⟩,⟨Z1924,Z5426,Z1924,Z1924⟩,⟨Z2575,Z6408,Z2575,Z2575⟩,⟨Z3639,Z7146,Z3639,Z3639⟩⟩,⟨⟨Z1210,(R Z4808 u72 72),Z7808,Z1210⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z5576 u63 63) u127 127),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2791,(R Z6566 u64 64),Z2791,Z2791⟩,⟨Z3860,Z7345,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u103 103),Z4203,Z7602,(R (R Z352 u67 67) u103 103)⟩,⟨(R u93 Z1484 93),Z5097,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u76 Z2275 76),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u60 Z3056 60),Z6956,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4451,(R Z7682 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5230,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2472,Z6140,Z2472,Z2472⟩,⟨Z3493,Z7055,Z3493,Z3493⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4668,Z7754,(R (R u84 Z1037 84) u88 88)⟩,⟨Z1954,Z5459,Z1954,Z1954⟩,⟨(R u113 Z2614 113),(R Z6454 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3682,Z7167,Z3682,Z3682⟩⟩,⟨⟨(R u93 Z1287 93),(R Z4831 u72 72),Z7825,(R u93 Z1287 93)⟩,⟨Z2151,(R Z5612 u100 100),Z2151,Z2151⟩,⟨Z2844,Z6604,Z2844,Z2844⟩,⟨(R Z3982 u72 72),Z7380,(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4022 u72 72),Z7524,(R u1 Z43 1)⟩,⟨Z1355,(R (R (R Z4858 u63 63) u72 72) u127 127),(R Z7850 u64 64),Z1355⟩,⟨Z2184,Z5654,Z2184,Z2184⟩,⟨Z2883,Z6644,Z2883,Z2883⟩⟩,⟨⟨(R Z483 u12 12),Z4318,(R Z7637 u88 88),(R Z483 u12 12)⟩,⟨(R u29 Z1504 29),Z5142,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3183,Z6986,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z780 16),(R Z4524 u103 103),(R Z7704 u64 64),(R u16 Z780 16)⟩,⟨Z1770,(R (R Z5267 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u113 Z2514 113),Z6212,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3547,(R Z7108 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z1121,(R Z4755 u72 72),Z7777,Z1121⟩,⟨Z1995,Z5516,Z1995,Z1995⟩,⟨Z2748,Z6496,Z2748,Z2748⟩,⟨Z3737,Z7249,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z4047 u63 63) u72 72) u127 127),Z7546,(R u65 Z239 65)⟩,⟨Z1406,(R (R Z4879 u72 72) u103 103),Z1406,Z1406⟩,⟨Z2220,(R (R Z5704 u63 63) u127 127),Z2220,Z2220⟩,⟨(R u60 Z2958 60),Z6696,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4366 u63 63) u127 127),(R Z7653 u88 88),(R Z537 u12 12)⟩,⟨(R u93 Z1536 93),(R Z5168 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2338 45),Z6046,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7006,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z883,(R Z4556 u100 100),Z7725,Z883⟩,⟨Z1826,(R (R Z5297 u63 63) u127 127),Z1826,Z1826⟩,⟨(R u49 Z2532 49),Z6368,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,Z7129,Z3613,Z3613⟩⟩,⟨⟨Z1186,(R Z4777 u72 72),(R Z7795 u64 64),Z1186⟩,⟨Z2041,(R (R (R Z5550 u63 63) u100 100) u127 127),Z2041,Z2041⟩,⟨Z2776,Z6542,Z2776,Z2776⟩,⟨Z3817,Z7313,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),Z4174,(R Z7576 u88 88),(R (R Z299 u66 66) u72 72)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z5063 u100 100),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2244,Z5738,Z2244,Z2244⟩,⟨(R u60 Z3002 60),Z6896,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4419 u63 63) u127 127),(R Z7669 u88 88),(R u76 Z601 76)⟩,⟨Z1606,Z5213,Z1606,Z1606⟩,⟨(R u45 Z2393 45),Z6096,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3427,Z7025,Z3427,Z3427⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4620 u63 63) u127 127),Z7742,(R Z960 u20 20)⟩,⟨Z1936,(R Z5433 u100 100),Z1936,Z1936⟩,⟨(R u49 Z2586 49),Z6416,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3649,(R Z7151 u64 64),Z3649,Z3649⟩⟩,⟨⟨Z1217,(R Z4815 u72 72),Z7812,Z1217⟩,⟨(R (R Z2082 u72 72) u100 100),(R (R Z5586 u63 63) u127 127),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2810,Z6574,Z2810,Z2810⟩,⟨Z3866,Z7355,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u16 Z362 16),Z4212,Z7607,(R u16 Z362 16)⟩,⟨(R u93 Z1488 93),(R Z5107 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2298 45),(R (R (R Z5785 u63 63) u100 100) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3066 60),Z6963,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z696,Z4463,(R (R Z7686 u64 64) u88 88),Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5236,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2482,Z6154,Z2482,Z2482⟩,⟨Z3500,Z7060,Z3500,Z3500⟩⟩,⟨⟨(R u93 Z1076 93),Z4680,Z7759,(R u93 Z1076 93)⟩,⟨Z1963,(R (R Z5465 u100 100) u103 103),Z1963,Z1963⟩,⟨Z2626,(R Z6462 u88 88),Z2626,Z2626⟩,⟨Z3689,(R Z7171 u64 64),Z3689,Z3689⟩⟩,⟨⟨Z1304,(R (R (R Z4837 u63 63) u72 72) u127 127),Z7830,Z1304⟩,⟨Z2157,Z5621,Z2157,Z2157⟩,⟨Z2852,Z6612,Z2852,Z2852⟩,⟨(R Z3992 u72 72),Z7395,(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4028 u72 72),Z7533,(R u1 Z100 1)⟩,⟨Z1359,(R (R Z4862 u72 72) u100 100),Z1359,Z1359⟩,⟨Z2188,(R (R Z5662 u63 63) u127 127),Z2188,Z2188⟩,⟨(R Z2890 u88 88),Z6656,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4332 u100 100),(R Z7641 u88 88),(R u76 Z489 76)⟩,⟨(R u29 Z1508 29),(R (R Z5147 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2325 109),(R (R Z5849 u63 63) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3205,Z6992,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z787 16),Z4530,Z7708,(R u16 Z787 16)⟩,⟨Z1789,Z5280,Z1789,Z1789⟩,⟨(R u113 Z2518 113),(R Z6232 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3568,(R Z7114 u88 88),Z3568,Z3568⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z4760 u72 72) u103 103),(R Z7781 u64 64),(R Z1144 u88 88)⟩,⟨Z2002,Z5527,Z2002,Z2002⟩,⟨Z2755,Z6508,Z2755,Z2755⟩,⟨Z3758,Z7258,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z262,Z4134,(R Z7551 u64 64),Z262⟩,⟨Z1410,(R Z4887 u72 72),Z1410,Z1410⟩,⟨Z2229,(R Z5712 u100 100),Z2229,Z2229⟩,⟨Z2965,Z6704,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z544 76),Z4374,(R Z7657 u88 88),(R u76 Z544 76)⟩,⟨(R u29 Z1555 29),Z5176,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),Z6058,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3331,Z7010,Z3331,Z3331⟩⟩,⟨⟨(R Z905 u20 20),(R (R (R Z4586 u63 63) u100 100) u127 127),Z7730,(R Z905 u20 20)⟩,⟨Z1835,(R (R Z5306 u63 63) u127 127),Z1835,Z1835⟩,⟨(R u113 Z2552 113),Z6380,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3617,Z7135,Z3617,Z3617⟩⟩,⟨⟨(R Z1197 u88 88),(R (R (R Z4783 u63 63) u72 72) u127 127),Z7799,(R Z1197 u88 88)⟩,⟨Z2045,(R Z5562 u103 103),Z2045,Z2045⟩,⟨Z2781,Z6550,Z2781,Z2781⟩,⟨Z3825,(R Z7331 u64 64),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z310,(R (R Z4187 u63 63) u127 127),Z7581,Z310⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5068,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u60 Z2250 60),(R (R Z5746 u63 63) u127 127),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6924,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u76 (R u68 Z611 68) 76),(R Z4430 u100 100),(R Z7673 u88 88),(R u76 (R u68 Z611 68) 76)⟩,⟨Z1639,Z5218,Z1639,Z1639⟩,⟨(R u109 Z2412 109),Z6118,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3460,Z7029,Z3460,Z3460⟩⟩,⟨⟨(R Z988 u67 67),(R Z4643 u103 103),Z7746,(R Z988 u67 67)⟩,⟨Z1945,Z5441,Z1945,Z1945⟩,⟨(R u49 Z2590 49),Z6426,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3654,Z7155,Z3654,Z3654⟩⟩,⟨⟨(R Z1226 u20 20),(R Z4822 u72 72),(R Z7817 u64 64),(R Z1226 u20 20)⟩,⟨(R u109 Z2116 109),(R (R Z5597 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2835 u127 127),Z6582,(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨Z3875,Z7363,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z369,Z4227,Z7614,Z369⟩,⟨(R u93 Z1492 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),(R Z5791 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6971 u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4468 u63 63) u127 127),Z7690,(R Z720 u80 80)⟩,⟨Z1725,Z5242,Z1725,Z1725⟩,⟨(R Z2486 u80 80),(R Z6166 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3506,(R Z7083 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z1096,Z4703,(R Z7765 u64 64),Z1096⟩,⟨Z1967,Z5474,Z1967,Z1967⟩,⟨(R u60 Z2645 60),(R Z6470 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3708,(R Z7227 u88 88),Z3708,Z3708⟩⟩,⟨⟨Z1321,(R (R Z4841 u72 72) u103 103),Z7835,Z1321⟩,⟨Z2161,(R Z5627 u103 103),Z2161,Z2161⟩,⟨(R Z2864 u64 64),Z6616,(R Z2864 u64 64),(R Z2864 u64 64)⟩,⟨(R Z3999 u72 72),(R Z7502 u88 88),(R Z3999 u72 72),(R Z3999 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z4008 u72 72),(R Z7509 u88 88),(R u65 Z29 65)⟩,⟨Z1330,(R (R Z4849 u72 72) u100 100),(R Z7842 u64 64),Z1330⟩,⟨Z2176,(R (R Z5642 u63 63) u127 127),Z2176,Z2176⟩,⟨Z2869,(R Z6628 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z440 65),Z4238,Z7627,(R u65 Z440 65)⟩,⟨(R u93 Z1497 93),(R (R Z5126 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),(R (R Z5816 u63 63) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6976 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4511 u63 63) u127 127),(R Z7696 u64 64),(R u16 Z732 16)⟩,⟨Z1755,(R (R Z5257 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R Z6188 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3533,Z7096,Z3533,Z3533⟩⟩,⟨⟨Z1110,(R (R Z4719 u63 63) u127 127),Z7770,Z1110⟩,⟨Z1974,Z5494,Z1974,Z1974⟩,⟨(R u49 Z2682 49),(R Z6484 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3716,(R Z7232 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4034 u72 72),Z7539,(R u1 Z195 1)⟩,⟨Z1370,(R Z4869 u72 72),Z1370,Z1370⟩,⟨Z2204,Z5675,Z2204,Z2204⟩,⟨(R u113 Z2928 113),Z6668,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z510 u66 66),Z4351,(R Z7646 u88 88),(R Z510 u66 66)⟩,⟨(R u93 Z1529 93),Z5158,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),(R (R Z5862 u63 63) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3305,Z6998,Z3305,Z3305⟩⟩,⟨⟨(R u16 (R Z803 u12 12) 16),Z4538,Z7713,(R u16 (R Z803 u12 12) 16)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5287 u103 103),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u49 Z2524 49),Z6284,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3579,Z7121,Z3579,Z3579⟩⟩,⟨⟨Z1155,(R Z4769 u72 72),(R Z7786 u64 64),Z1155⟩,⟨Z2034,Z5536,Z2034,Z2034⟩,⟨Z2768,Z6528,Z2768,Z2768⟩,⟨Z3773,Z7272,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z281,Z4148,(R Z7565 u64 64),Z281⟩,⟨(R u60 Z1420 60),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2236,(R Z5725 u103 103),Z2236,Z2236⟩,⟨Z2992,Z6888,Z2992,Z2992⟩⟩,⟨⟨Z557,Z4388,(R Z7662 u88 88),Z557⟩,⟨(R u93 Z1580 93),(R (R Z5186 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2363 109),Z6074,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3341,Z7016,Z3341,Z3341⟩⟩,⟨⟨(R u84 Z924 84),Z4603,Z7735,(R u84 Z924 84)⟩,⟨(R u109 Z1906 109),Z5420,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2557 113),(R Z6400 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3633,Z7143,Z3633,Z3633⟩⟩,⟨⟨Z1204,(R (R Z4803 u72 72) u100 100),Z7804,Z1204⟩,⟨Z2050,(R (R Z5571 u63 63) u127 127),Z2050,Z2050⟩,⟨Z2786,Z6561,Z2786,Z2786⟩,⟨Z3854,(R Z7340 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u72 72) u103 103),Z4198,Z7597,(R (R (R Z349 u67 67) u72 72) u103 103)⟩,⟨(R u29 Z1474 29),(R Z5092 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2264 u12 12),(R (R (R Z5760 u63 63) u100 100) u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3051 u127 127),Z6951,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4442,(R Z7679 u88 88),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5227 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2466,Z6134,Z2466,Z2466⟩,⟨Z3488,(R Z7036 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z4660,Z7751,(R u84 (R u68 Z1029 68) 84)⟩,⟨Z1950,(R (R Z5453 u63 63) u127 127),Z1950,Z1950⟩,⟨(R u113 Z2605 113),Z6444,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3675,Z7161,Z3675,Z3675⟩⟩,⟨⟨(R u29 Z1261 29),(R (R Z4828 u72 72) u100 100),(R Z7822 u64 64),(R u29 Z1261 29)⟩,⟨Z2136,Z5603,Z2136,Z2136⟩,⟨Z2840,Z6596,Z2840,Z2840⟩,⟨Z3881,Z7373,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4016 u72 72),Z7517,(R u1 Z40 1)⟩,⟨Z1352,(R Z4854 u72 72),(R Z7847 u64 64),Z1352⟩,⟨Z2180,(R (R Z5649 u63 63) u127 127),Z2180,Z2180⟩,⟨Z2877,Z6632,Z2877,Z2877⟩⟩,⟨⟨Z459,(R (R Z4252 u63 63) u127 127),(R Z7634 u88 88),Z459⟩,⟨(R u29 Z1501 29),Z5139,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3180 u64 64),Z6982,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4519,Z7700,(R Z773 u80 80)⟩,⟨(R (R Z1762 u66 66) u100 100),Z5263,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u113 Z2511 113),Z6200,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3543,Z7105,Z3543,Z3543⟩⟩,⟨⟨Z1118,(R Z4751 u72 72),Z7774,Z1118⟩,⟨Z1984,(R (R Z5502 u63 63) u127 127),Z1984,Z1984⟩,⟨Z2731,(R (R Z6490 u64 64) u88 88),Z2731,Z2731⟩,⟨Z3726,Z7241,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4043 u72 72),Z7543,(R u65 Z227 65)⟩,⟨Z1396,(R (R (R Z4875 u63 63) u72 72) u127 127),Z1396,Z1396⟩,⟨Z2211,(R (R Z5692 u63 63) u127 127),Z2211,Z2211⟩,⟨Z2942,Z6680,Z2942,Z2942⟩⟩,⟨⟨(R Z533 u12 12),Z4362,(R Z7650 u88 88),(R Z533 u12 12)⟩,⟨(R u93 Z1533 93),Z5163,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),Z5935,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7002,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4550 u63 63) u127 127),Z7720,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,Z5292,Z1821,Z1821⟩,⟨(R u49 Z2529 49),Z6360,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3591,Z7126,Z3591,Z3591⟩⟩,⟨⟨Z1171,(R (R Z4774 u72 72) u100 100),(R Z7790 u64 64),Z1171⟩,⟨Z2038,(R Z5544 u100 100),Z2038,Z2038⟩,⟨Z2773,Z6536,Z2773,Z2773⟩,⟨Z3795,(R Z7292 u64 64),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4164,(R Z7569 u88 88),(R (R Z294 u66 66) u72 72)⟩,⟨(R u84 Z1441 84),Z5058,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2240,Z5733,Z2240,Z2240⟩,⟨(R Z2996 u124 124),Z6893,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z595 76),Z4414,(R (R Z7666 u64 64) u88 88),(R u76 Z595 76)⟩,⟨(R u93 Z1591 93),Z5208,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2383 45),Z6082,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3378,Z7020,Z3378,Z3378⟩⟩,⟨⟨(R Z957 u20 20),Z4614,Z7739,(R Z957 u20 20)⟩,⟨Z1925,Z5427,Z1925,Z1925⟩,⟨(R u49 Z2576 49),Z6410,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3641,Z7147,Z3641,Z3641⟩⟩,⟨⟨Z1211,(R Z4809 u72 72),Z7809,Z1211⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z5579,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2794,(R Z6568 u64 64),Z2794,Z2794⟩,⟨Z3861,Z7346,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u16 Z355 16),Z4206,(R Z7604 u64 64),(R u16 Z355 16)⟩,⟨(R u93 Z1485 93),Z5098,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u76 Z2281 76),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u60 Z3060 60),(R Z6958 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4454,(R Z7683 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5231,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2473,Z6146,Z2473,Z2473⟩,⟨Z3495,(R Z7056 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4671 u63 63) u127 127),Z7756,(R u29 Z1044 29)⟩,⟨Z1956,Z5460,Z1956,Z1956⟩,⟨(R u113 Z2615 113),(R Z6456 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3684,Z7168,Z3684,Z3684⟩⟩,⟨⟨(R u93 Z1292 93),(R Z4833 u72 72),(R Z7826 u64 64),(R u93 Z1292 93)⟩,⟨Z2152,(R Z5613 u100 100),Z2152,Z2152⟩,⟨Z2846,Z6606,Z2846,Z2846⟩,⟨(R Z3984 u72 72),Z7386,(R Z3984 u72 72),(R Z3984 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4023 u72 72),(R Z7530 u64 64),(R u1 Z44 1)⟩,⟨Z1356,(R (R Z4859 u72 72) u100 100),(R Z7851 u64 64),Z1356⟩,⟨Z2185,Z5656,Z2185,Z2185⟩,⟨Z2887,Z6648,Z2887,Z2887⟩⟩,⟨⟨(R Z485 u12 12),Z4326,(R Z7638 u88 88),(R Z485 u12 12)⟩,⟨(R u29 Z1505 29),Z5143,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z5845,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3195,Z6987,Z3195,Z3195⟩⟩,⟨⟨(R u16 Z781 16),Z4526,Z7705,(R u16 Z781 16)⟩,⟨Z1772,(R Z5272 u100 100),Z1772,Z1772⟩,⟨(R u113 Z2515 113),Z6224,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3551,(R Z7109 u88 88),Z3551,Z3551⟩⟩,⟨⟨Z1140,(R Z4757 u72 72),Z7778,Z1140⟩,⟨Z1996,(R (R Z5520 u63 63) u127 127),Z1996,Z1996⟩,⟨Z2749,Z6500,Z2749,Z2749⟩,⟨Z3738,Z7250,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z244,(R (R (R Z4048 u63 63) u72 72) u127 127),Z7547,Z244⟩,⟨Z1407,(R (R Z4881 u72 72) u103 103),Z1407,Z1407⟩,⟨Z2223,(R (R Z5707 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u60 Z2959 60),(R Z6700 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4367 u63 63) u127 127),(R Z7654 u88 88),(R u76 Z539 76)⟩,⟨Z1552,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1552,Z1552⟩,⟨(R u45 Z2339 45),Z6050,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3316 u124 124),Z7007,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z900,(R (R Z4559 u100 100) u103 103),(R Z7726 u64 64),Z900⟩,⟨Z1829,Z5298,Z1829,Z1829⟩,⟨(R u113 Z2549 113),Z6370,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3614,Z7130,Z3614,Z3614⟩⟩,⟨⟨Z1193,(R Z4779 u72 72),(R Z7796 u64 64),Z1193⟩,⟨Z2042,Z5554,Z2042,Z2042⟩,⟨Z2777,Z6544,Z2777,Z2777⟩,⟨Z3820,Z7318,Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z300,Z4182,(R (R Z7577 u64 64) u88 88),Z300⟩,⟨(R u84 Z1450 84),Z5064,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u60 Z2245 60),Z5739,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3009 60),Z6897,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4422,(R Z7670 u88 88),(R u76 (R u68 Z605 68) 76)⟩,⟨(R u16 Z1620 16),Z5215,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u45 Z2395 45),(R Z6098 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3455,(R Z7026 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R u84 Z967 84),(R Z4631 u103 103),Z7743,(R u84 Z967 84)⟩,⟨Z1937,Z5434,Z1937,Z1937⟩,⟨(R u49 Z2587 49),Z6418,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3651,Z7152,Z3651,Z3651⟩⟩,⟨⟨Z1221,(R (R Z4818 u72 72) u103 103),Z7813,Z1221⟩,⟨(R u45 Z2084 45),Z5587,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2817,Z6576,Z2817,Z2817⟩,⟨Z3868,Z7356,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z363,(R Z4215 u100 100),Z7608,Z363⟩,⟨(R u93 Z1489 93),Z5109,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3067 60),Z6964,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z715,Z4464,(R (R Z7687 u64 64) u88 88),Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5238,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2483 u80 80),Z6155,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3501,Z7061,Z3501,Z3501⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4691 u63 63) u127 127),Z7760,(R u93 Z1082 93)⟩,⟨Z1964,(R Z5469 u100 100),Z1964,Z1964⟩,⟨Z2628,(R Z6464 u88 88),Z2628,Z2628⟩,⟨Z3690,(R Z7172 u64 64),Z3690,Z3690⟩⟩,⟨⟨Z1307,(R Z4838 u72 72),(R Z7831 u64 64),Z1307⟩,⟨Z2158,Z5623,Z2158,Z2158⟩,⟨Z2853,Z6613,Z2853,Z2853⟩,⟨(R Z3994 u72 72),(R Z7397 u64 64),(R Z3994 u72 72),(R Z3994 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4029 u72 72),Z7534,(R u1 Z101 1)⟩,⟨Z1360,(R (R Z4863 u72 72) u100 100),Z1360,Z1360⟩,⟨Z2189,(R Z5666 u100 100),Z2189,Z2189⟩,⟨(R Z2891 u88 88),Z6658,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z495,Z4334,(R (R Z7642 u64 64) u88 88),Z495⟩,⟨(R u29 Z1509 29),(R Z5153 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),(R (R Z5852 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3207,Z6993,Z3207,Z3207⟩⟩,⟨⟨(R u16 Z791 16),Z4532,Z7709,(R u16 Z791 16)⟩,⟨Z1791,Z5281,Z1791,Z1791⟩,⟨(R u113 Z2519 113),(R Z6248 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3570,(R Z7115 u88 88),Z3570,Z3570⟩⟩,⟨⟨(R Z1145 u88 88),(R Z4761 u72 72),Z7782,(R Z1145 u88 88)⟩,⟨Z2030,(R (R Z5531 u63 63) u127 127),Z2030,Z2030⟩,⟨Z2757,Z6512,Z2757,Z2757⟩,⟨Z3759,Z7259,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z263,Z4136,Z7558,Z263⟩,⟨Z1411,(R (R (R Z4888 u63 63) u72 72) u127 127),Z1411,Z1411⟩,⟨Z2230,(R (R (R Z5716 u63 63) u100 100) u127 127),Z2230,Z2230⟩,⟨Z2979,(R Z6706 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z545 76),Z4378,(R Z7658 u88 88),(R u76 Z545 76)⟩,⟨(R u29 Z1556 29),(R (R Z5177 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2359 109),Z6062,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3333,Z7011,Z3333,Z3333⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4587 u63 63) u100 100) u127 127),(R Z7731 u64 64),(R Z906 u20 20)⟩,⟨Z1839,Z5308,Z1839,Z1839⟩,⟨(R u113 Z2553 113),Z6382,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3618,Z7137,Z3618,Z3618⟩⟩,⟨⟨(R Z1198 u88 88),(R Z4799 u72 72),Z7800,(R Z1198 u88 88)⟩,⟨Z2046,(R Z5564 u103 103),Z2046,Z2046⟩,⟨Z2782,Z6552,Z2782,Z2782⟩,⟨Z3826,(R Z7332 u88 88),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z320,(R (R Z4188 u63 63) u127 127),Z7586,Z320⟩,⟨(R u29 Z1468 29),Z5069,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2253,(R (R Z5749 u63 63) u127 127),Z2253,Z2253⟩,⟨(R (R Z3047 u124 124) u127 127),Z6930,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4434,(R Z7674 u88 88),(R (R u76 Z614 76) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5220,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2421 109),Z6120,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3462,(R Z7030 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7747 u64 64),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1946,(R (R Z5442 u63 63) u127 127),Z1946,Z1946⟩,⟨(R u49 Z2591 49),Z6428,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3656,Z7156,Z3656,Z3656⟩⟩,⟨⟨(R Z1227 u20 20),(R Z4824 u72 72),Z7818,(R Z1227 u20 20)⟩,⟨(R u109 Z2121 109),(R Z5598 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2836 u103 103),Z6584,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3876,Z7364,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u16 Z373 16),Z4228,Z7616,(R u16 Z373 16)⟩,⟨(R u93 Z1493 93),Z5116,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2304 45),(R (R Z5801 u63 63) u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6972 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4470,Z7691,(R Z721 u80 80)⟩,⟨Z1733,Z5245,Z1733,Z1733⟩,⟨(R Z2487 u80 80),(R Z6167 u64 64),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3527,Z7087,Z3527,Z3527⟩⟩,⟨⟨Z1099,(R (R Z4706 u63 63) u127 127),Z7766,Z1099⟩,⟨Z1969,Z5475,Z1969,Z1969⟩,⟨(R Z2651 u20 20),(R Z6472 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3710,(R Z7228 u88 88),Z3710,Z3710⟩⟩,⟨⟨Z1322,(R Z4842 u72 72),Z7837,Z1322⟩,⟨Z2162,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2162,Z2162⟩,⟨(R Z2865 u64 64),Z6620,(R Z2865 u64 64),(R Z2865 u64 64)⟩,⟨(R Z4000 u72 72),(R Z7503 u88 88),(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31676 ok31676)
