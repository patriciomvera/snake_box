import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s32719 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277077) (lf 1062963868517204048) (lf 90117)) (node (lf 1297071879068287000) (lf 7822239228152575868956) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 17248559295) (lf 747687708499165220) (lf 17248559295) (lf 17248559295)) (node (lf 12986944728738600517712) (lf 6051198666989325418510) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803497552822404) (lf 3375445) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433647) (lf 8265060173910305767468) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 936856485035114564) (lf 128106595147913) (lf 128106595147913)) (node (lf 860233) (lf 8707601875600417259542) (lf 860233) (lf 860233))) (node (node (lf 83418980732527781374738436) (lf 123155503644696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 6936804533563976614036) (lf 117661166649416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 1130538762238869612) (lf 14430150867) (lf 14430150867)) (node (lf 16175194349) (lf 8560181053094384680996) (lf 16175194349) (lf 16175194349))) (node (node (lf 31337759301653) (lf 112163071557696) (lf 31337759301653) (lf 31337759301653)) (node (lf 499763) (lf 1044920335097200652) (lf 499763) (lf 499763)) (node (lf 5973385241) (lf 8707754990291166740488) (lf 5973385241) (lf 5973385241)) (node (lf 7852597337) (lf 891813887195267128) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4630585349) (lf 3424553) (lf 1099008059235991640) (lf 4630585349)) (node (lf 127005875364007) (lf 9297933719155262193694) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 1071946881670430756) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 882783598196326414) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 3408225) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 117659421818926) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 1044943975603830854) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 882787996242837526) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626117) (lf 94568603549726) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 138553498501216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 117112149942421) (lf 6789068426640514777096) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445818464107210014928) (lf 1098968476817227812) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5973155865) (lf 138552156323916) (lf 5973155865) (lf 5973155865)) (node (lf 1466539) (lf 1130511268139532302) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 9003074032256896827400) (lf 1810635) (lf 1810635)) (node (lf 1711436585126035516) (lf 8781695115361749106744) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 7231862348606289805445) (lf 3522871) (lf 9076897092324469669996) (lf 7231862348606289805445)) (node (lf 10920940896786177097736) (lf 7822284265248361283614) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 127008023044231) (lf 1044926383417786406) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676933) (lf 7674584206371291693076) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046286980775231620) (lf 3375481) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 9298113875234985246772) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301381) (lf 1071971070926241872) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104396091565) (lf 1153049058022850582) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47830836371463) (lf 1409068) (lf 47830836371463) (lf 47830836371463)) (node (lf 7010591510958326464662) (lf 828747552714588168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254343) (lf 7305649318299359805448) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 7674674288259443916838) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302683) (lf 7895918115857467949080) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 738675560972320788) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 8560036924712169029644) (lf 8389402717) (lf 8389402717)) (node (lf 141304224555201) (lf 936856480538820676) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856059404) (lf 9298239963929923944478) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259986953) (lf 936849887965347896) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 8560181044298291658772) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 9298167919530025418806) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192781) (lf 1062977065811017832) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 7674674287159932289060) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615985488019) (lf 105565196386356) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543157) (lf 1098963530357309448) (lf 4362543157) (lf 4362543157)) (node (lf 1108003719927611542) (lf 1153012773199069192) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986667575) (lf 8707908129171172032550) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080563215) (lf 138548666662936) (lf 2080563215) (lf 2080563215)) (node (lf 532543) (lf 1130493676490096662) (lf 532543) (lf 532543)) (node (lf 14832738461) (lf 936825694213242892) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 1153051260133146692) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1161938600137375748) (lf 3490077) (lf 8707908152260916215888) (lf 1161938600137375748)) (node (lf 3557138469) (lf 112160655638556) (lf 3557138469) (lf 3557138469)) (node (lf 1153027620231151800) (lf 882795697320525860) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709958095056) (lf 7231862345302922264590) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1006739467) (lf 3359063) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594852390) (lf 9298113870836938735660) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107132035209) (lf 1044942876092203076) (lf 128107132035209) (lf 128107132035209)) (node (lf 131957033582820) (lf 1153011674626949142) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 86321931657363) (lf 94568469331996) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857884217955877012) (lf 9298113886230101524552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 1108016360619688046) (lf 14430134419) (lf 14430134419)) (node (lf 17248952559) (lf 9076689887159191650340) (lf 17248952559) (lf 17248952559))) (node (node (lf 5972893719) (lf 131954281152576) (lf 5972893719) (lf 5972893719)) (node (lf 516139) (lf 1130534357749841932) (lf 516139) (lf 516139)) (node (lf 103971162662587912732344344) (lf 8707800026287440527368) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1693418338862825560) (lf 936849883469054008) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 140753461166168) (lf 4630683653)) (node (lf 126456052375686) (lf 98966650126366) (lf 126456052375686) (lf 126456052375686)) (node (lf 1026932878649892996) (lf 140748495478820) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7852597349) (lf 1044913185855569934) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797121271134789636) (lf 3162467) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16174669997) (lf 7896026217641687826484) (lf 16174669997) (lf 16174669997)) (node (lf 59928820162629) (lf 1071965573368102982) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 8560181045397803286550) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6641530511650192507012) (lf 105563719991326) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015777091751) (lf 9298239993616737894484) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470204565) (lf 6124994647185017716744) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662547) (lf 8781695104366632828964) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094462601) (lf 1966192) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056363) (lf 1130517865209397262) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 8559928838321111941132) (lf 1827019) (lf 1827019)) (node (lf 141304224653501) (lf 8781713129760258621496) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 1153056760912593012) (lf 2617319431)) (node (lf 11745468587) (lf 109961766567966) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789254) (lf 1071947981182058534) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15369543845) (lf 9002749779680795328532) (lf 15369543845) (lf 15369543845))) (node (node (lf 1215988393071165446) (lf 3539321) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1089971177462849682) (lf 105565330604086) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 130306960629957) (lf 140754334384208) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 6789149506826970382372) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84023517546408279848181778) (lf 138550008840236) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 9076653869361651826838) (lf 891797947497889800) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151174) (lf 8707601867903835865096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664330421) (lf 9002839861568947552294) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1946329101) (lf 7896017195049270280216) (lf 1946329101) (lf 1946329101)) (node (lf 12953559197) (lf 1130517865612050452) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 7674674273965792755724) (lf 6241820701) (lf 6241820701)) (node (lf 141304157438144) (lf 1153035866970128452) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 13355901063) (lf 13355901063)) (node (lf 11611234445) (lf 7822230229749414133804) (lf 11611234445) (lf 11611234445)) (node (lf 57730333745221) (lf 1044936279022436408) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 8707908119275567382548) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161191059) (lf 3539327) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 8265060184905422045248) (lf 99517816152213) (lf 99517816152213)) (node (lf 1513271052884082760) (lf 1099005862830047336) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 131957436268718) (lf 8781478931584518651940) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 118208171532423) (lf 123157382692916) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543129) (lf 140747891343368) (lf 4362543129) (lf 4362543129)) (node (lf 48934106603593) (lf 8707691939896383438856) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805928259798) (lf 1153049059096592422) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 999903581552459918) (lf 6641539521041959993372) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 891797948437413910) (lf 4228243487) (lf 4228243487)) (node (lf 794719) (lf 1098955282677694476) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 9002947965552190685254) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 9076861048134287851600) (lf 1138823)) (node (lf 125356406571173) (lf 116558702215196) (lf 125356406571173) (lf 125356406571173)) (node (lf 11953940565911115726917) (lf 936838892849070116) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 140752589652176) (lf 8560027918612425900046) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 11476770955) (lf 3178841) (lf 11476770955) (lf 11476770955)) (node (lf 11745452199) (lf 7084369475098456277038) (lf 11745452199) (lf 11745452199)) (node (lf 1044945627757707400) (lf 1130534361507938372) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131957033566408) (lf 7305739397988488773654) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 117108525670547) (lf 105563585773596) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508519) (lf 8855392030659290234956) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972254741) (lf 140753863868443) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175177961) (lf 8707800041680603316260) (lf 16175177961) (lf 16175177961))) (node (node (lf 1677893641) (lf 116561655005256) (lf 1677893641) (lf 1677893641)) (node (lf 1548467) (lf 698139315632504846) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 1071931485487562760) (lf 778315) (lf 778315)) (node (lf 1693417238545760312) (lf 9002947957855609290808) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 8781713156148537688168) (lf 11074084997)) (node (lf 7046750245) (lf 7084369466302363254814) (lf 7046750245) (lf 7046750245)) (node (lf 1468229559387750471) (lf 882796796832153638) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7315693605) (lf 6051207677487115059220) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049477) (lf 3244397) (lf 95118293049477) (lf 95118293049477)) (node (lf 131954281660588) (lf 9298023803242437673012) (lf 131954281660588) (lf 131954281660588)) (node (lf 100344827939109294114947084) (lf 1130538759688732742) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873069) (lf 1153035863883120662) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7822230220957683957892) (lf 116558836432926) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669479) (lf 698136016694919176) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098995421161226388) (lf 675614716802023432) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9224480056519836713138) (lf 8781713118765142343716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101165338640532) (lf 138552693194836) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575925) (lf 1062934733740933134) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 7231862344203410636812) (lf 2056403) (lf 2056403)) (node (lf 9445872513899808129212) (lf 1153055657374416952) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 4764852231) (lf 4764852231)) (node (lf 15772016811) (lf 116558836432926) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964805) (lf 1107976778201088038) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 7305739396888977145876) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911367) (lf 3391869) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638464533) (lf 7896107283534492270646) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117504253868195217548) (lf 138004547862616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 747687704002871332) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615582834835) (lf 112161863598126) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655861) (lf 85221278679048) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 6789149491433807593480) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513849524) (lf 882796792335859750) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 85837127663780156267462668) (lf 7896071238244798824472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091061) (lf 1130531059751780372) (lf 16980091061) (lf 16980091061)) (node (lf 15101305045) (lf 9002839847275296391180) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 1107993268392230980) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899020805) (lf 3342663) (lf 4899020805) (lf 4899020805)) (node (lf 11611185293) (lf 7379562415175108132908) (lf 11611185293) (lf 11611185293)) (node (lf 48933703852041) (lf 1071957876786708536) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 1153055654958497812) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 95667712540696) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 7896161332227578953792) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178579145) (lf 140753058881640) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946281) (lf 7305793448880598712356) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7895918115861830975622) (lf 109963377180726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719513) (lf 698140415009931276) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348761) (lf 882780299661443080) (lf 53332287348761) (lf 53332287348761)) (node (lf 135805122822326) (lf 7305793459875714990136) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 6509813789) (lf 6641602571436743295004) (lf 6509813789) (lf 6509813789)) (node (lf 12953575599) (lf 1044920335768289302) (lf 12953575599) (lf 12953575599)) (node (lf 778271) (lf 8781695091172493295628) (lf 778271) (lf 778271)) (node (lf 3260685) (lf 1098987168514900038) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1089541) (lf 3260711) (lf 1099005860212703320) (lf 1089541)) (node (lf 1368103) (lf 7084324430306089467934) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 1044925283906158628) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 1153011674090078222) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 3391835) (lf 13624500363) (lf 13624500363)) (node (lf 16040452263) (lf 8265006131814288850990) (lf 16040452263) (lf 16040452263)) (node (lf 15772262603) (lf 140754334285892) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 8781478923887937257494) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108525703317) (lf 117658213859356) (lf 117108525703317) (lf 117108525703317)) (node (lf 93694038668630720082395158) (lf 131955623329876) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632852) (lf 8559919828922833928200) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419314385) (lf 1153035864822644772) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 48929945329673) (lf 116561923440716) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 1130494775464869902) (lf 1564851) (lf 1564851)) (node (lf 614427) (lf 8781695088973470040072) (lf 614427) (lf 614427)) (node (lf 2072701) (lf 1071957873766629432) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221601413) (lf 3473717) (lf 9076897090125446414440) (lf 13221601413)) (node (lf 3825508361) (lf 9297978755151535980574) (lf 3825508361) (lf 3825508361)) (node (lf 1468229559387742214) (lf 936839992360697894) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16443580645) (lf 1153003977911222292) (lf 16443580645) (lf 16443580645))) (node (node (lf 774704907278172292) (lf 3375473) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16107700396) (lf 123157382692916) (lf 16107700396) (lf 16107700396)) (node (lf 114912724082829) (lf 1044949473161969744) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091621) (lf 1107967979624792086) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 30238650343447) (lf 98967589650476) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418967) (lf 738675560167014408) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106587207) (lf 9076473698983914684424) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566517) (lf 9076897052742051069988) (lf 8389566517) (lf 8389566517))) (node (node (lf 237595) (lf 138554572243056) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 1098963530759962638) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 8560027917512914272268) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 210014640521278) (lf 8560181070686570725444) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 8265096195010743402526) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 882806692436803640) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 7305793440084505690132) (lf 7449927719) (lf 7449927719))) (node (node (lf 95668115988618) (lf 3506557) (lf 95668115988618) (lf 95668115988618)) (node (lf 93091568025198314593337380) (lf 131953610063926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898083468) (lf 138005084799064) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 9076545771971115532324) (lf 1957999) (lf 1957999))) (node (node (lf 118208171548823) (lf 123156980039726) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543159) (lf 1062934733338279944) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 8560036922513145774088) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 8560226090190170095654) (lf 2023543) (lf 2023543))) (node (node (lf 990895282651873428) (lf 7822338305145354944536) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564735) (lf 1107970730417373204) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 882782498684698636) (lf 14832804045) (lf 14832804045)) (node (lf 3326211) (lf 9003056050843736145988) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110511187370117) (lf 3178833) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906218125) (lf 8265006130714777223212) (lf 15906218125) (lf 15906218125)) (node (lf 128106595147973) (lf 140749837656120) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258185) (lf 7305649325995941199894) (lf 7047258185) (lf 7047258185))) (node (node (lf 46732801155093) (lf 112160387203096) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 8265105220901695832128) (lf 134702591025301) (lf 134702591025301)) (node (lf 131955422757064) (lf 1099008059235991579) (lf 131955422757064) (lf 131955422757064)) (node (lf 1657386792662171728) (lf 9002893903664964468772) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7896026205551422750854) (lf 117659958689846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864792845495992472) (lf 828747552983023628) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288981) (lf 1153029265873731592) (lf 6510288981) (lf 6510288981)) (node (lf 7986913337) (lf 8707746009480191049784) (lf 7986913337) (lf 7986913337))) (node (node (lf 4362313753) (lf 98966515908636) (lf 4362313753) (lf 4362313753)) (node (lf 12819226783) (lf 1130537656955863062) (lf 12819226783) (lf 12819226783)) (node (lf 123160269340830) (lf 9003074034455920082956) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211535) (lf 9003056051943247773766) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155653) (lf 3162391) (lf 1071971067906162768) (lf 155653)) (node (lf 1297089473536049176) (lf 105563585773596) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12953559225) (lf 1130494776941264932) (lf 12953559225) (lf 12953559225)) (node (lf 141302345490641) (lf 6051207674188580175886) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 109961364447366) (lf 3391829) (lf 109961364447366) (lf 109961364447366)) (node (lf 61026049810471) (lf 123156845821996) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035269) (lf 1130517868833275972) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 8781388851895389683734) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 83418980840616371656237074) (lf 131951596797976) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9002857885867424759972) (lf 123158724870216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 140754334613612) (lf 16309199059) (lf 16309199059)) (node (lf 141303419363561) (lf 8707755005684329529380) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 48929945346069) (lf 1572928) (lf 48929945346069) (lf 48929945346069)) (node (lf 499755) (lf 1130531059214909452) (lf 499755) (lf 499755)) (node (lf 6510288969) (lf 9076689871766028861448) (lf 6510288969) (lf 6510288969)) (node (lf 7852597305) (lf 8560181064089500958776) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1409392645) (lf 3457321) (lf 1108015258624950360) (lf 1409392645)) (node (lf 100067236438150) (lf 6715398556030482104350) (lf 100067236438150) (lf 100067236438150)) (node (lf 117111747289221) (lf 1098968479434702884) (lf 117111747289221) (lf 117111747289221)) (node (lf 133056612319460) (lf 8560172033800502018062) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 9887652997285959254020) (lf 3473761) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403384971431) (lf 138550143057966) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388921925) (lf 1130531063107223622) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792478765) (lf 8560172038198548529174) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525670533) (lf 95668115193886) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 138554572243056) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319253) (lf 666607517547266056) (lf 134704470319253) (lf 134704470319253)) (node (lf 1990771) (lf 1107975676206186532) (lf 1990771) (lf 1990771))) (node (node (lf 48932092846089) (lf 1736788) (lf 48932092846089) (lf 48932092846089)) (node (lf 1466523) (lf 891797947900542990) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 9076861008551869251592) (lf 2056413) (lf 2056413)) (node (lf 14020088509751603462204) (lf 9003056044246666379320) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1105927) (lf 3359035) (lf 1153055660864077932) (lf 1105927)) (node (lf 1333122668064702472) (lf 8265006123018195828766) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 126458200129735) (lf 1130531060959739942) (lf 126458200129735) (lf 126458200129735)) (node (lf 15906676901) (lf 738671708655091732) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828892453707908) (lf 3408249) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16308936883) (lf 9298167918430513791028) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323589) (lf 1130534362313244752) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 9076861016248450646038) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832447049751) (lf 116559775957036) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 1130504670667014152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 7674584199774221926408) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706483601589) (lf 828753596807315494) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269907) (lf 6641602569237720039448) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 747682760227078164) (lf 8389107741) (lf 8389107741)) (node (lf 6510321693) (lf 9002758782482003574796) (lf 6510321693) (lf 6510321693)) (node (lf 141303419248833) (lf 8560226106682844512324) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238057828838834188) (lf 95669054717996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933703852101) (lf 1130517868027969592) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 9002902902068126203924) (lf 16577798375) (lf 16577798375))) (node (node (lf 3422740499) (lf 3441023) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740197) (lf 7527172407557188288576) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192777) (lf 1130533264412213352) (lf 62128917192777) (lf 62128917192777)) (node (lf 131957436268774) (lf 828752497295687716) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 118208171532435) (lf 112162266251316) (lf 118208171532435) (lf 118208171532435)) (node (lf 466997) (lf 1130537656016338952) (lf 466997) (lf 466997)) (node (lf 1108007568553853078) (lf 7674674271766769500168) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986667575) (lf 8781695105466144456742) (lf 7986667575) (lf 7986667575))) (node (node (lf 855771350710796430) (lf 7896161310237346398232) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309039) (lf 747682760361295894) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 8560226075896518934540) (lf 16980353181) (lf 16980353181)) (node (lf 3383707) (lf 936857580050448454) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 3178785) (lf 9003056057440805912656) (lf 1106053)) (node (lf 10773348927599370608644) (lf 7822338307344378200092) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1613893) (lf 891802896575283236) (lf 1613893) (lf 1613893)) (node (lf 140752589668572) (lf 7305649321597894688782) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 2885804043) (lf 3408215) (lf 2885804043) (lf 2885804043)) (node (lf 11142328842320922066958) (lf 8855446056262632734764) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1044949476249747652) (lf 1130531062973005892) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1080992019110461640) (lf 6789149499130388987926) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 99516071190675) (lf 95667980976156) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 131955086458956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089988771796639890) (lf 1130538762373087342) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16175194321) (lf 1153030367264423972) (lf 16175194321) (lf 16175194321))) (node (node (lf 31337759301641) (lf 138551351017536) (lf 31337759301641) (lf 31337759301641)) (node (lf 417835) (lf 1107970729880502284) (lf 417835) (lf 417835)) (node (lf 778333) (lf 1153035862943596552) (lf 778333) (lf 778333)) (node (lf 1693418338862825528) (lf 8560226100085774745656) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4630814725) (lf 3506477) (lf 1108019656671527000) (lf 4630814725)) (node (lf 1035927981531652230) (lf 7822230222052832739358) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1026937276696404100) (lf 140754334023716) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7047258181) (lf 1098956382189322254) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049483) (lf 3195235) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174817455) (lf 8264961099116549947444) (lf 16174817455) (lf 16174817455)) (node (lf 44535388872717) (lf 1130534361642156102) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 1153030366324899862) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7822122132367603810436) (lf 109961766567966) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015777091735) (lf 9298240000213807661152) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653364932) (lf 6789077433839769534472) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662515) (lf 9003056033251550101540) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094446217) (lf 2064508) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056347) (lf 85221681332238) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 6051207673089068548108) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131228) (lf 9003074058645175894072) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 4764803079) (lf 4764803079)) (node (lf 11611234443) (lf 112160789856286) (lf 11611234443) (lf 11611234443)) (node (lf 126458200121478) (lf 1130534359494672422) (lf 126458200121478) (lf 126458200121478)) (node (lf 9003074085041038983332) (lf 9076536755975767752724) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1215997189164187654) (lf 3187075) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1482805) (lf 7822284278442500816950) (lf 1482805) (lf 1482805)) (node (lf 121509793800333) (lf 127553751547992) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 7231871364596804927524) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84023517546404981246148614) (lf 98967723868206) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 1130512367248523272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103366625961301253300994070) (lf 9002749773083725561864) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134705544077493) (lf 9076626837863919976486) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 4093878293) (lf 7527136356769936703512) (lf 4093878293) (lf 4093878293)) (node (lf 16980123837) (lf 85222083985428) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 828739303156154380) (lf 8389369933) (lf 8389369933)) (node (lf 1157563658807279808) (lf 1044942872669519940) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 13356032135) (lf 13356032135)) (node (lf 15906218155) (lf 8264952087519248678956) (lf 15906218155) (lf 15906218155)) (node (lf 48933166948361) (lf 1130531062167699512) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 9003056024455457079316) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013723795) (lf 85772107743256) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 116561118134336) (lf 134702322573477) (lf 134702322573477)) (node (lf 1513271053890756680) (lf 1130537662458789992) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 131957436235950) (lf 9002839860469435924516) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 118209782210711) (lf 131953475846196) (lf 118209782210711) (lf 118209782210711)) (node (lf 466969) (lf 140754333794312) (lf 466969) (lf 466969)) (node (lf 5973401685) (lf 8781478916191355863048) (lf 5973401685) (lf 5973401685)) (node (lf 135805928259766) (lf 9076861025044543668262) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 8191210140077751713934) (lf 86871887822876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516143) (lf 936833944711200790) (lf 516143) (lf 516143)) (node (lf 6510338079) (lf 1107962482066653196) (lf 6510338079) (lf 6510338079)) (node (lf 3178765) (lf 9076734941847163109446) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1153051260938453072) (lf 1204359)) (node (lf 125355869642884) (lf 131951865233436) (lf 125355869642884) (lf 125355869642884)) (node (lf 11953868503918762827780) (lf 1130517866685792292) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 843877) (lf 8781388847497343172622) (lf 843877) (lf 843877))) (node (node (lf 13624254603) (lf 3211609) (lf 13624254603) (lf 13624254603)) (node (lf 11745452175) (lf 100067235512366) (lf 11745452175) (lf 11745452175)) (node (lf 1044949476249747592) (lf 1098986071620747332) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449976939) (lf 7674674279463350894614) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283283) (lf 112160655638556) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 9298113888429124780108) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610133) (lf 140754334679156) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419347153) (lf 8781587017975575740452) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3825410069) (lf 123158724870216) (lf 3825410069) (lf 3825410069)) (node (lf 1548459) (lf 698140415144149006) (lf 1548459) (lf 1548459)) (node (lf 778267) (lf 1107960283043397640) (lf 778267) (lf 778267)) (node (lf 2072827) (lf 9076734934150581715000) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221568645) (lf 3375413) (lf 9003074085033454960744) (lf 13221568645)) (node (lf 3825524745) (lf 100066161770526) (lf 3825524745) (lf 3825524745)) (node (lf 1468220762355195910) (lf 1130511269750145062) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7852564549) (lf 6789077440436839301140) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093893) (lf 3309933) (lf 112710479093893) (lf 112710479093893)) (node (lf 16107552940) (lf 7822320306140008218676) (lf 16107552940) (lf 16107552940)) (node (lf 100344827939107644646129676) (lf 140754334302278) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639757) (lf 1044917583902081046) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7822230220957885309060) (lf 123155906297886) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802102669463) (lf 698139315229851656) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 8559964864919107715080) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 9003074047650059616292) (lf 2007157) (lf 2007157))) (node (node (lf 828746454143238280) (lf 123159664394326) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 1130533258372415502) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 7305649320498383061004) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 1153056756886061112) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 2617434119) (lf 2617434119)) (node (lf 15771984011) (lf 117658348077086) (lf 15771984011) (lf 15771984011)) (node (lf 57729259987013) (lf 1130538757541249062) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 828743701202665492) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 3416479) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864357) (lf 112162400469046) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707800064226900869260) (lf 130852286480472) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368015970476) (lf 8560036937906308562980) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118207768879251) (lf 1425454) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 137997836812296) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164759) (lf 7305658325498614562824) (lf 135804116164759) (lf 135804116164759)) (node (lf 1103514964915290292) (lf 8560172046994641551398) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 121506572181645) (lf 8265006119719660945432) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 1062934734143586324) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 9076626823570268815372) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 140750642413636) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4899151881) (lf 3391821) (lf 4899151881) (lf 4899151881)) (node (lf 15906218149) (lf 7527136367765052981292) (lf 15906218149) (lf 15906218149)) (node (lf 57729796874249) (lf 1130534360702631992) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 6125057705276382412822) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190509587) (lf 98966247473176) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702859493557) (lf 8265096213702441074752) (lf 134702859493557) (lf 134702859493557)) (node (lf 132506252353741) (lf 140754334580840) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946257) (lf 7674728330355460833316) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7896026205551489900690) (lf 112162400469046) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288703129) (lf 738675560435449868) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973401673) (lf 8560172030501967134728) (lf 5973401673) (lf 5973401673)) (node (lf 1112522164304265398) (lf 7674728341350577111096) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 4362330137) (lf 9297933718055750565916) (lf 4362330137) (lf 4362330137)) (node (lf 12953575583) (lf 1130531059885998102) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 9003056020057410568204) (lf 15101321431) (lf 15101321431)) (node (lf 3293453) (lf 1107994367903858758) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 872488965) (lf 3309863) (lf 1108013059601662040) (lf 872488965)) (node (lf 3691372583) (lf 94568603549726) (lf 3691372583) (lf 3691372583)) (node (lf 125907840344261) (lf 1130531060825522212) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 8560117990604973473806) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819226767) (lf 109962840309806) (lf 12819226767) (lf 12819226767)) (node (lf 13758980235) (lf 1130517868967493702) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 9076626829067826954262) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190661) (lf 123155772080156) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 138552693194836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974708232082422267924) (lf 9002641686692668473352) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17248952553) (lf 1044925280483475492) (lf 17248952553) (lf 17248952553))) (node (node (lf 48932092846101) (lf 117661435084876) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 828747553117241358) (lf 1564843) (lf 1564843)) (node (lf 12765570287955020955674) (lf 9003056017858387312648) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1711436585663037532) (lf 1098979471933505592) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 11074183301) (lf 3522869) (lf 1153055660595642472) (lf 11074183301)) (node (lf 7046897701) (lf 7379562407478526738462) (lf 7046897701) (lf 7046897701)) (node (lf 127008023060679) (lf 1130517866820010022) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 6789140490831622602772) (lf 15638241477) (lf 15638241477))) (node (node (lf 918820095354028164) (lf 3457393) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1466419) (lf 131953475846196) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 1130531063778312272) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 140747555405846) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47830836387863) (lf 100067101294636) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 1130493675550572552) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587159) (lf 1153003977105915912) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852433461) (lf 1153055656032239652) (lf 7852433461) (lf 7852433461))) (node (node (lf 253979) (lf 7526974227183351070744) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 1107970730014720014) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 8707601870102859120652) (lf 1810525) (lf 1810525)) (node (lf 210014103650366) (lf 8707755023276515573828) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (node (lf 11068316684945203691532) (lf 8855392005370522796062) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120453641) (lf 1130511270958104632) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 882786896731209748) (lf 7986798663) (lf 7986798663))) (node (node (lf 95668115988614) (lf 3539325) (lf 95668115988614) (lf 95668115988614)) (node (lf 93091568025198314593337364) (lf 9298113876334496874550) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 138005219033176) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 1153012775078117412) (lf 7584210991) (lf 7584210991))) (node (node (lf 100615582834823) (lf 131953073193006) (lf 100615582834823) (lf 100615582834823)) (node (lf 466999) (lf 1130533257969762312) (lf 466999) (lf 466999)) (node (lf 1108007568553951430) (lf 8707610875103090622472) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986896983) (lf 1044926379995103270) (lf 7986896983) (lf 7986896983))) (node (node (lf 990895282651873420) (lf 8265060162915189489688) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592311) (lf 140754333892628) (lf 4362592311) (lf 4362592311)) (node (lf 16980353237) (lf 8560172032700990390284) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 9076843027138708570180) (lf 3449251) (lf 3449251)))) (node (node (node (lf 83572078723204) (lf 3211601) (lf 83572078723204) (lf 83572078723204)) (node (lf 103915460010125) (lf 9298023798844391161900) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 140754334187576) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161865) (lf 7674584207470803320854) (lf 7584161865) (lf 7584161865))) (node (node (lf 46732801187861) (lf 1245208) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 9298167925027583557696) (lf 103915996881045) (lf 103915996881045)) (node (lf 131956429430988) (lf 1099008061853302892) (lf 131956429430988) (lf 131956429430988)) (node (lf 1657386792662138960) (lf 9076680879959936892964) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1253401) (lf 123157516910646) (lf 1253401) (lf 1253401)) (node (lf 101717040857240) (lf 1130511268005314572) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332287332377) (lf 7674737322161552801800) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986815065) (lf 9002893914660080746552) (lf 7986815065) (lf 7986815065))) (node (node (lf 6509797401) (lf 7822230220953321111580) (lf 6509797401) (lf 6509797401)) (node (lf 1581121) (lf 1107970730551590934) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 9076861010750892507148) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 9076843028238220197958) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155655) (lf 3277079) (lf 1098992666073038928) (lf 155655)) (node (lf 1297089473536032792) (lf 9298023790048298139676) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 17248559293) (lf 828752501791981604) (lf 17248559293) (lf 17248559293)) (node (lf 141302345474257) (lf 6125057700878335901710) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 109961364447364) (lf 3424597) (lf 109961364447364) (lf 109961364447364)) (node (lf 61026049777679) (lf 8265096202707324796972) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 107762542116932) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 9002749780780306956310) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 83418980840614172431630340) (lf 138548666662936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 131954818023496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 1099009161364930670) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074449) (lf 8781541981979301953572) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1677910025) (lf 116561118134336) (lf 1677910025) (lf 1677910025)) (node (lf 499739) (lf 1062934733606715404) (lf 499739) (lf 499739)) (node (lf 6510288921) (lf 936823495189987336) (lf 6510288921) (lf 6510288921)) (node (lf 7852466233) (lf 9002902921859335503928) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 1099009158747635800) (lf 2483134469)) (node (lf 126456052433063) (lf 95668115193886) (lf 126456052433063) (lf 126456052433063)) (node (lf 1026937276964864197) (lf 1107975678689460260) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1876069) (lf 891790797451083790) (lf 1876069) (lf 1876069))) (node (node (lf 9887797112474035109892) (lf 3490145) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8781505959233624260750) (lf 9298113871936450363438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551710789) (lf 1062958374113345606) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 9076680872263355498518) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136348821) (lf 98966650126366) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 9298122900026426048596) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206597) (lf 8559955857719852957704) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913395) (lf 140748494929956) (lf 7986913395) (lf 7986913395))) (node (node (lf 84122774184073) (lf 1753174) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056371) (lf 1130512367651176462) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 1153055654153191432) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 9076843020541638803512) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 1153056760375722092) (lf 1006706695)) (node (lf 1400875) (lf 8855301933377975222302) (lf 1400875) (lf 1400875)) (node (lf 117661167575174) (lf 1062940781927301158) (lf 117661167575174) (lf 117661167575174)) (node (lf 16443547845) (lf 8560027921910960783380) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 7379562420672666271798) (lf 12282388627) (lf 12282388627)) (node (lf 114912724033677) (lf 1130537660848177232) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 1153055655092715542) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84022336846697872777953286) (lf 123156845821996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925142) (lf 882790748243132424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254295) (lf 738665111585325064) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461525) (lf 8560118003799113007142) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269899) (lf 7084324427007554584600) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 828747553519894548) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 9076545758776975998988) (lf 6241820749) (lf 6241820749)) (node (lf 141304157569248) (lf 8707800059272789360708) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856010252) (lf 7084360466799689891884) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874309) (lf 101165472350264) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 1044916484390453268) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 8265042170506912530496) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716473473078755400) (lf 1071984265065775208) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1080995317913796782) (lf 8560118002699601379364) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782145171) (lf 1474612) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639449) (lf 1107970729612066824) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 828737104132898824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 9003056034351061729318) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 999886538786652302) (lf 8265096191712208519192) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309023) (lf 828747553654112278) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 1044912086343942156) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 8560226107782356140102) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3211553) (lf 9076843033735778336848) (lf 1138821)) (node (lf 99517413499013) (lf 8265060165114212745244) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 1130512369127571492) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942032) (lf 7674584203072756809742) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5033287691) (lf 3424599) (lf 5033287691) (lf 5033287691)) (node (lf 11142328850567594852366) (lf 9298167914032467279916) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 936859236700815496) (lf 1062957274601717828) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 128108541542600) (lf 8560036930209727168534) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117108257235091) (lf 98966515908636) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 138552156323916) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 140754334629998) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 936838888352776228) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 48929945346057) (lf 112163608428616) (lf 48929945346057) (lf 48929945346057)) (node (lf 11584834534455200006170) (lf 1130538755796418572) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761939) (lf 1044909887320686600) (lf 761939) (lf 761939)) (node (lf 1693418338862694456) (lf 8707800052675719594040) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 9463472261) (lf 3522861) (lf 140753863868504) (lf 9463472261)) (node (lf 3825524773) (lf 8264952079822667284510) (lf 3825524773) (lf 3825524773)) (node (lf 1026937276964839556) (lf 828753601303609382) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7852630117) (lf 8707908115977032499214) (lf 7852630117) (lf 7852630117))) (node (node (lf 112710479093899) (lf 3228003) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174817453) (lf 7822284277342989189172) (lf 16174817453) (lf 16174817453)) (node (lf 59928820162573) (lf 1130537660177088582) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016382146554406048989228) (lf 936831191771381782) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230220957885309074) (lf 112160789856286) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802505339063) (lf 698134917183275016) (lf 135802505339063) (lf 135802505339063)) (node (lf 990909030104334484) (lf 7231799291609604079624) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880275) (lf 9076843009546522525732) (lf 16577880275) (lf 16577880275))) (node (node (lf 828746454143238280) (lf 123159530176596) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150015983770) (lf 1044920335231418382) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 6125057699778824273932) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131196) (lf 9076861034940148318264) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1543626759) (lf 3522875) (lf 1543626759) (lf 1543626759)) (node (lf 15772000427) (lf 8265060166213724373022) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 1098969578946330662) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 8560036929110215540756) (lf 1892455) (lf 1892455))) (node (node (lf 1215997190170861574) (lf 3219847) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 31339638579237) (lf 8265006136212335362102) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886822541) (lf 138004279394392) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 7305658340891777351716) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 84023517546408279848181766) (lf 100067235512366) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1515577) (lf 936833943771676680) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 9076536749378697986056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980628) (lf 1153022670817132582) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6241361941) (lf 105563317338136) (lf 6241361941) (lf 6241361941)) (node (lf 12685058221) (lf 137998642118676) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 8560117989505461846028) (lf 6241755165) (lf 6241755165)) (node (lf 141303352131776) (lf 1062957271447437380) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 7305658333200028598407) (lf 3260743) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125901) (lf 9297969755648862617644) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259970569) (lf 1062950677531951160) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 9076843000750429503508) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161207443) (lf 86871619387416) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 123158187999296) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396716473473078755400) (lf 1108013062084804712) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 131407344877742) (lf 9076626836764408348708) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782145159) (lf 138550545711156) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719541) (lf 698136016963354636) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603545) (lf 7305793433487435923464) (lf 48934106603545) (lf 48934106603545)) (node (lf 135805928128694) (lf 9076897053841562697766) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 2080612377) (lf 7822131141761518780444) (lf 2080612377) (lf 2080612377)) (node (lf 516127) (lf 1130517865746268182) (lf 516127) (lf 516127)) (node (lf 778327) (lf 140746884317196) (lf 778327) (lf 778327)) (node (lf 3195149) (lf 1044943972181147718) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 1062977062656868440) (lf 1204363)) (node (lf 125356406513796) (lf 9298113862040845713436) (lf 125356406513796) (lf 125356406513796)) (node (lf 11953940561512800755716) (lf 90170356072484) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1594336947366314084) (lf 9002749776382260445198) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 11476787339) (lf 3277145) (lf 11476787339) (lf 11476787339)) (node (lf 12819226791) (lf 7896026214343152943150) (lf 12819226791) (lf 12819226791)) (node (lf 1044949476249731208) (lf 1130537660042870852) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040960235) (lf 828744800714293270) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657349) (lf 1277980) (lf 86321931657349) (lf 86321931657349)) (node (lf 34638307581975) (lf 8855446073854818779212) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327135043605) (lf 140754334695542) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952557) (lf 9002947946860493013028) (lf 17248952557) (lf 17248952557))) (node (node (lf 5972893717) (lf 131954818023496) (lf 5972893717) (lf 5972893717)) (node (lf 1548443) (lf 738675560569667598) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 140746615881736) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 1044936275599753272) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 9076861061328427384936) (lf 10000375941)) (node (lf 7046897703) (lf 7896026205547059920926) (lf 7046897703) (lf 7046897703)) (node (lf 1468229558448218118) (lf 891803996086911014) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 6778560549) (lf 675621313871790100) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 131954281660588) (lf 8265042163909842763828) (lf 131954281660588) (lf 131954281660588)) (node (lf 114912724082885) (lf 114359611883600) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639725) (lf 1071939182068957206) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237015) (lf 131951999451166) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1130484879457419272) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653250196) (lf 8707538817509052563464) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389566579) (lf 9076861023945032040484) (lf 8389566579) (lf 8389566579))) (node (node (lf 101165338640520) (lf 131956428636256) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575901) (lf 1071941932995690510) (lf 4362575901) (lf 4362575901)) (node (lf 2056395) (lf 7674584201973245181964) (lf 2056395) (lf 2056395)) (node (lf 210014640652382) (lf 7674737355146901635140) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 4764917767) (lf 3440961) (lf 4764917767) (lf 4764917767)) (node (lf 1053937981860438154) (lf 138549069316126) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 40136939708425) (lf 140748629696550) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 8560117993903508357140) (lf 7986864231) (lf 7986864231))) (node (node (lf 86871016292486) (lf 3441021) (lf 86871016292486) (lf 86871016292486)) (node (lf 64324987297813) (lf 117659958689846) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132620) (lf 138004682096728) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 8707610890496253411364) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87421443301511) (lf 116559910174766) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825655861) (lf 1044920334828765192) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 7674593206973476683784) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298262528114529304756) (lf 891803991590617126) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 846763051944411276) (lf 9298023787849274884120) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091053) (lf 1130534358286712852) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 1153022669072302092) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 8707908145663846449220) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205143286557491204) (lf 3457357) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12684992653) (lf 105564659515436) (lf 12684992653) (lf 12684992653)) (node (lf 57730333745161) (lf 1130537659237564472) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 6789140491931134230550) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004497941) (lf 100065759117336) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 8855392024062220468288) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353737) (lf 1071986464089030764) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 882795692824231972) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7896026202252887867526) (lf 1490998) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864792845495992472) (lf 747682759690207244) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106505241) (lf 8707745983091911983112) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986913385) (lf 882806687940509752) (lf 7986913385) (lf 7986913385))) (node (node (lf 6509813785) (lf 95667980976156) (lf 6509813785) (lf 6509813785)) (node (lf 12819292335) (lf 1062934734277804054) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 9076842996352382992396) (lf 15101321375) (lf 15101321375)) (node (lf 3326221) (lf 8707908146763358076998) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1409359877) (lf 3326247) (lf 140753058463832) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 7822194193255813709854) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713432342661) (lf 1062939682415673380) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 1153022669206519822) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 112161863598126) (lf 16040583343) (lf 16040583343)) (node (lf 15772246155) (lf 108862053744710) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 1153022669743390742) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235077) (lf 131951865233436) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 131955757547606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400518164) (lf 9076428662987640897544) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175145169) (lf 1062939679261392932) (lf 16175145169) (lf 16175145169))) (node (node (lf 3825410057) (lf 123158993305676) (lf 3825410057) (lf 3825410057)) (node (lf 1564827) (lf 1130504671069667342) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 9076842994153359736840) (lf 1827037) (lf 1827037)) (node (lf 1711436585663037500) (lf 1107986671322464312) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 1153056760107286632) (lf 13221666949)) (node (lf 7046733833) (lf 7527136360068471586846) (lf 7046733833) (lf 7046733833)) (node (lf 118210990497927) (lf 91269867700262) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 7231862348601457147924) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891447050372) (lf 3482023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691421747) (lf 138550545711156) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 1062963871671484496) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 8707908120375079010326) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47832447000599) (lf 105564659515436) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 747682759421771784) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775721031) (lf 6125057697579801018376) (lf 52232775721031) (lf 52232775721031)) (node (lf 68727329169461) (lf 1153056755543883812) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 221203) (lf 85772107743256) (lf 221203) (lf 221203)) (node (lf 8389107765) (lf 140754333843470) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 9076536751577721241612) (lf 6510321749) (lf 6510321749)) (node (lf 141304224686305) (lf 9002902928456405270596) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865973856059428) (lf 9298113863140357341214) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333745223) (lf 891813891691561016) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 8560172037099036901396) (lf 7986798631) (lf 7986798631))) (node (node (lf 783713206178758790) (lf 3359103) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568007182266614972436) (lf 8265105215404137693238) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53331750395977) (lf 17180590107) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143666995246) (lf 7231952429390097743908) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118207768879239) (lf 138550143057966) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655833) (lf 1071941932593037320) (lf 3825655833) (lf 3825655833)) (node (lf 999917328870719638) (lf 9002758780282980319240) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 974935) (lf 1062940778773020710) (lf 974935) (lf 974935))) (node (node (lf 8117414155484147122316) (lf 116558433779736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 738672804676984854) (lf 4362592303) (lf 4362592303)) (node (lf 14832803997) (lf 891789697939456012) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 1153049061109858372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900803497552822404) (lf 3244369) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739076749) (lf 7527172396562072010796) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035271) (lf 891820488761327684) (lf 128107132035271) (lf 128107132035271)) (node (lf 925801) (lf 738672808166719510) (lf 925801) (lf 925801))) (node (node (lf 46732801122309) (lf 116558433779736) (lf 46732801122309) (lf 46732801122309)) (node (lf 134702859460757) (lf 112163608428616) (lf 134702859460757) (lf 134702859460757)) (node (lf 131956429430984) (lf 1130537662727225452) (lf 131956429430984) (lf 131956429430984)) (node (lf 1657386792527921232) (lf 7674737337554715590692) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1677910037) (lf 131953610063926) (lf 1677910037) (lf 1677910037)) (node (lf 105565532897432) (lf 1130512367516958732) (lf 105565532897432) (lf 105565532897432)) (node (lf 5973385289) (lf 891787498916200456) (lf 5973385289) (lf 5973385289)) (node (lf 7986815033) (lf 9076680890955053170744) (lf 7986815033) (lf 7986815033))) (node (node (lf 6510092317) (lf 8264952078723155656732) (lf 6510092317) (lf 6510092317)) (node (lf 1441187619047702584) (lf 140747891458070) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321753) (lf 9076897039547911536652) (lf 6510321753) (lf 6510321753)) (node (lf 3326223) (lf 9076861042636729712710) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 155659) (lf 3391773) (lf 1107999865461997648) (lf 155659)) (node (lf 1351717) (lf 8265042150715703230492) (lf 1351717) (lf 1351717)) (node (lf 17248559289) (lf 1130504672546062372) (lf 17248559289) (lf 17248559289)) (node (lf 1153045214564942032) (lf 6789140487533087719438) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1138699) (lf 3539285) (lf 1138699) (lf 1138699)) (node (lf 11142112669538808283150) (lf 8855392013067104190508) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595131529) (lf 138001863344196) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 9076536757075279380502) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 83418980840616371656237060) (lf 86871887822876) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002839869819446395028) (lf 7896161336625625464904) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 1130537662861443182) (lf 16309215443) (lf 16309215443)) (node (lf 16175194345) (lf 9002902910864219226148) (lf 16175194345) (lf 16175194345))) (node (node (lf 3825410071) (lf 123158187999296) (lf 3825410071) (lf 3825410071)) (node (lf 516147) (lf 1130533258238197772) (lf 516147) (lf 516147)) (node (lf 5973286937) (lf 8560226073697495678984) (lf 5973286937) (lf 5973286937)) (node (lf 7047159865) (lf 9076689898154307928120) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 4630618117) (lf 3440941) (lf 1108016358136594520) (lf 4630618117)) (node (lf 126455515504774) (lf 9297942726354516951070) (lf 126455515504774) (lf 126455515504774)) (node (lf 954875284611965060) (lf 1130538757407031332) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315726437) (lf 8560181040999756775438) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797121270128132100) (lf 3514795) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953444525) (lf 7822239241346715402292) (lf 12953444525) (lf 12953444525)) (node (lf 51132727140421) (lf 1130533262130511942) (lf 51132727140421) (lf 51132727140421)) (node (lf 68727060930605) (lf 1153029266813255702) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136283269) (lf 100066161770526) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669491) (lf 9298167936022699835476) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330671253) (lf 6051207670890045292552) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 8707908128071660404772) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462613) (lf 1835104) (lf 101715094462613) (lf 101715094462613)) (node (lf 1400987) (lf 936833944174329870) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 6051171644292049518604) (lf 1827027) (lf 1827027)) (node (lf 141304224719037) (lf 1153049060304551992) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1543577607) (lf 3440955) (lf 1153056760509939822) (lf 1543577607)) (node (lf 3154485291) (lf 9298023791147809767454) (lf 3154485291) (lf 3154485291)) (node (lf 126457260597382) (lf 1130533259983028262) (lf 126457260597382) (lf 126457260597382)) (node (lf 16443547813) (lf 8781388850795878055956) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448981879698046982) (lf 3449251) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16308953267) (lf 7527136373262611120182) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323533) (lf 1130538760359821392) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 1153056754604359702) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84023517438318590189256710) (lf 131952938975276) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076626847213796245654) (lf 1130511267736879112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 8560027915313891016712) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 8707691956389057855526) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1286173) (lf 95667712540696) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 1130512368053829652) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 7231952416195958210572) (lf 8389369941) (lf 8389369941)) (node (lf 141304157569216) (lf 9002947964452679057476) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 11208417415) (lf 11208417415)) (node (lf 11611234469) (lf 7527082324569524437036) (lf 11611234469) (lf 11611234469)) (node (lf 44535120437257) (lf 138001058037816) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1098959680724205588) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 3506559) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025331) (lf 7822338327135587500096) (lf 134702591025331) (lf 134702591025331)) (node (lf 1513262256791060552) (lf 1130534363923857512) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1080995317913796782) (lf 8707691955289546227748) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615985488007) (lf 116560312827956) (lf 100615985488007) (lf 100615985488007)) (node (lf 532537) (lf 1130538755527983112) (lf 532537) (lf 532537)) (node (lf 53332287348821) (lf 8560117987306438590472) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805189939383) (lf 9076843010646034153510) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 999903581552459926) (lf 6346391615862070296604) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516151) (lf 1130511268676403222) (lf 516151) (lf 516151)) (node (lf 6510338135) (lf 1062926485121859596) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 8707800060372300988486) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 1153049061915164752) (lf 1204357)) (node (lf 98967590576260) (lf 9298077833243826683932) (lf 98967590576260) (lf 98967590576260)) (node (lf 46734412128261) (lf 936838887815544859) (lf 46734412128261) (lf 46734412128261)) (node (lf 140752589668560) (lf 738668410120208398) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 9597722763) (lf 3490135) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 7822230230848925761582) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560226109437932765320) (lf 1130533261996294212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131957033582792) (lf 1153012774138593302) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 99516339626131) (lf 100066027552796) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 8265096220299510841420) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610181) (lf 1130538762775740532) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057856721) (lf 8560226089090658467876) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 48932092846103) (lf 1638472) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564861) (lf 140754333827084) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 1062924286098604040) (lf 778323) (lf 778323)) (node (lf 1693418338057388088) (lf 8781587028970692018232) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 140753998102616) (lf 10000343173)) (node (lf 2617548809) (lf 9297969747952281223198) (lf 2617548809) (lf 2617548809)) (node (lf 1630279) (lf 1130504672680280102) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 9076861011850404134926) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835723) (lf 3309923) (lf 112711552835723) (lf 112711552835723)) (node (lf 12886327468) (lf 8265006135112823734324) (lf 12886327468) (lf 12886327468)) (node (lf 59928551661581) (lf 1107994370387132486) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 9076734915458884042774) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7822230218758660702340) (lf 1294366) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 1130480481410842632) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 7674521149379438624776) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880243) (lf 1153049058962374692) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122707067016) (lf 131955623329876) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548349) (lf 1130531059349127182) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 6789140486433576091660) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345000124) (lf 9076897063737167347768) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 11745452171) (lf 9298077834343338311710) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 1130537658029604902) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 7231952420594004721684) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911371) (lf 3375485) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638579221) (lf 9298023804341949300790) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854109071898132676) (lf 129752774836312) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167084) (lf 7674593222366639472676) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87421443301523) (lf 105564793733166) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 1130517864806744072) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164807) (lf 1153011673687425032) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980596) (lf 7305793449980110340134) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 4093878285) (lf 7822284261949826400280) (lf 4093878285) (lf 4093878285)) (node (lf 12685058205) (lf 1044920335634071572) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 8707691942095406694412) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 1098986069003272260) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3293511) (lf 1122313) (lf 1122313)) (node (lf 12684992677) (lf 7822239236948668891180) (lf 12684992677) (lf 12684992677)) (node (lf 57730333810761) (lf 1130533261190987832) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 9076861015148939018260) (lf 16577781959) (lf 16577781959))) (node (node (lf 7748434236364146507923) (lf 94568200896536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 138551351017536) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556937) (lf 1130538761970434152) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974385) (lf 1153022670682914852) (lf 1974385) (lf 1974385))) (node (node (lf 6715326495144419672198) (lf 105565330604086) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974297) (lf 1130481581190922252) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288983) (lf 7674728314962298044424) (lf 6510288983) (lf 6510288983)) (node (lf 1112522164304265398) (lf 1153055656166457382) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 4362330141) (lf 9297870667660967264284) (lf 4362330141) (lf 4362330141)) (node (lf 12953575607) (lf 85222218203158) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 8707908114877520871436) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 1062958370959065158) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 80273610948740) (lf 3211559) (lf 1071984262045827160) (lf 80273610948740)) (node (lf 1026919682631049348) (lf 6420241643651337650206) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940565910847266820) (lf 137999715860516) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1892581) (lf 9076536752677232869390) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3359067) (lf 13624270987) (lf 13624270987)) (node (lf 11745419407) (lf 105564793733166) (lf 11745419407) (lf 11745419407)) (node (lf 1663051) (lf 1130538759554515012) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 8560117995003019984918) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339658901) (lf 116558702215196) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 9298239989218691383372) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632900) (lf 630578720528236552) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175177937) (lf 9076734923155465437220) (lf 16175177937) (lf 16175177937))) (node (node (lf 31337759285257) (lf 1671244) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056381) (lf 747682759824424974) (lf 2056381) (lf 2056381)) (node (lf 679963) (lf 8707908112678497615880) (lf 679963) (lf 679963)) (node (lf 2056427) (lf 1062950674377670712) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 9003083092232709718120) (lf 11074117765)) (node (lf 7046750217) (lf 8855256897381701435422) (lf 7046750217) (lf 7046750217)) (node (lf 12027736550504451858438) (lf 1130512369261789222) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15906709733) (lf 9076473705580984451092) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552966797) (lf 3309935) (lf 112711552966797) (lf 112711552966797)) (node (lf 16107700398) (lf 116560312827956) (lf 16107700398) (lf 16107700398)) (node (lf 130306155323595) (lf 138002668650576) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 1098960780235833366) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 17044108140563) (lf 138549069316126) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968418983) (lf 698140414741495816) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 8781325793804024987656) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 9076870031144286797860) (lf 8389566549) (lf 8389566549))) (node (node (lf 101165338624136) (lf 138553498501216) (lf 101165338624136) (lf 101165338624136)) (node (lf 8389140541) (lf 1130534357884059662) (lf 8389140541) (lf 8389140541)) (node (lf 1663131) (lf 738667310608580620) (lf 1663131) (lf 1663131)) (node (lf 210014640652350) (lf 891820484265033796) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 7896161313535881281566) (lf 1417261) (lf 1417261)) (node (lf 48933703852103) (lf 140754334040102) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 9076626827968315326484) (lf 7449927751) (lf 7449927751))) (node (node (lf 95667109314694) (lf 3473789) (lf 95667109314694) (lf 95667109314694)) (node (lf 93089501971846011145191444) (lf 123157516910646) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854107422429315212) (lf 134150821412952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007367613317292) (lf 9002758795676143108132) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 100615985504407) (lf 117659421818926) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543159) (lf 1130531058946473992) (lf 4362543159) (lf 4362543159)) (node (lf 122609976533143) (lf 747672310840082440) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135041811574325428) (lf 8560181054193896308774) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 990878240020267148) (lf 109961363914776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091037) (lf 1130537656821645332) (lf 16980091037) (lf 16980091037)) (node (lf 15101304989) (lf 7305793435686459179020) (lf 15101304989) (lf 15101304989)) (node (lf 3260675) (lf 8781695121958818873412) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110511187370119) (lf 3490125) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906349229) (lf 7822284272944942678060) (lf 15906349229) (lf 15906349229)) (node (lf 114912455614661) (lf 1130538758749208632) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 7231862349700968775702) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 105563317338136) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 9298113881832055013440) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 1130534364192292972) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722695761) (lf 8560172045895129923620) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7896026205551489900678) (lf 116560447045686) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105565532897460) (lf 1130494775330652172) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973401625) (lf 9076680864566774104072) (lf 5973401625) (lf 5973401625)) (node (lf 7986913369) (lf 8560172056890246201400) (lf 7986913369) (lf 7986913369))) (node (node (lf 6510092319) (lf 6715425576528734748700) (lf 6510092319) (lf 6510092319)) (node (lf 12819292319) (lf 1071941933532561430) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 1153049057351761932) (lf 14967038111) (lf 14967038111)) (node (lf 3162383) (lf 8781695123058330501190) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 2483101701) (lf 3375401) (lf 1071986461069115480) (lf 2483101701)) (node (lf 100617059360903) (lf 8264916051025648255006) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111478853765) (lf 1130533259848810532) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 7305793436785970806798) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932939) (lf 3375457) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040452239) (lf 9298077843139431333934) (lf 16040452239) (lf 16040452239)) (node (lf 128656552321162) (lf 138001997561926) (lf 128656552321162) (lf 128656552321162)) (node (lf 9224444023324234301610) (lf 7305793441184017317910) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136316053) (lf 138548935098396) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104703966975552176150) (lf 131956428636256) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470319301) (lf 5534689829625983565832) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248952529) (lf 1071946878650351652) (lf 17248952529) (lf 17248952529))) (node (node (lf 5972893705) (lf 131955086458956) (lf 5972893705) (lf 5972893705)) (node (lf 2056383) (lf 882790748645785614) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 1153049057083326472) (lf 1810643) (lf 1810643)) (node (lf 1711436585662906428) (lf 8707908139066776682552) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 9076870070726705397868) (lf 13221798021)) (node (lf 7046897673) (lf 105563719991326) (lf 7046897673) (lf 7046897673)) (node (lf 127007083520135) (lf 137999850078246) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443613413) (lf 7305649324896429572116) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828892453707914) (lf 3252619) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12282405043) (lf 8265096207105371308084) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871693) (lf 1130533262801600592) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 9076843001849941131286) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47830836371475) (lf 112161729380396) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 1130494775062216712) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775720983) (lf 6789140484234552836104) (lf 52232775720983) (lf 52232775720983)) (node (lf 139104664576213) (lf 7305739406784581795878) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286299) (lf 86871619387416) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 698140415546802196) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 1153011673955860492) (lf 6510321741) (lf 6510321741)) (node (lf 141304224686273) (lf 9076689904751377694788) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (node (lf 11068532857727317475340) (lf 8855446048566051340318) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933166964745) (lf 1130512370469748792) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 891794095985967124) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 8855401025763917086774) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62127843418185) (lf 17181925464) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090799) (lf 7305739405685070168100) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782161559) (lf 100067638165556) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543157) (lf 1130534357481406472) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951382) (lf 9076545756577952743432) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974903) (lf 1107976775717814310) (lf 974903) (lf 974903))) (node (node (lf 1302559) (lf 131951596797976) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 738675561106538518) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 8560181039900245147660) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 9076861041537218084932) (lf 3514795) (lf 3514795)))) (node (node (node (lf 109960357789828) (lf 3342673) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709974640019669132) (lf 7822338316140471222316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 1130512371275055172) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584161865) (lf 8560027923010472411158) (lf 7584161865) (lf 7584161865))) (node (node (lf 83417800140907063963435012) (lf 117657945423896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322458773) (lf 9298077857433082495048) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 1108015261108060268) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 891802892078989348) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13745439023113) (lf 138550679928886) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565532881048) (lf 1130517865075179532) (lf 105565532881048) (lf 105565532881048)) (node (lf 48933972287513) (lf 8560181037701221892104) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986683961) (lf 7674737348549831868472) (lf 7986683961) (lf 7986683961))) (node (node (lf 6510092313) (lf 9297969746852769595420) (lf 6510092313) (lf 6510092313)) (node (lf 12953575609) (lf 140754333909014) (lf 12953575609) (lf 12953575609)) (node (lf 6510288977) (lf 1153056753933271052) (lf 6510288977) (lf 6510288977)) (node (lf 3195157) (lf 1044949469739286608) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p32719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbe478a51bf803e006c6da51bd886e051c8ddd1ad10d946e632d8547086d0d26337805f08910d1e1a38399069146de0169182a36b01340f08146a36718e434651b18e9a0b0c3a851af917e1fea8d6c8b510090c2e0328446860f0c2c1c88306a35717448d4c5f30c11430603590c0a34f05642fb855ea34b04642ee852e94db120c31d868694cb29b455883c114c929b61db83b1076629b20bbc02d00f6004405e417382ee004c0b951a3806e083a83ac0e502511d5e2e886088ea31d5c30d87508daf005405690748da71b5c30c86d2a343175427a87bd0c19467e27785d309b1467646b8829917a20a257bc7390e762bda46dc7c70c1d20b646d908510b220b28cdc2470519466629085b8a32f1a543725195811e02e28c9c7270e9d464639386450e9d07a61ca838f0bea07a28c7c5d50f8d08ae1fb83f9045546361fa8340a01703940b84dd1a016372c6e88dcc9f1f3e2c7c786f11f1945fe8018fff0de24002412d17f1049402e8058de90f063792805c7870f0a37ca6e8c7811ba13e467c8900b1ffe1e147c54f919f2240143c18f889f231e1c3c08f90a3171c9c45d518981ca04ba8c3c08f01ad461604780d2a307023c05e51818f261f223b8c7270ea51db63b6861f0ee145fe46988e0a11b070484685b8a2ef04448bb517d8ce208aa8bdc0d70496023c13f46118ba2174c216460f8c221674307484d91d20e3442c884ca2f30c74471883f918e20fa8bbc5dd209945d63b58769067e15728b9c3330ab9076e0df81daa2e317d4304516f811e02ea8b6c1c5037e02ea8b5c5030e6145a604780d4a2cf092c00b516591da23ac0f88900a2c72d843bb8b50a2c31984371515f8cbe10d28aec29922b719b4373502ba0561e0c3c08f9ca0573ebc3c3902aa2b3015c21b5157857e0eb28aac7790eee3e528a9c03d025545468a8896d0e6e259a8a8c7390e7626c28a7c8cd0fcd45368a0887891bb237446f8880a297145c46a8885918e22128a4c6230f2a1cb42dc51478cc21a228a2c3dd07f9231646a878d0fb71f6c46251438b821e6a408c8112283232c433513f832206140ce8e32a27b23b40f788f6a2770ef43ce47298f2a1ca289cc62b08ca10524f2c1950a222792394c7290b71030e0ac85f703d502fe05f800d018541b61fb906ca26f1d1439f8622a26b1d743da513387821aac3d041e78382079a3d8c5df0f6104ce3c987af0f621c9c31f8622825b04b40078132a26300c4897c647225b0bdc10a4085810a002c041512b80b6020a894c03d084d449e2af855d224b19bc22347d580121f543e951238d36127a890c093097202f288ec0692239447e829889ea23b1564869511b8c76109288cc32f0451445e1a2855f057e140409851158e3a11f434745258a3e14942dc51138cce089a150c0950542034a888c71b221f18e4344510d8cde1c9c199876ea2170b1c1d651098bb21352883cf430ef63d2a882cf5f1eb61dfc7b34f5f8f0e1df47af5103857e0d0a806c03d025d3e4e8068f891f161dec7c9500da2063ffc3bf900ca2071e1c3be9006a20303940ba50ff807e005a87ec5010b7143ee32084c9085943e646687fe976b2edc5da85b8a1ef192401f8428a1eb227443150f38e4e1dba878c47d21df199422350ed81ce0eb204dc1c5013543ae14a82910759225645a8894a1d3025c06a475585d6191c3958754a1cf1a5437150e58ce6111a871c67104514386072816ea1bf13bc30448098bae202286ec3d303b1436e0918111002d4366086811d002d435e310874e83b317740ec50d58bb214b2869c66f08954346339844aa16f06fc85b50cf8ba613bc26850cd90be1fbe45f87eea16b06fc85a50cb90c2432645a8800916322fc45850c78e4e1d3241dc5d309a11f863f0883aa18b1e4c3d850c3919a2172860c673045142fe45888bf10bd222646f8888a17b234c41250bb91a2228285cc88911be233a447c8a7111d22363ed888ca15b06fc85650b78bc242d61e481daa167218c44e8812a16321744668892a09f178482750ad8bc642b2857c1c1038a0352856c3d703b542ae39c83bd0f3d1be645c86f8a153237446f8832a14f198c34346918c2e1daa347c68f0c2e1a42852c61f0c421b8a851c6170c321b8a45dc6690ed522e646e88df11711f763ee88baa1070efc84150a18f72427e82988cea127238446883bb212542761a5909b87420a9284cc0b303b5425e24d85b8a12b1e4c1ea86cb0f651f8e3f1883d0639424e2e787390f3d201e4698806a12341ec1fe508f81a207a2846c0ed03cd422e429883591a620d2844c56b09fe1462843c4ff0a9942163538260a107173c35387a0a1030afc83fc249079a0eb283ec3610e720ff43ce907b91a2214a83cc3cf022e413283bc7e31112153283ac1db03ae0f3c0975073857a0c72838c5cf0f3d41be08f81b6a0db07040ab81e6902b191421546eb91962052374c6e90c3a1baa06cc0d90022036a835c4ef131d41a647483fd10af1f8442b48a98db61d7c3db47d18fa222a430a506782b606d2832c8e5106322f441850638db641862f887baa0bf047c0d8505d87e21f1a417c8df105d416e0728016a0b307040f450578a0214ba468c8d311a1415602c80d4a0a7237c46e505187120982827c1bf016e20261e981da8fbf1f7c40441d9837e04640ec504d837e0762825c499099d) (ReplayFast.packedGroup 6 0x3c4c198837b06fa08941e283f105460eb417282c31c821dbc29b87228dbb199c77e922f1cf6350c786817b0db91c8e00e872300e9184e30984348e471fa4427887108651b7637780e30a86199c3b887071e223c4c32b8693241e10dc186886f044a227414088b70db9038e31d86391de647f478a40839e1e1c8c6a188230105027e865824081071c8c6a18f0f1dfa48fc448808300f63c34243800f003200bc0168ef31c8236d4288809f23d2038c76780570cbe10dc43488cd10ba1f4c20984171e2a128425786251e221c44344861d0d9a1e9478c409f8e46350c787923f112201ec0178e410106121c7798f0d1cf6060c04f48919e1e1c8c6a1923f02f606a44e4807f090e22424e4c7231a863c3c91f81a902f600cc448c09f1de520e6393876a9047199424084468fff069404047d3803200cc2b18ef28a6b00bc03d45318a62167c29a42dd82f60212071c5370a82473c0ba409f9e1a1c8c6a18efd1cf601542a180e30cbe10dc43488cd10ba1f4c3ff82dd00f60064017802d1c8236d407085110012040404f841285bb150c02a843710ce232c4488869119a1ffc0d591d31c8203840148511020207c42c440e39dfa3c3473d854300aa3c3c3918d431d9e038c333822903560c341988e411e2e03848e14241804e038428881c90201038e77e8f0d1cf6150c02a8f0f0e460d34767866704520c341988f170ac246e443682410eee22d44118f15100a22f40a5883901c6038416e8e4105f227228ebc65f061a0ccc10e8f17103a475c8f1524f8eda3c5a926c0510a86078421b91bd10d6001c45f87fb018d492e0f091d2a49310d4923c0cb235e21aa91fd23f1dc149162ee81d6a48718e4920c6630d1148fe786877f0f0a3c5c78c8f15247b198c888523b8052144407084170296216c91cc8cb1005483601c920ca46f0a4c1d6523585e20b941d652338d261ab2918c28103be4612917c6890d1e18ec246522d852e444a90cc6370ee1483626684288997132c25e85b8a40718ec90152078a9e16e28fccf13237f195c21a47239e1e1c8c31291bf0cca488c8fc8688a37f483478b92071d9e08cc77080490c4a184c0378efd237e4862915c29304d6486e04a8254a4333c5c02486250c263c443168f15242a19847898f0d23c615044378867113a232c40d87e52436484c90c521b9e2e01241868317243639ec03a801d1c820be40d3837aa433087436d8f19080e1f343e385d50c1217cc58e520da40e3b3c1198ee10c4a184c33192110d1a3c44316862f1e2a3bcc39384791e1a3bf490c876aa40f189433382290d121a34186920d1e2e481c77091191cf648ac8fccef30c5e47e4788522b88f23c348ea8efca40f481c786520d8cce08a490883311e223b84317920d24463bca914c15f0369489e02591e2a44b1cac1d652218f4a1f1a904c337067a0eb2391c7231e1d47f60c68047244147560c6865b241d1c8e391863723aa19948fe51d58e46484478b863700de3bf4025865b2412199c76782331dc246fe388868f1e1a12348f1886f10ce2274465881b0fca48948ea837706fa05ec03a8019003a46fc72084cd023e10b2912cf0d061a087414091d5056209e48df9224915723344558614a42318dc33187718e221a22391c7230cca3c343b88f1724261a2431c87771e291dc69118ef300423c349088ecf009208cc770877110ba23343f39225833e01d2908c665242208a2911c66508f218ec34652119e1a0cc419f8ee11cf6068c02392110c7618e47798f152443008490fc563229f453c03a5211a3da3c628f3c86f0dba227445b47239dfa3c449068ee124223b3c391861f0c2e19843318f130d26479c90ec19f1e19486e0bd91e4a42f484c34751e79e2e197c0258f0d23c621a443388cd119622ac3f2861500ea1c94010801d1e2a3bcc72091018a520be43a947239e223c340cf804b242e4844767865f2432012c8f38075003a3904880843710d2233445587230ed5479e3f387e9119a213c45588710e46479c21b5219833e0c34025920f1cf60ccc90bcf1723c6219c46587e500ea0084779863b242b1a24909c71b1e31483e0258543086e219c43688cb116a1f94402920ea3cb47541be47238c361c8c34486150e0e4792908c04b0cce44641148e7b061a0cc478b91b90a8e219c43688cb116a1f944028f0d031a483e03a80030295483677e804b04663b3c333822723c20a5c1408f131c1a195c21a886710d6232c45f87e50ff6032c000819d00e9482e31b8688a41318dc8fe52078efe3c5a902d05d0759480e23c8686a4030cc411451018a6e150c73d86ff834e4402373c6ff0cc21b9a873c6ff21cd47fe8e586cca3fb47e434451fb8e4e1e943a651f98e1a3c628fbc5570b711dc601084170ac614443b88f1505f239028fac2510759453e8a7885ca3e700842b147718042105c2b1850d1e2a18e43b851f18c7247b28f7c7270ed147b633391eb8e361a228f4c6672231479e29b876ea3cb1a4c78951e38cb6150421b51e18532444a8efc27504d20eb28eed0c310d1476e1428f12a3b3122c04251d7909e21c28eac4071e31474e0bd81ab1e1a39042a180e1237947462d484cea39f0ccc78b51cd8d9e472e310874c8ac718cc28784168ac315842d38562a39301ac87251c78a02157a8e2c511082d470e8dc91bb029547063c387811dc2)) (q (ReplayFast.packedGroup 6 0x1fd642787f48fd3213c3f447f3913a1fca43ac8bd10e920de46388369043231c410484791a6211a3ebc8d30fad21ce46988728b37237c2cd483d91be20f243ec8bf10f9203e45f880e8fdb23343f647cf91961f3a30ac8af0c29212645686148b37225c2cd48479132166a1c6c84707192116424838c8faf21141c640098fae00223e7c7cf00111f663ec80089b6b1e9431f91cc981f06fc92249d78cd6110a45ac051237d226e2eb917090c7117c913484b8f2a45aa421c05722bd030e0e080c28f631e4c3d8481b80ce4462150c063054120260df880881df070c07747318f2a1cc20eac1bf03a9075e0df81d683bb06fc0ee469f8f2e1a7a3d7c7930f5d1eb63c987ac8f571e4c3d541e5838207920f5c1c103d5078e0e081e28f671e4c3d94803878641c2400c06713ad1bfe33788428a7f019c8f4453b80c648b2191c5df2129073602880571c090256262842881070e841cd834280a7020c77e809500ae3b3c37f805300b607340288e0d00f6003418ac29701ad0c4e280855a839b014c37f81a9239d036e06d81570445072e0a780168107020c78641478dba216a0a2c1a92255020e02980830f0e1dec3c08ee11e2e3c542ac910c82030bb41d6409f80ba0a5c1134053a39e3c3437f80531822476a045c47b088d014e73d8f0d031239ec76791cf00a63904045832280a7014c04a86ff1e1a022c02f86ff013e01ea045c08300a6025437f91d708f63bcc2268f0d00be194c60781ab1c820384288920d0052218c42d8861113a232c45a881b0f9e200c4008009048204040438db5039a072c0458e0d028e051418b90d31e2d0516029821d246205120a3c537028e077c06a408d80be112a045c05303c246d4046808b028a14fc29d8313062a166c1c6884b1135027e37f8033005a48dc779809f1b6948de37f8083003200cc779922b88d248aa8ebc053012a3c3437f805f088e020c33791d6a41b00a491551c18cd6111a78cc333248d0c8e78680830f0e470477083231e31476602e807aa3a7022460951bb8c8248328c2c2b720fe0ae2840c3f52101212e453884a9827078406440958dfe020c33b80951e1a1e1c3bd87811dc23c5c78a81ab1e1e4762608c05d13912076427881c8647101c1bf42f38b3e156a173c49b09a90a6e19183ac812b020c77e86510dfe304c6088e41239e3c3422e877b0f023c5c78a8f192376491c0d48e7b23a6492c20381df1c1a0ddc02c82f305ce025414d9236812b034c1579185056e025438a827ea377020c22e8651061a0ccc73d8543112246ec21b5247880e0df28fcc1c90149470e02c8d42a1c719a43b44d4380f6003406b49d7867e438a115c22b03c5219e3ea88688ff716bc2b246ff8106350c11f8ee10dfe012c8e18efc8dff350c041823f1dc208dc76786ff00d6491a37fcd431e1a067c8fc8e4101063bf43288d4308c21bfc29b843710d622fc3fd886711961f9411b8ecf047e3b844eb806700c615847068075249e0004926c2810195275e04186770926350c77e8461046e3b3c11f8ee1139215840d389d6a3f3350c00e81911dfa020c3288d4308c21bfc29b922f086d1bfe0418d431dfa118411b8ecf047e3b84926832f00ce1bfc1118e4123f20074433886b119622fc3f287fb24a205ec03a52518106350c11b8ecf00ce08fc770832f04460a5c706828102e6077c066524d8106350c77e84610ca208dc7678e7b249a018c7068f0d031a150c21b8867119607843f291bd000601d2927c3310ce20892926c0831a8608dc767823f1dc2491e4e48f170ef63c3291fc229044e0c8c87546d78bc21b5a917c86711961f9403a488391a6220a915c62b2389473e8e78f0ca43b03b4285521784f20ae290ac297230d484e03590d0a33303a42dc45278a4e4662907c515082d481e34c922aa4030f441d651fd865e0df28fdc3330ed945f6033833f22f947e614c91f8a3cb18fc8fd51dba3ae020a8e7d1cf0105475e3bd8f16a3ab150c21b51cf8f0e3b828e1c049008e3b3c73d9101865e4302789c0930b713c46032844a9e1f1c9c3229100939319c490048b78d2e16e2448c0e10306052a437c555240d210e03485590891201633287f780be111a3e9c7070d151dc60ef81708e47032c36ec8cb0fed0a8e226868c800f001c0a240839e1e020c226921681c7237c421838c81073c3c04182a300be350c0348e7b0cca3c34071921486f7199490142a38106010c7878efd247e0a8c02d805d00b239ec7678e0d0cbe492c7868543086e21b445a880503c206240a6830d23c90bc60c4924c85cb198c346861b0ed5041607081830a2200a408242a39e1e020c6a1921d05ca018470682f105463b3c91f804306f6219c46587e51e1a350c77e807500423bcc31d8f19080e1c6c1be914723b6475a1bdcf0d1dfa478c8df8f171e26198c383922e85e305ec77e8d43247e010c172815d02b6069c7868e41003a01d43f4884f10e2478c92742e59dfa0a8c767865f247e010c73d8f0d0a8610dc437889d10360b9478b8317043a3c6414084070e360ada172c663242648ba151cd430086019c36e80671cf63c340318e0d247e199c77e80430a8606346098c110ee21c8c0008e410fa60dec1be822505ca0bc41f88281075a0a8c789885da48e46fa3e9c30d0662475478b47719826304403a87e9109e21c48dc91bf1e2e) (ReplayFast.packedGroup 6 0x495e421886b10fa10bc92b928524c3014c93d9260a50b39fc8ba8e450a86038445f527b8ade26928a6d14d24f63b4c3c3877b1d923b6478c8edaa4f7014c0288147089a210c4358871235e21f493d85ff24c145360298147089a06a42ff910d1da61e1c764510d9dfa01442179257108621ac438887d103a13ac33e8ee50f0a0d6c795821d24ce0a147944f0f828e4434787848b1dee017c3bd90d31df53c3e0a3847b1e0239e43c3877b0f02078476f8f091e0e3c3c466510d826a453423d8ef70f0e1dec3c0910d1db9453678087870ef63b7c7848f0b03523c62273c843229a139a941d2771ce54a063839146a3f314442094f21a3f2002c02d8e7d23a6078406480011e4147e6456807b1b6e00bc8fc8e42a4ff0694721802923f236dc790cf250e3636d4254926b1e3a021c13c80cb05020aca6dac71b082a104c31786330a1a3c7479082791b6947e60148089095647e26d5cdab24ef150c4d24dab9b5617fc25584e6a4b338fc73b88ff8312150c47f4e3f80b649da6d9d2591159304e6d984ab01123bfc9188e3f182600bc03d925980b639e40c481e12255304e6d984ab004e013c609523b882a18948a350cd868e49644bc4e3f9b66009c71f923b0a2202948668412982736cc04487f509ce48ec43c81a50dba304c73c5253880e1c2415b5135811244d484240df80b606a44568db7011203240ef81712016037c9298e42a4fb294c09c8ad4a4f7016c4568db9011203240ef81712016037c722925380461f62895c901248a23b2742ce8324ce3a12102c08900460724051820504ae0fec15c4dad915a17fc7658dad2256494a3fecdb922ea022425585ff01921ff4273527985f214aa3b8c089210a009c3b8885aa4ef01ec007817102ea0fdc82c89a511f617d42b889a690ff078446647f589ce02943fa887e8ee31b743e780c901be1dc293ac5d10a5949ce2c2856f11fd443673b8efb221a3be209fc13f0fa949c68698efca4df447477e526d8ba6133a935c4a1095202f413c8f1ca4d3044c0775085804e4212933c72721c5499637784eaa4c718cc20b52618cfa13aa92fc38f06954976019925b8c7610a292bc6530cbe3c02346c6630d19051e0a380848ffb1ff443f525187924132847c3f303c5051e0a3898e9c1b0b04077414780a6051c70648cd925e078c0f29245071e0fcc2ce89a7209a47720a3c053028e233470584571c1d233602f88cd211d492e55081431525475e02e807ea0e3198c8f7422b80ba199c11548d392ca0d844c14147a3d2051c016907100a6234c8eb81e10c7610ac49781e3248a0e3c1f989a703b247764c191cf83fa24528aac02d00fd0d262f081d6828f473c83880531c1a051c6d38e091c06383c1a48e0b00aa150c8aa8e1100a638349285155804e194484291dd086d0d2602f88cd069238427afc52d0b5e13420a3c147241a014c8e78e0d20e23d7c77f8e7d03c22c04524854703c63c8c1fb876c9ebf014c0a3920d239e38348388f5f249648c40f08b03248a29227afc0531b5639dc2ff84ab16062bf42e984d1056316a4304420380ba39020a3d1e900a6473c706817b20e2495c0269155005e080c9258146840701347788f011b6648c47af8027210a02240f0885b10be1b743f7880f10fa031c053820309da0a0412b83fb0dde0ac28aac05320e2473c70691e924ae013492d8ef51e3636dc7218027210a02240709154a4b7492c7788f011b6638fc01390852196090292cc5430a8a3c2292bcdab1cfa39fc73b92558bfe12ac929c027210a139c88cc87d10bd051e77a8f1b1b6e474c013814721093836706805f119a446477a84651e35494670790711c064834705924b8a862c021a4c3490ef6385a8e7d1cf131d491e21484270c8a14ba922c5f503c948ee6d981c91c7d474e6db91d31cf948de7808eff0f0e3b7a918c5ff1dfd48b67718f1b046a3b42913c529102947a602f84449dfb3bf4776877b1dc9473e8e791e91e1a3862906c05f119947a68ed805f0066473c31d842b08521764838805323ae078449781e303ca0fe41f985a9056e1c4426a51db806601fa8ebce7d08ae39e28e7c053239e017c46951cf80a6111446951cd83c60a541fb8222a37f126c04d51bd981630342dc4009a35a002284ec3f5213945d60f08e7ea2d70784739515f83c239d2309c613082941c64c7805b20e2233478a80331c1a014a8aac7cf10b544d60a380c8a0e3014c78a8033131e016c838512b9b5a12ac7654daf9dba12ac6d75071888a41c478084651de1446623784631ded42663779098a20f194421a509990fa13aa84ad14d09d5423e707846f1c2142162559138a0e311642278ef69ebf128425584ad1de23c0c78bc64108513bf63bf8efc9e2b016c03f4f0d8e361a3a77ec7871e593bce85290e29dc30fdc767c5f520b139ee2eb81d691a7234c77f84591e35390614c866d044d38367068eff089e3bd2706c46308ae3bc246fd0c90011234e23784571e0111263398448919b199422448cb830648ea463c67122e9036e03080da917f01548de422b838208aa120c195048122f67af9106915f0f0484248ad805a01ea453c05900f51f4e33087d2914b1dd48aa489d8bda44d244cc5e1213107460dc81d0912f0fe4847485988d24832420c859108121de45388a4909f229c43b47d9909e1f623fec84f0ff9))) (q (q (ReplayFast.packedGroup 6 0x9c48d180bd0172203e08b83cf0bc2413226cc059046248547b544d38f0e06ac7d644a7846208d479a8fad22621e04820443189a6168426c4147805247e206fc05523a9000600084a71c16203c06f8e0311fe383a06fc001028e014c06f84a71c16383c4008e17089a10c4708853f0efe381a218c8011c2e15042ff865b0406384c37a90950861203e0008e0f0002203c70184a724ee382a407c00101be06a44008e0f1c0e1dfc70b46998a8639d2136c26d0d32203a43cc0270956184e274887b10f2430c8a0861289cf0afc18042518ce2089a115c2510c45000606f80011822139c02e8147089a2334333853f044e08ac14091e100a6304c7918dab1cf9233606f80011822139c02e88cd1e463c942038bdd1cfa47346d5c1e10a8e294a5eec1a923f9233606f805d000239040298c1109ce051c22685ff119a3cb479b86f51b55233646684e68003139c06f8147089a2f742438000982717fc6da8db30c6e21ac84c86888003017433382270502014c7209219182620040008db58bfe36cc43591af10fa03342758e830de63a026d9c051116a10cc2a18e829827199c90c805d1c82089c140805118263b8c7768ee91dce478c32d86f30d26479a609cc131e461e1479c91f11e79304e3bf80019e4a000477a4bdd828e037c02e84e7089a39046d98ee31e36304c3be88b51e4621ac3388801235e2f726d9cefd0ce2200411382811b663ca473f865705e136ce328878705e239d2000c05d0cce089c1408051182622d4434886b218646bc0658087000202246db802d24d636d26d5d0951169369e3d387509827390478f4bdd844e39f414080cc90ff14a4216481f8c3a1b32407c09104a9033602680cc89cf051c273880f1dfe120478d480f8cee051c2738e310816129c24547fd86ce24a23b8d08509561dc2273c0df00ba014c72084e70bfe129c7808f050cce269c307871b13521bcc90c8f028a7b128c2cd44e7828e19dc253848b08163c3a253c0df00ba43420e6c66121cd03360f080cc81bf037c0e68e0e840b216c8a08842839b037c702814700a617fc1028e0b039a129c703853d09ce23fc70144e78bfe113402d88ad1b4e1ff470884871c1212ac27347fd894e381c3bd8e171e32386229ec65f089a05ec03c81a90356380c7008543086e21ac436887d235a22544488589061a0c5c28685110a26385c7048e15090e19148798e11085a19a42508e130dea1392253c7870f0a1dfc7088e151c2e48f470c4205828e120402f8e110ef6434c70b40df894e051c06f82051da212047668e3f250514e62a18e72894f051c06f82051da2120476689a50a8615047398ed90352198c76487851dae444476d4205809e051c06f8487089a014c43f884310d221ac86187ed235e08142538f211de9129e1028147089a21fc06f8487090238fc29c8e3f028e121c33b844d00de129c92c453980a6210c435887d0ffa203a102c147089a014c43f884310d646bc43487ed2186013c06f848700f2081477a927f1cfa474c0f080cd01920a1404380011e3e49ac383923a840b051c0bd844d10fe210c43691ad01be121c33b806f040a06a40d58c13094f0d3493d805309ce129c2518243103e26942a1853d0a722f742cd4c139cee38f42a180e1236908160a3844d00a621fc421886b10fa037c2438481101e08143fecc13108621ac43e8db3119a1ff493b8e748ffb014c4218871103a197c027878524f6139c254835b043a0a0414282b30ffa09e48668f3324ce3cc2609cdab00a508160a3844d00a6210c435887d1b66121c407817b034a304c1024db380a61bbc93d84ea9827210c43490c3119a304c71d8eed0a2200a433184170c4a1a22609c053119a1e146098daf86b625d2609c84310e2207432f804f061a08741408285056609e42ff84e709523cc479a92671e6523362a089a4901f3b742ff87850efe13ac77c8efb0dde490a102c84310d621f440788690fda08142ff84e709d612ac2548daf0dde36ec3bf8637248236f2102ce3d1b6217fc932820490ff051c06f8487090211340298ef110fe48c477f8db3182521fe0a384811dfe233476f81a9035621fc73c48cd8f0a1dfc7838f09247a3c2a3fece851d0d037e3fe80df119a3b440288147089a210c43591af1c8d392625491389c8f3c6c73e823503c23b8c0668281050a3c7c9298f24919b037c3fe814700a638c4768804f119a3c6c77f8e7d03c2017c45691351b6d23363fe80df1cfa0784466922c9b5b44e43b8d11909d1037e3fe814700a6016c6d688ad0ee23b44028844d108621ac43891af01be48b23b8ced11c6236b402d804f1e361dc46db4e319dfe11ec77a4dad835248b23fec147089a014c8868f0f0816122c02f914d1c6236b402981470816122c02f88ad089a013c3fe8053028e102c245805f115a11343bd925521a636f2718ce311da645ac3c38ec9119b06ac4664e31828e102c245805f089a38c48ba88cd035649c2718c7810ef61e1c02780530bfe19f4275887b10f2430c36e88591c6206ac77e8eeb22be499c06682851dd138c60278e311c92392c0f09267019a0a14723514da29a38fa6d6cdad1da545360a3910d1e1e102c24581a924dd44368a6910d24ae23fc7395257828e1134421886b10fa49ec9308e7f22ea0624895510da506051c0bd8053089a495c0d585ff2219) (ReplayFast.packedGroup 6 0x14ec29f86671c5e3b0c0038275247e01ac7fe814b1b7603320a5c0091b46113422d8455029503360228db4800f00246d182411e6a08bc7b5823d206a14ec71782391f5a14fc761801f000e06140f08225052a078c0048da3047a40d431d8fdf04723eb41178f6b11da2484104892506e60dbc15c90c10d0a3ff422a892a800f00246d1853b1c5e011429f8ec30cce06140f0822505020334114830d000e1f941518074844b14fc76180091b4606143338225055e0dc447d4dbb801206146d140cda07e14ec717806b1ffa195c0048da30a7e3b0c33382811b76404422d88b510d646bc0664dbb8e3a1a2c22682f1204509060048da31b7a3eb41208f6b046e36ea6dec0091b4608fc6ddd03504e2031a120cd0119fe090413882132346185c30c82e3247e43ac008822504aa0ca41d64db5a45e22d2120c2ef048136ce32382149a8716742af4c13823e415a503c15301dd020602d81a90101031e31e8212800f013436e9239000e031a465c5d10a5a13662d3860884f715448fb424184f6083a0a5d0111fbe18ec04a40db8cce18f41148227042a4204109404f8c920852004c04f1ed6017400480db09d63f7c811846908a240d488a8ffc81b7404406d9022828b078449640db8012113426c4009809e3dac101903f00ba036c71780091ffa014445a886b235e21f40a28dfb0112090480880cb0502444c0a54241a046013c7b5805d09d63f7c1208e6f028a37ec01180db1c5e080c81f80091ffa22d443490c30a2248ac20b90350c4a199c24487f58e3a1a2a275c033090a01fa0a2c0db1c5e013c7b58203207e00247fe88b510d2430c02e82411cde00b403f81450912121481a902310b23f7a0a2c04f1ed6017406d8e2f040640fc0048ffd116a21ac43e9011028a23fc0a5d03520461bd40a544a78c92084a0a5c5ff09d5051600480db009e3dac101901100ba00b403f8e2f207e3ff445a8869218609047378fdf0052408c24585110bfe105c4d3862523da183a004c04f1ed601741208e6f01b638bc33990c1044e0a040048dfb005a01fc23d84811fbe408c81a885910b61b743c38fad065e03347614009809e3dac860830d00ba090473780db1c5e0224011814508fe1124042853702f6057c761804d01c200240a54145a02205142ff9022828b090473781c901b638bc808804f1ed6008c044809d00ba1fd425084ab1fbe00cc23d84270892303c8d58a06809f408c02782411cde129c81a88cb00b623fc7ef80290a220514244848120223ff442188692186105c20986250c6a12ac79a8dfb00622c061388212828b232c02d807f028a00c47d6822d1e69232e25390351d86232c1208e6f2046060c070804f01b638bc32f89c18a86078445f44a7894e408a433c0e10112008c43349b380b606a403d486790ce037a48cc709208921ee018820e809f1134811804f206a11742348ffd1fbe017c8ed404fa04621ec808844d01b638bc02782411cde1c7448c8fdf08a214447fe805f0cca01fc3458031005a18e479a8dfb208214c416a808913363b0c0a2830712cd266e01480e111be041248cc87b20221c7422680db1c5e013c1208e6f006618ec47f80950d16017c02d8dfb0c9a3ff47618089004603842a187d910e210e243dc44d204613662378457206a20147fe4241a04600bc1208ec309a7016c0d2807a848304d401780db1c5e0784120901109b23ff42b0854309a640d4244871d23ae02147b581ab1f5a0d1c1878a35248a13f2269c4d91ffa150c09a85610482404406d8e2f03c2062422e865101be22fc434800321862c042428fdf0c561054250887b09f6491426989c090f71c7c82244d984824044017805f10f5090601784d9206a09047fe88cd80be120403f48cb9ffa208e02f882289b317fc06d8e2f03c2062409a84d32255090609a842f0a8615844d240db80b209047ef803311fe01ec81a902301b6134c73740db80b209047ef88ff206a13646fd803300fe11ec7fe84852022408c06d8ec30ac2150c07885ff039226cc73d891881b701641208fdf11fe40d4019807b03523eb411a8f6b052e036a120c059182611346d98fad11963dac6a1807b035606a473790231d862334434899b10c243241208dfb09b240d42408ffd0cbe037a4cdcdb31f5a01646a1807b035639bc81185110052304c2268859082e40d431a899b1e6923366d98fad00b2350c03d81a91d86408c0d58e6f1826113486190f9119a09046fd4d4391963dac609844d003200c40178f351cde18d411890350902408c7fe8511040a105a465cdb31f5a304c22680590a76027c14b90350ce6088c3158ffd061a0cbc7618d4300aa06ac73790230a86232a6d9c0591a0233fc6da8f350062266c81a82351ed6027c14b86170446084c10a82bf04de099c1d683f701b1266e02c803100f6304c226840b0902122431e90231ffa4044109821504e20b2c6fd8431095636cc73781a51d8615842a1899a9b67009c0bd8511028e2f765ee88609827016403f8019006200bc0168f351cde37ec31a8c131b663eb46dac23b045a40d429d8f6a9b6705148118ec30a22090486584169827016460990352046118c228901121e23ff2609c46920452f7686481c9020d23fe019848700fd233601485110826105c2508635236e09c479a487b88fe01fa26cc08f005a016426c807b1e6a)) (q (ReplayFast.packedGroup 6 0x49c61e48408a4df16f42bc8600a4d70844933c6470c861eca784c5e91e1149962bc8518a4c7091c130526187ae431292cc5cb2265495e1eb81d8a4ab20dc4135253870e0b6a926c4ff0ad6153291fc5f30c191f863f088c8a47b221428c46bd843e4632358c6bd0d62188a91dc3e122d717b48b5523187c21ee2916c88f0a993c2e2f48f0aa4571d7c3c648dd89fe15ac3ae851911ba1ee2913c3ed22d548562f783ed0eba42868508f34a0830f54820520f8db61eea906c2bf060948062d484d4a3fb166c44284a38946145a8fcc6410855221e3f08886a1230edc848879ea3ef17c478551f18b8e1e3477d879ea0f71a941fe907b0f4147b68348f0aa3cf175c404904d006a02ac0848016a2730af41de9138a083175482051e18c8a10a28edc5d7209947564558868a3a71d7c3dc8f1f0f15473638f8608a36b17cc27c8608a367141407750418f7a41028bad091201545ae3ae87b886330c640f08286a29b190c10a513985b620dc46a879e8dfb19f437e5135a15a178c13c90c4a25714042ae5113855a1f12888c73b0f19443610d831aa1e70af43af821b063620fc4718f0aa1cf0ac426a50d3823e0c12866c6db0df14266352879aa12b186c740505b89f2183a822c3631f45410636090c4a07f236443b8600a06b1d7c811cf211e154046785873711c223448a1500b8b8e42aa7fec2f90ea11be637c87ba9fbf17d48364fad8cde110a7b5c7290ea53cf647088d121553cde2e387370f3d3cd639b88029e6304948264f29a13e1e7a790c78d1e3f1f6c4714f198bae4942787c7630f713c2e1f38f098ebe1ee2782c2bd01c53c0e2f9860a9dfb17443054efb8fb62352447c88f11cd3be633787f69deb213c46c4ee98c8e084276cc8d50fb61e42761ce2903c23aca742c52f0a563a0e01e8f169d0318843664e7d8076083a6fccdcf1bce1e146fc4e798c7a084273bc5d7216939d63408b049cdf175c0ed4e4b80d21112723c3ef06e2102271fc3f505360a9271dc1a5201538c631e8e2f8062084a70cc4812419074e01a8131037e074c2dc4e1780c2416a70ac7530e9a0afc9004e1381ce0b22708c51524c5383e38386e89c1718843a947058e0a1a2a704c01d08d64712702c649007e084a701c0370425368e20083ac801311f434240078012368c48c8f6b000e08dc81a492b8c9224aa003c9191ed600246d18007045e3cd2003c0070c7a4a02391c03b0e4538062fb90588e571cac1644dfb844e42041144dbb8072109a219c649007e10b212ac255075904fe219813f019124660038919000e0a646dd4dbd81d2142a6ddc6e9000d36d631086190ea5340614b82b294db00ec17f8db2925700fc21547f5807a489a04ac03901291c8e31e86eb85ea0852342c06921dd0c5631a841485471c74347429589321a7a120c2bf0689036e33284792365001e81f80091b46001c00c80db206a0a8c1208dfb007200dc01a8fdf1e6a39bc11782390c6a3dac7d6853b0a7e38bc76180451b7601d43f390c3238a408a120c0db206a0064005800d0012368c1208f6b045e08cc79a8fad007e00ec7ef8e6f04823dac31e82951ffa19640048da30092408c0cc822500ea38bc3f387e521861bac2b1904105ee035c1088281054e08741868376852b0c540048da300920a5403a43158012368c0cc9022852b1f9c86190f1202212ac0a39022848300246d1853b222638bc14080450112090403a87230fc909060048da30d0a00246d1853f1f5a068c81140db8032002c00680091b4608dc11f823d1ed63eb479a803f007600dc7ef8e6f1bf611b406d8ffd00960904761832f04460a0414b8e2f01122172120c0091b4605fc11283151c5d036e31580091b4611b411e8f35047e3eb411b8f6b1a0233fc14a91010ce638bc761923f008a05fc13782ef00ea08443f386472186483c8204007a07e00246d18d0119fe001c6fd80db04823cd41519035046e08fc2308f6b1f5a24ac7fe42a3889a00246d1868f05461c747fe845b202109060048da3089a08f411790351ed6199c1208ffd00d643ba151c0091b46488c88a8fdf08ce4042120c0091b46116c22a90111fbe1c7453640db8012368c12082a3206a036c79a822f04723dac7d6853f0d0b061476140db8012368c6808cff0c7a085410983cd0d0a3b0c06d8f6b04663eb413387f481b7019c06d47f58d0a3b0c0bd8d0119fe0b8c1d683ff06560df2342c0091b46062c0bf8fad05ea39ba151c0091b4609040bd801b1a0233fc11b823f047a3dac7d68f350546004c035806700c63ff47618e2f02fe022445a8e6f10d20bd43f6820f0252095c0e380a285471fd491f8617042a084c171826721d60eb41948222848300246d1801b1a0233fc1208ffd054638bc02280750fce1f943f686dd0d0a40d411b823f047a3dac7d68f35125701ac339923f0feb09bc177820e8d0b00246d18089008a1a1479a822f1ed601ac92691128d0b19940048da3003618f41098257014e12843428fdf0956404423e87f48d0b11e421442a38012368c00d8295206a14ec7b5822f009208cc79a80751f5a18f43f3821521860bdc82092231fbe158c811429580ca00246d182371ed60a5c13ac673044d0906004814b1b45089600d80cc8297195c025801b245e10d2003d03f0012368c6808cff04823cd411e822f0472007c81a8f6b1f5a) (q (ReplayFast.packedGroup 6 0xdec09f8bb102960e9c1ce805d188a0294670863b0fa633d4152828512a502961bd805d188a02941188c1c894f0dec0a580a5183a121c67092f500ba08c4622437b86f6129c5ac437b827e2ec45ac8045014a307400f8ca508b60dec63687f9086a08bc11e8871188a33843f48667103601d45fa818d199d1fe632b865f0cb633d46228cff0532493a1bdcb59014a0dea3ecc1c3038a01ac00b414b89b616942db84cf00362e140df81c502961b7601680ba829732340a58ca5089e136c246898e894f029409bc1371839052e26d85a50b6e133c0528c1d00362e148b6802d16b204de117823d04723114670813718d904fe0528c1d215e01645ac80630db903062db81bf0b4a071405f80b90072133a052c01b170a136c13880370b6e06fc2d281c50182129c267401b814a2ec43ec801b01ba311200dc13f16b2012410c87f9014a2ec411992fd18da18f43918bd3003601940308ca517ea05fc0a5931c80371fe43918bd30c7a04fc5ac801b0386071487f8c8d095607240c880750fce430c3f68e11015233ec12b92d894a7199434447f9827e2d6460e87f9123308f467040dd852e03723fcc0a517621fe429d8c448ff3307409f822f16b11f6609f931f16b11b761178c44827f029498c8bb08193070c0e292f2814b02945ac85ad0b66032402f805b194a2fd42ae9277199d032e2558996819302945ac84db0b6e169404e84d5038606fc0e292f5191a12ac5048017005e07245e940a5a502006c022808909b616dc2d2809d09aa0324636813f19ea032c86187ed06f608fc67086dd191a12ac2338415014a029c31980f304ae33ec3a38bd28dbb070c0e290f721fe113423c8067194a333c5fa818d01990dee11c8c1c827f03246369281003602241bd8299008a39049878067194a2fd40c580750fce1f948a086dd027d04de29f86670b5a16cc03593088193022494087f9003616b42d987d919ea4c2c0228ca508b6033442e88b5050221ac8d780c9026e2fd4033832f044504de09b87d48fb301142d685b303820dec336829910364c3c9278bf50aca329448c91b90a8e21c452987e90fb204dc03a47f9808a21a40658cf506f619b414c881b261e493c5fa8ca523722462065c8690ff201140658281261e329422d88b486f7116c2398467194a3384646870706f544b6896821526430bd4297531f88e2333a940cc45018a0e9c1ce92fd045e307431e931f25020a944a9531f850a4c769408cf4a6374c6c50189eb03e626f298dd31b147e07b44e6531b83f207bc4df52fd988a08dc6705119a232105206ec1c50382018c06e52f7837e070497e81bf03824bda98cc059215d4c5e2e783c30f414c56971805f18f94c4e236847519094c4663e898ea61f01ac13a530d8b5a16cc985c06b0ce64404984c44b260f27242af5305984208f46725303922a25040508996a60324bc97fc91503de260a97ed2fd120e07dc48d52fd83fa07bc49952fb969211745a852f98c6e1a2a97bd2bf130d31f663e92f708a611a464e4c7d98fa322422e8c84a5ef4bdc65052e38c8200cc24292e2a5ef114466546e78d2a1b9a97ac1c3038a00cc00b52f38062005a079d0c30faa03cc20952f18d1a157a977c15f0365435e86b86cea5db38448f98bcaa5d7199c344474780761d1a640d2eb08da11cc64052eb969a11945a2524980a24922974c04b086d4b9e17f8130a4f3070c0df85a50b6604ac93c8128a5cb0cc43b552e3898610a2970c1c3038a005a96fc28515394b763bb8c22a5b74b6c01f803316714b6e5a2803118114b6617b82108d771abc35d8622a5af190431f852a8d371e5c34d85b8a5ab177404b808f0b720e5c0ed52d3a15a00d48d852d183fa07fc475416982c605a400b52b98a0214b23a3c2ff25711d063a087470c454b3e1fb85f702d6079a966c61f0c2e1d4a965c3f702ae078a964c5f702b20792963c5f702b2079a962c3f702ce078a961c6450fea10ac960c0b303b909962d785a90abd097e132838304bd4afe48881f112514af623384651b3d3f267e48d7908e63f7295dc3d70f5d4abe27f856d0a3149862f19260a363178c95750a9a3620c02784c5e307ae1ebc38a87b29a93352479382371da90b7e15e8f0921520b7a95cc647042d4ac62f192b0981f04646075293879e4a4a899c5bf207e44ca913c5ef244d4ade08c852ca2bf05740da4e07a2be381a888c7b91e3e0d8488852b58eba4932445c88b11a23cd2959c5d720f14ac608b92af87ae4132263c3d7215a131c3d8425d8e720f04353879d11aa235c41b882904b94ab63e3860a96131ce439d8b08906720f4419528f8baa4a3a955c4f30c1d4aa62e090aaa54f142407752a587e20aca951c20906c619f42038ee4a54300bc03f529f87961f04723529d8796431294dc3c506e6102294cc06304454a5e0508260a52b3af40f08e2ca47b48f446a506187da41823f0c7e10f21418e829887387d2418a170c3b904120d8c170459590e6220c258859524c94a4e08b81d48df3138437c52918c86084a705c63f1c161b42947c7c121894a362e587a0a5171cbc70952898f1a3c7c3dc527f813a49fa92ac067044521161dc82bd06a2082416b925504c90e3632182108633086c1f281bb071a211441f883106314a1e2e88f02a50b12c42c8860084bb082412e928387160b6293fc0f103a9) (ReplayFast.packedGroup 6 0x10d609b8275019202940d583a7073a16942d9881b117e14b421a895708fe42bc4c791c108d20a946728c41179e2eb4142851112a9255e064881b038607144ab898f138301e400b495788c611a465c48bf826e00cc453c47b00fd206e5ac8c14886b10d46184275826e42bc09b80a504ea2464329c07925c109d609b80a5035206ac0bd88a7089a01e44ab92e3029616dc2d685a50b6609d45ef8b95183246f45e08c15180203840f085430ca622fa13ac5b30b4a14b42d6855d17a62d6413a8c4117c630d45e1865101c2270213ac1c1103609d4118843517e214440f0854314ad255e2d685b30aba070c0e2848b21fe00045d88be304622fc2453c0a5035216b42d9855d026e070c0e288a7131e31f497190ff0002206c5ac845712ad04de05281a900ee016402e805f026e263c98a89db17d62fbc22b8be893b702940d4807700b2017402f8137001606ac2d285b318fa2ec48fc91310a5d229e6208c35187a0cce22e898e826f16b42d9855d074e0e741d181c10c6e073434682a5069604dc1998c51172e36ac61a433386662e8c6578ca9193a0a1418b854515290cce2d685b70b4a16cc0e083331a122ed418b854703c228d2199c1c102de2eac5dd8543062e2b520b7c2852496289209bc5ad074e0e7415285b30aba2fbc5c98be317d22fdc5fd8541050a2a82052c0a50386070443388a717be016c0b78333184a276c09b8c190ef630524edc7151851229e2d685a513b6229c38b87150c1a29324edc0a5074e06fc1ce81c100b2017402d8b9317c608c45f881cd17ee0a941428a25138e07b44fa48a7814a16b42d98137114e2dc45d3833313b6156a526c0cb037e0704506c91503da24ba4edc0a5026e229c5b88ba7065e0ccc456886716b22efc042823117022d642db81bf0b5a16940e0847f08f613443048957086a12ac2ff8a0d149a07b44ed4bbf98821dec6284ba78b5a16cc5f88231260e2f8a5b8c1c30b5a16cc0e0816f17e208c45f189c921821592453c8ad038607040b888a716e12e160449248914f06fc970802f177e072448a413783860e741d181c10c6e490409b81710d12229c333834a914f0df42038bfc90cf00c40a541378d1e16b42d984810ab50296052802f037e16b42d281c1114e182c09b840710cd2db638886370da1229e01781370195219e89e88ea826f06240be8bca819707040df9164814b01ec04285ad114e029402f805d029604d41d3839d0b6607045d88711039a121c15292790aba0acc09b827901962e9c4338cc0819716dc2d284d103822e145cf80cb16d9219e142886697632ec40e08b8517a72eb41188b96976307045ca8b8583c224ba5accccb046230f24abcc39046232e248cc7110d1d219e47d89230276255a052d2e3010a01ec244847f00ba49e409b814b0b66169429685ad026a157413a84351036029460a82311995206e6508231181510d66048231191109d65e782311781052e1399290826f16cc2d2852d0b5a04d42ae8c3d186a30c45e180a58a8614440c189e28037029400d8cbd026e2d6423f8ca5091233843288ccf089a070c0e0814b10b6450406f877b17ea33fc3c3805b18da0ccc0d4816e8297029400d8cbd026e2d642448ce1199e052c6468275183a18d4015844d038606fc20b91c50a1a2f4c017812b035610d209bcccf026e3294025814b191a09d460e802b014a11342d685b310362fd42ae818d00ea02940378137029612446528c8d089a1f9c3f290c3228247cc4318cfb20e233fa40dc0a500de04dc0a5849104ea30741178239188a14fc6364137826e09d60a58c8d014a113400d8cbd1036002c00c803100762d645e98867194a11f46678ce10332216443287e9046e01d4622804504ea0a5c5d84867999e206c0188b59009600ec5e98019014a11340cc8075003632f440d80a5006210bc0a584910e3a18f45ac87e52282218c9208cfe9037219c536881b19c2006c65e8ccf10ce052c2d985a50a5a18f41ca821505ee31b43bf8cff0cc61c9c344874d0e324312433c01b197a029440d8ce109122d6423e8ca502963234667863d089a33ec8f9885b2282218c67f86630e3a1a2240dcccf1036219c5ac8ccf226210d2433c67710ce32943ec92fc90cf052c0378677014a10bc248414b803632f48d7801b197a029423b8ca5090a2d64025848319c21944667844d038607140a58c1d21fe24645e992fd00c6019c5d8886717e924660a58c1d007e006c65e80a5199e120c67081c3037e1e0467d852925cd206e3c08cfa886b1e1c636414b803632f4052848516b2120c48c40a5814a263c21a8bb100ca01640a54435931e029421a8bf500b601a40a54435a1e22d6409a8cf5188a206c646801b197a06fc1ce83a3038210d40428b8503c2241c0e48bd3035631b41a0830f124d46be21a8b84a1e333d409a80a5018a01bc036881b191a006c65e92fd0cca1c749014cf5931e0294035805d029732940a58b589037263c40d8b5908d6333a40dc0a500be32942288cce8ff31c7427c40a5814a33843fc8c8d131e11a466747f9838a070c00b81c5038643fc60e80a519c200cc11e8b58894f11b44c74435807213148b6437b88aa10d2052c01b197a02945ac90f1194a263c0a5c45f199d04fe15282b2814b16dc2d291550e3a23fc26b84f88037006c5c2814b00720dec253807f094e))))) (q (q (q (ReplayFast.packedGroup 6 0x243209fc0fb01f223aa06ec47701b7130c87b4047806e194a00fc01b0146007c3888047086a036c4ed80dd12ae1e94079c4070f8d03769088047086a036c06e80f3045e31343bb8c5081e74b7461240dd987a08bc60a40dba422036c36c843504e6052c0058711074e0e74857813e81b7073421a80470c6e312452b8cd31a1208cc1398c7125b21ddc68240478e2218dc97580a3008e2cdc59e8b510e2218dc2d6839d074616cc920855f06962d9418b854515a9011e0518b3d008e036c4ed803b0295036e3888637038616b42d981c12482069c06d9279001605c4529855a81b7028c31b80da808f028c59e87110c6e011c06dd24116ca458c051863724822d9432e8b510b5a16cc06d868f039a2d242ad844d16ba015c2a091e310e22c7436d881d0ebe0872066c03f0295011e38885a50b6614b402380a30c6e1a2430f874d0f4a2da2023c0a30e2218dc920916316c9007e00d80a301e6007c321814b04e600ec01b92d9003200fc10882cb008e03345aa8b510f022d82066c0cd01ba2f3c5c08ce919120664288863317ba382206ec23726262dd45e18c4d186247cc0cc8394819b332c11b8c3c808f006c00f864304e6084416580f325b2052c01f803b0032002c01b82070146089406e89c9008e05fc0668bad17562e445dc8b9f2626051c8f9417f97e22fbc3bd8bfa819b01140668ccb190a2f2c66b931302fe453c9764147a1960412066c14717b203345c54147828e1dec5e74147819a1dec5c040cd808a02244cd8c890f02324a023c01925b62d445998b2d166e2cc408280e10112013446f401f81e6028c45f801f16aa03340238b50819b03cc05188bf003e2d5406e8b3116a2089459b806b16924bec32882f105022462023c9c90ef62d9200fc0f3014622fc11289e5028e332c023806b1942117c0318a4d1832007c0c680cd260a1c0451a404781e6028c45f822513ca051c60c801f1996063402385ad0b662724676855f04ea1f9403a844d08be11246504275a282218c8688ca0844b070c2d685b30382019c400832f2202156c0bc4147847a305405188bf01e6051c13a8bc1033211d4294800b007239045b99305044a4c346054225844a1b9c5ca4529808e08f460a80a3117e03cc0a382751782066400e84750b6e16b42d285b30fb246f4328922f01bd09d63208c15007a1f6413a91f9085a130c24942758a521e046114147847a305423a88bf0b5a16cc9858491131d03ce05180f30197051c06589c0828f2d0413a8b5481e7028c34582070c86052c139803b006e006401f8211059603cc38b8d01028e4b6c5a08b33165a2d545a8819b10b20e562888bdc828f1f9c02287ed199631a46448bcf08d6068c03a87e910ca051c25083950da51fb60229313047e2f1462c8c650332453c42c4395872a0e8c18287a519e208fc63c40f38d16002c720801901ba03ca345c68b16aa2cf411a8b4081e72a540798c61047e32e2079c0f30fcf2eb411f8b9a81e716dc2d284d1037e01143f68c69170232245e780890956119c0cb8a0900ea03cc3f347ed8b6e169426881bf047e1fb254ac019169a4b6c5968b5d09562d5437a8c811b59276e4ed8b39167a08b45a04a57989208bc6104957985208bc62a48bf92ae22fc5aa4a4d975a08f45ca4a358cda0a648cb49e597e208f45ef491981462cdc5a485ad0b6607049278b650aca36aa345c68b1231276e4ed8239046630024edcc2d045e30124e0cc69047a3012065c23f0195255e4ab8c41045e30624abc237047a300248ccc69046e30b245fcb3d04622ce2345c23f0466310213ac23b047e2ce2065cb5504723062051c0cb131e028c052805d25ea439463e413782be06c2052c7110cce4be2051c0cb0146219c0528137123209d2065c0a310ce02940e185ad0b4a0714345813704ea122430488bf045a30540d080ca917f16942d68609187a06840e181c50197032c40dc07713811a2e43380a300ba10d434546e7838a070414b80d28d17070c0e286e704761a2c66546e78386071460a868b8342270447d40a3814a1b9c02e92f50d16206c4c780a3117e122c345881b131e028c45f8c5d040631c4634864f0e2e0adc15c8281052e09e45cd8b8516f122fe2d685a508fe182497b481b98d2017497a8c5908d23192051c05d25ea31642d685a50146434423f87d90c123194630802f00f217fc5e292b913c9028e226839d072a102438a8867180a017497a8c590056080c63881bf18ba028c14b82a7173622d443490c3062a128405f87eda6062de2051c867180a017497a8c590056080c63881c50382034c15992e11736095c13c802f116a2de45e28869011207243f680a28d1716b42d286370e22199c345848918c2182463285ff134d1b9e05281c503821b9c82a8b9a8dcf0294433813718d230b41d381c3037e0e740e280c5117e016c40d827916f21b9c1528c71050a242c0e48017005e2f12373c6370b5a16943e984890dce182415392f690371c441d3839d10360aca45fc0a517ca07841d1839d068203140528867026e31a461683a7073a0704493821b1246206e0e682a48ca7190c13e821284eb30641168c40826f04dc11d8235180104de6028231185902962d685b3014a06a409b827513924bd42af84350ca6112498844358cce486213ac0a5035216b42d98275086a18dc24092f11c31) (ReplayFast.packedGroup 6 0x91c1dc87d68f3b1ce43ce4139857a0d4c09c525d801a005409745f98bf216e258ad1b125a604ba540cb150d4a2a0258acb151515492e1ea83ac89fb176426b84fd09a9492632186cca45f1d842b5878ca433005400980d689fb106427e521186a60c72907d0d5232214ba593c73b164d479e01a8128959b2b348f38aae959b0d841aa8acc829b4b1c3b64149802a003c05d4005829a00140a45203877a2cf210cc38b057608628ffc13d21ad47d61628344a3e703ec39d82daa3e3199431151e786b22aaa65ec3f71979474e39392cd0ed50a262828503059108661a18219051147161c582cd04b5435e1f3876322f21b9a622c63f21ad10d69658157188a10d2147c63d0429020e148808285170a3c1c4828aa37f427c8b551bd8c721a2430f874ea37300bc09451af8c2e1d3a8d2c0eb0591013e01f804ea32f18e43a7516580b2035a8b1c00f002601ea8a7c47f0ab944f601b8035060132061e88c8108112b763af8adca26b1c6c3e650fd82f206ba616d0d1185a02f2095c00b025543c61e88ced0f6543961e88741060a00ec18150d18022002c05e50cd87a21d242ed87b2a19719f459650bf805a475a857c423024e435262ac3f918a942369658297086941f61e7907c98ab3154068805b03c5421e708803106010c562268314a0fb045c67a9292a0ab187c344502b85561f1258ac6ab162940462c6854c9e6310ec2494f15849e02b48df4f0f8a0238ee20c90d4919318fc367484190822322708c30119e2084a704d19d04c5380e02c91689b5b190c3674dab8f2e47d26b0c5010bb210642954d598c6e1a240b3c61d0d9d05860b38161002d2e4e3ca8b929aa3176487e4d4f8016035a69ec00d00f53206640881c9a1322b401680110171341639a87d097cb17841e78be49a031c9c348874c99ff14242dc4cfb8bda1d8c373856d09fe04f49164cf599e2380c1804cf18602191c18247a3878209848ce87a296b30afc5ac4ced8606190c5dc4ce987823cda670c02f0255335e2ef86bf0f650a0e1f19053107a0a0c0714cd380724652667c5f703d50a361f586db051933061f99058997b17dc0b581ea995f19bc3b54ca98ec213fc2b581430a9931166228344994b354469e823b1ab1327662e82510689324e2d885a30a5932362c788830a31320617c91b098fb178c85682790f6531e6138830098db056c35e48a987c622a2634c3f3081130d63318c350ed531962d480ab013531862d186e095bb1d7456e4c5d857e0d0262cc1e700c24162090c3cd024202c40ea4c5580f622b401781d498a3233c82986e6989b00b403e4c2398463582624cc7b19e608ec6154c458ce2018c1134c4180b2461a61ec50b0b7130e61f5916a986b186c3444c3180b605d2616c00f02e930a602e8250984b0174114413982720c725aec5dd16b9308e6a782311b3d30861608302983b0edc3cf45938b261ee2141c2830f6d30660ac81b08b6f16dc34f4c15823e0c1a605c36f026d30261cd827e8f631afc3d84c018b3e15725fec05900c206ba083c24f0759040e0ae843d0ac1000e083800302052fee2cf85af09ad2fde2578f7297eb167490041cb8f2e09341d6415582aa072a5f8c05900fd2eae05b8baa97c7053c8d94357907a20bc10d835717c52fbe0db8f1503610c6e28091a485070e2c141831a97d7070c160907e977f03445df4be98e6e16048f84be582424b02103c20706012f8e886828787160a1a5efc73317452f7682c808f17152f66033822697a71d341824bcba17e1ab25e2c10f0242005a5e1c16903cd2f061d0839306052efe06780169777079c846817497730c0c1828bb18076084a540c6a715012eb61608016975717840ee4ba7812e023c2684ba3823e2d924abc5e1079e255c44b904d10fe1b5c0878016818316942db80c109a92e7e01c8494973741345ca81da972f08ac1d640c7806e031a5cac03501792e4e16183ac96732ce41844b91875a09343114b8b83ce416403080d6970b00e42164b79802a05d25bac72d0c45023624a808d09152dce02e822296e30e2c1444b698832133a5b2c4190a612d8617183ac96bb04940ee472b8bba1caa14ac24d05292d661fb83ac9693093434f4b01806e2c025a0c3cf12ad2cf6352928c96730e8413f4b3784fe092415b4b33822e0f3c0ee46e1879e413236fc6df0dc2188a598c3eb21992cb61f391d290f3113c43c4ad5837e4b5254ac5bd24c9295e2f4901090bb014442e46d7801a1b5a329c6450ca5294e1f5920e8993179c264437b80960dea526c501256d09761b1825c946b0f5489a4a0980524712380c5f10e011b9e1f386e6862b00ac18a49e58c8e4b624edc46b23e527060148e109337016c71d49578bba3cc248cc3f31d9d237e1db907c913340ac3ba877d0ef63e6a44bc1bf113121fe0e0889685e30f240ec42ed85da0bc213ac64504e921c61e5928e903b178c95d4805890e4972224c06b08911fb61f992c68fcf4a0c12d47e58bea182a3ecc1db25a602f2395d04d03b6023c86d470187da1ee2373c5ed1e1d19762e984f30c0d194e21285e1258514a61e991e68993159c843443582ae0fdc1a043a7876e3cda1cac03d0a4e47e2190c4bb099216e218fc321070e0c7a178c0e70e5509d601e887e844b121c40242118c7e47fa0bfc1ed03ea246a0a3c00b088d04fe09f88f301ee)) (q (ReplayFast.packedGroup 6 0x4f4e63a878118cd4d4e24a84469c93008472447738f2e1e549a9433f8f2a19c419f8772a7a330fc3cb85b5075616ac2d1877b18a645243238781189d32be3ca8caea79f114c4e053cd88de2d4a9e5cc950f02321a9d3c797274d4a363ca879325194f263ca879319621dd4656928d85ee4a329e3c71916d547c63cb879523e14f1601b8271230536b638b8daca7871e5c2da83ab0b56168c64b914918fd4f063c3878319b14efe2578414a77b1c7c3e34dad8f2e1e4c6d653bb8f2e1e4c37786f116b636b61398daca77333342308b52a76f4edc5a98c9f08aa321a9dbd3b7168e117c63f53b788a211ac5a553b58aba1db29d9cc6708ba317a9d8ccc70efa318a9d7d2bf1266261c0f7891aa75b31ec3be8d14a7374e749cd53aba75611642328c7ea757326c2298c82a7374e6c63353a9a752114c22e8c86a753327c2348c7ea30318248c053a78cd61bb29d2c77d0ef6319a9d1c6170ed14e863cb87950c92188a9cfc62d0a1e12a4208539d8f0e1dec63b539b8efa336a9ccc62b0c52325288cc92b09de10ca276c4a90c5e4464276537987964de29bdc5d126f53b9602e8ee4a72f19149bb5395a72a26e4355899ea72b1aa435389a0a7270f240ea53918bea0fcc0f3538f8a8600123ffc05b005e1ffa1cec3a3073a0d029c6c2d105a639c29c5c49909a94e2602c807ca70f09c470240c784e2031a8acc65f22b14e16015820a94cf12bc12c8a66a70716bc2d0852a950f2a1c3558b10a70317cc8954995932a13744cf537f8bb214aa4c6c4e31319089e02e82268257004c095537d878a4d2c204537b8a56169c3054bc387e62f0a9bcc7c10f5d4dde2e89056a6eb173c30090bb100522de96b86cd0f2e22da9b9c2bd23fd1e7e15f836f21a512964628c1c870b15e439b85cb09fe179c937889f1142220c46885170f3e1e6c1c284a50b354dc61e587bf0f614dbe1a783fca6db1994221536b8b8624529b4c3b126cf0d84931523da0161cf491e4c7d87aa31f2654c5ef19514ade2ee92b68daf06fc36b4a7b876a29ea9b2c3c918d12f8e0868be2a22317443f247e787721f9a46ec5ed11b90b7e1f382de8c27113c3094c6187c24442177c1bf05ea31841774bad879e2f145d6830895230f9c54853639ae211946c6536186061fd4180535f87821e7a53dc3bf14f5281e0858a06a6bb1914216535b81e206b29acd25912794d5e13a8bc0a6ab004400580b8a6a719cc3114b85899a2e129a8c8010ab54d3e11e822f1eb1094e129869e91db23b42135341a67e35c49a08d8ca69b0f443d952318bd248c29a5c399071e0c0a9a4c015001e02f29a3c5e30f6529ee1e18a7aa4d3003c16081131c212d761e78b5c82ff17ec0bf484b8a0a49a2161c2c310954d162368fc096b307045ac5343978a413299fd33f1f9611547f6534188a635f299fc46108da3eda99ec6430da9281e2848a06a67716fc2de8998a673057c62e5307a60e248299bd0f7084a44a43228306a66b178c856808f0fb1472e31f91cb0da94cce5dc861f0e994cc631c863d06052bc631d842a8af715ec4e7857115e115ee2bd856713a12ce621983029417170c2df85bd141523b601f8b3882ff05fc47681fb120d05fe0bf81f111d54cbe1e887410f654cb62ef84cea657178426753298a5a14bc3a58428a4d30b049344a078582281a507c5c10b8616fc507484b8e86212a069c00d0016034a5c8c3cd17214c9e3a1852e97ef2fdc7c653259fc63ffc2308d84a64709d4181531f8c8210925c2c641170942a61e690a893e70ed41d983b713e5351e2c28d46a63b261439b898a9e8b017c772c03100fd351e2b7857913c52d8649680a1120d0bbe1778b609a7f06940f34ca59a8e3b2469f8231047a3292764cd47047e08d46524d3f9a7e08dc7644d479a8e3b94116823919493b967a2822f1acd351e7728ed30466351a98cd319263a08c411e8d56a63b351411b8ed0a6333c6c6c6822f1eb54b46968891103f623da98ac6450e992ce61e68039007a2ce2989c3a107260c22988c1590ab94c36030806318b94afe95f81fd03ee241a527c5c10b7e293a4c8c5790b062642985c61f0c2e1d32984c6810f211e8e12387370d561e8a983d259126d44361f1910ca60b4c140fa81ff12514c1647681f711ed4c0e182872717a733c45e952fd87660edc4a44b7980222de297dc013001604c2931c3e120d245aa412d263104a294a419c83305b537366e681c91ca9404680890aaa5f308244a252f794a6427c59e52f5a13e1e8210fc15b043e0d1a979d1a31cfa0752978c33721d54a36323874e964f4a345938ac2a51b1ce49464a4d8bba293296dc5dd03b534f6058811503a90ce619c92da81ab016469e80d49a9f00346a752ed801a002c06a52e7806201ea96ec0150026034a5bacb750b714b6e075872f0591164e8d881090b264b2a5b8c21b06b62dc488652d984462dcc03381aca5ab414c44e52818bc2045494052c3a0d21b9a1afc35f15714b0678f878ea5771ce459650658dd2411a145d06505154a960a190d6a523057402c81b4a1e70d441f590f2978717dc5e14bab87a62eaa947c2311b0d4a3639b8abe9dd34a9420447ad9dd20e343d6479d8d4e1e72941c3b105b5237e35388dea50302cc0eb4593a5a62efa141d0530b260a0a93cc8390e4e46ba8a4c66f229149de3ae902ea4cb) (q (ReplayFast.packedGroup 6 0x45045fc88431766027c623408781be133c021803704e2021c3c18c6f080e0aba043c281017a460c043885d1765104e3cb87950c4505be3cb87950c7a188c31e80430f2e1e543c9866702de1b341028c47108621a48618b01170e009c2558413082a1434319874d19f9081625486f3161505be31e80430f2e1e543778b25095212ac0b780470409018e06f84cf0f2e1e4c0318c8b0c7a2c2464786cd0e1a3262584c0631916037c641879716121bbc379916119212c260318c8b0c7a037c64184cf00861e5c3ca8b09164b2c2c57e86830c45018e06f8c83099e010c0318ba117f221ac43e86d5191e1bdc3568c9716e62dec5808647192a1e0c62d8b25190e2d1c11b8c3296e712b427446d58f2e1e4c32186d4964b44c49e540638b56018c62d823f046a2d1c6198059052e4b9c5b9906d01b1018e33b80df085e43245a382371866018c4e48b24a19300c402c848b00fd2fe60289106964b1ab464b4b09895a2c045bd46d584e61b52512c27102ed0dee3cb879306f61b324d9c117017d246e01393be86f71c3466442058e1a2e3a0b7cb01170d04163c08a2481bf05bc0828c8b040a10bc06f84910086168c3c985b101ba14ac6758b090f0a143c3bb8ab318d633bc17a891a820b037c102842f0f2a16ac2d887810ef603745b18d0f046e231c62740df81ba08140b785a30b6214ac06f8c8b19d604143c28c6a820b143c319842f008616ac3c985b117da2f44504886121920dec2ae8bf30a86041439c8b2486f700c44d940df840a16c42d1852b0062010c328939906f6325497280df17f226cc1bd8a2504094b960218869218628248eacbd717da28963c38c7486f71e04102c205144a0dec8aec78318cd21263c98848990f1e5433892e48fe321a486187f09237322c5e889c110b6450448d86711086310a48dc7950ed21dac29b833122b2310a102c91b085e010c3ca85ab0b62321c66d928d19b208145e686eb0c2e1da48b9876a840b10bc3ca85b10b56231c61f820513812fb601882f503562f9e8b1812e944b336406ec64701b9246e1bd891b13c71dd49ef49798f261f1248dd3a506f524063cb915c90332dac11b8c568fe3344c64c93cf17b51bae01d86ea8fa71dd406e8cd88e1f41ac3e2470598de08fc5ad437b999a05be31e8dad0e3a1a2433180dd02de0dea2b1cd0510b50dee67e8cd10eee001a0b7c5b10b4618f406e852b02de36b438e91470d12198c2b1864d0d260dec64a8c87192e18b4431872523a90dee31e871d25d61e4c1bd8cdf187e1f1c203823318cd0dee31e871d0d12198c32692eb06f6313c3828723046631d21bdc9db10b645041bd47058b5610bc2d8855b00de1e4c6878d1317ae15043e385110332278c20381b68ac7010c6488cd519ee342c010862f10c621a486185631412341c5368bd482df05bc361c489054505be31e93c702de2d8c344866316a61ddc5b3416f8c7a03763ca879314da324c3a64043889a0374021816f21ee4eda0b7c16f089a1b0c702868f04e2197a361c6c302dd1b9633087048d87133c2da85a31b5a031c26b44cf8b6a168c2688047099d197e2da85a30cbe3814268870f09ad197e2da85a30d861c7426a416f82de010c06e8b571946117c9dc40a983920644054800321921fc20b7c0dd008605bc5a5845d16a505be2308475193d05169688901130e07e448d404381ba00c4021828f009e05149d48ca2828b0374021804f00620a3c10a8643041e0e7c9f180590b56016c0f585b50b4609c426b816f08a6338c5d78bf3170612bc0a2416fa752322a021c39f27c601642d5805b03d6017406e844d07520e942d880430cbe1c2c372863d0d1a1f4c1a58565054a20642278ba918762fb40b78cc290330ea41cf82a50b5607ac6198ba117ce05bc648470ba7b243da372d3ab27c1197e02180dd0cbe18f432493ab1945197e06e8867008600c422685b50b46084c13884d521ee4eac6518f0d1965010e226808501ba010c32f93e51945197e9f180dd00ba30dc11a865e80874f8c02e804308ba197c11a8c3e8cbf037422685a30b624ea49d9892b22624c82021d3e3073e01642d5805b03d6017402180dd0752168c3c993e5175e310c5f986e505020a94385865f18d60bd41b986e10f8e182c9d7465f8cbe05ec187821d103246b40f0938f19991b965f98c43073e16ac3cb83a50b62289438586e5056e19a41b9834b19de15946358547062225e2512cbf318862ebc1cf85ab03d6339c14281e114494f9622682a2a7c700c4226807ea7c3322c2278cbaa79b11bc22b8ca281bb11349e68f4501b94f662da85a3019a4e1c26a53cda79a4f6c9ec8c8b0b56168c3cb85b5075619248a48cef0ee6310c0278ccd27c21ddc67553e185ee08cc63553cda7b211d464393cd0eea4e949efd28d19b14f362d585a30f2e16d41d586492777452466d48498e3e1f12356c77d0eea316c9468c948cf31a4c37886ac81bb4f6c5ab867927b22d1c32493a10cd62d7c2d585a30f2e16d41d5914916ce1934226803f27b62d5c9e68b4f01ba4eec5ad88b10d2621243928b63225e1df45a153bba74219ac5af90f70942381412b93db16ae03745ad93bb24654f669ec846d089a11a47a28b52a7bb1e0c63153d9a7b64f645ab844d1e894f6e31e91f0a7b311ac66653d78f2e19ac38586e2a7ab1b8c67b53c1a782) (ReplayFast.packedGroup 6 0x1e5c33586230c8e011426d84cf0b4616c4295816f06f6336428a820519bd0dee3c085111a2608163848b1082df05bc3c091d482df319c5f68bcc81bf018c3cb879516ae2d7c33580df0c45018e022804300c62d5c5a3816f165e421442f887d0de62dca0b7cb0101bf191c5b1878116a5031e15292de80c7018c06386472796011426d80c70c8e018c36c86a10b56168c3c980df0e4205bc08284070c121f220b7c5b10b4614ac02284a90c9e189c34984db099e010c3c98cd902de10442b18b1282df14545e68bed22b9037e06386470b62168c29580450952136c26780630de61e4c58b8b1101be1cdc66c40df808a136c26785b10b4614ac588850f0a224752063c0630062084c138804b018e00c410982570b56168c3cb85b5075645243138045095219e445990f5210a2e343bd87d280c700c402286f30d26010c645862f0952018c1098b0104ae08145c140638c8e33ac0228c8b095218bc34984db099e010c2d185b1199a14ac9cf885b00c61f4432c86550f0a310c6778c1118d5018e28787930e6a2c4a022c04b00c61394022816f1946037c5ab416f8c7a4f6c5a584890dca0dec655404589ca018c0b7804b0086011463f8ca30c5e18f430a8723251a2f1c65689c110b619b465987190d1119b632686610cc632ac65886930e4a1f4230ac04b18be327c30a86630efe32c230ac63d0825011627293db191618546358233188633349ed930f052e2ebc02287730c8e33ac63580210086068c90f461580c64f6c2728cf30a771e4c38f80f289d3341c3c08cd489cb018c274853b09ca185411b823f185e1dcc32393d28c2b2d0c3c38b528a771394946853b0c2a1e0466d8c87187e08dc5a9461596c6343c11b8c87189d14ee3bd89e289d313940258b4b09d208dc61b8c87279113a611f8c5e89cb012c06f8c9f09ca1e1c62f44e5809644c43c08cac86f700c436c804307520e7c7728bf1186e2e941528285153505be025816f1b5a329a177d161195505be9ed816f1b5a338a0b7cdad19a21e0406e8cfc81bf11fc7a240c78d5a4f0a031c04b19364f6c65d80630096326c9ed8cbb0f2e16d41d585ab0b46191c8a4928d276101d63cb87932679018e6628781196d012e06f84cf00c6012c03a8cbb018e331436a816f05de2dfc01b91a304260dec17a8bc9279e216c8a08043278a2ea445a8cc321461c24664437b806e084c8d18397074a318c678823f169e26cc51242ef81be133c031804b00ea32ec0638cc50daa05bc65f865100860bbc73e82f527b90bbe315891b21ea12bc66285a30f2616c45e485330a2a29fc58986a30e6a18520b7c25700c6037c0258075197618ac0218cbf02de330c34986f104e22dfc25782059796246a0b7c04b01be05bc1388b7e82df012c06f8cbf04ae018c03a8cbb0c5610bc0218797004e12bc48d885f05021fbc61d8237169e43242728ba8818f18ac02187970c8e1b545808cbf16fe12bc48d885f116205bc12b867919860a0461d8237046a031a0b7c647042627940188c63047e2d3a063cb4f2262318a03ac0df0096133c31e837b0c7a012c03180df00861e5c3ca8cbf00ea330c32b86930c46198c3338cc7187605bc0638b7e82df18bc48d885b22821f443ad915880eb012c06f80750e06332203ac79722c1012e3cb804b00ea198438386e280eb012c0318075095212ac0b780df099e010c3cb86d50e120a046718b87188e09c458093c5046a468c3238bb318de0bd43f88bf882df037c267809f170e428c58040758096018c06f84cf00ea05bc04f8ce31202310c31780432146210c58088691706430c48d416f81be01d42678b0b009601d448080df099e027c3c986f7188e340c11a80f318dd01d6025870900ea1bbc02580df099e10bc0218797050233cc102816f278a2ddc11b90c9165d05be1d4839f17322dbc11a8271173a468c17780be80eb1bbc025870919e61e5c025828100c601d40b74281853219b4376416f81be10bc5de90c91031021e26786d480eb014443c404b81be133c043804b0daa33da025c04b010e018c021862f095201d45af8021082a216c8a0816f0e3634320b7cb5f19ce194411f823725d231cc625875d190e342a03ac0630952012c377808701be133c02185b50b56168c2d8807519ce05bc5da820597f221ac43e84e882df05bc67340758dde010c3cb87950c7a2c92025c08701be018c267820519ce18f404f8cf7095218bc021879316022e24013891b10b6217c43291410fde1fa41408b5f009601d442e8bb70a76312c1198c730e4606445ea485d81122c2c58686a7014d0a0631e8b01171216d42d585a30b6238c412b8281176a139604480a6850318f4021853b1896015c66a91e32482342a102c063010e037c267809f19ee12a437b8b0a82df19dc06f842f2191021e06f8063099e05bc0438205013e338c37a8b0b01be133c031842f02de021c0218205013e338c37a8b05091e168c2558b87006e02f61388a25041e41e405f409f8f2e1e4c924408781be133c36a86ef01be133c031842f02de010c3c98721010e185c580809f19c62e1c255908515fa217c247887d0062139410985fb055a1f2204fc06301be133c2178043013d021e03180df099e10bc0218087013f12a42458afc810f018c06f84cf085e010c67184130c8e33f40438b870956421457e885b091e)))) (q (q (ReplayFast.packedGroup 6 0x41243bd902c8e174bd48304707a57a3f220cbc1971c691c1615f8e108e072654270898c8ddb1afc93046e586da1022371c5c90dab1cec84446ad8bc60f5c93087b10d821f62351c7bf0d824a72349c67d1f4119e61eb81dc8cdb1cdc848466986b6086c7a546618eba424c380465f877a45d232cc5f7262119562ed852c8c9f0afc1b683ef0681190e88f86008c5b0d9c93146278b5a182a30ad09f074d158e7d590330f0e408204fccd1013e338a289c4070c1d13b615e92a489d317cc2ae44e587e63802267c7930f8d123e2fa84158bae182a208c5d5247d0dee1fc92c68653167482642efa67e117c23a846b1f710a7e228845d1ae50a6e2348d7e85031e643e2420586de4ce20b7c3f903cd05360168b9e800707240c9800281bf0ca414d40dd8c2e187436840c7835230c2054c7490f3d02561e086a70b821e82022cfdf0299010e29691e10a5d009e3be8ff2804317549bc401d804e007465b80212742013c0228c6305ee33143c08777008501163bf87870087331c3318cba803b00840278649003a0bdc0228043018e43dc04a88490152197c34740c780420074022804f05ee031a021c0430042013c00e82f7008a41ac87b80c7890612149d080c70efe1e1c6778b570ce208cc62140c798d62d0c9ce8671046e30ba054cc7b0f0e33ca022c043008a41ac00e8021009e0bdc63390f7090a120c5a9823f199901164248cde803b008432485a30f2616c402286eb0a5e24ac88c843309e200743e28cde803b00840278e0504ae011432486eb0b4616c4297911912561214241843309421314278801d0f261e043e28d12803b0b2c5e88ceb199a2d5c5c18513003a02a2022c021008a24ac241804ba782012a022c021018e120c02293d318d5011601080c7090601143c1810519b1036e5b38b530a822d2a022c04519d5031e010804f072e0e94182811f008643dc063804b01b64e6c042823f00424e843388235167d036e3c98c7b0e3e1c3a063c021009e0e5c1d28305023e036c04293a10c9a010c9ed86610cc6031c5a18c5f18de319c6398c770d26218c4348c750c5a1c9445540c7874a0e7c33186670686031c2d585b10ab62cfc5b38b4b16a60c442a08ad0818f199c3318233187e1dfc629404b99d631ac022c7851999009e010804b004e01140668cd1013f1e1c637407588f647a2031cca70a82001a013c063008a0084013848700e9021e3bf8cee80eb03346714063808a00849d080cd16b6012c63787050466338c3338c468097008426d93d900ea10ca022c04b09b600849d0864900861e5c3ca870b270e4f6402284870cc22cbc5af84ad0de62c92022c4db0b56168c304802109b64f649c380870f261f140318044810f008470282ad09b61a843cb85ab0b46027c1408086813f136c0108e05055a1a849d0809f0cd21c8405ec5ab0b46460204fc02109b64f642198075013e4e8433a8709275a33ca04fc02109b64f64219870b009619243cb85b5075616ac2d1914908f62d4c03a939d16ad012e35084db00424e8470285ab0b4601bc025870b055a1a0c249866b010f4604390404b80de136c01093a10e164f642198075010e1bcc04f84930cd6012a04fc6610cc6342c66a877f18e5021e01084db27b24e1c2d585a30c12011203ac0210c9200fc2d185b12259018e37b8cf280971bdc3798ce6808b1e4c3e28b8f095a2c2a013c4db0e16008602284db004e01bc02593db004212548e4402180c6012c9ed802700de011426d84cf008601d46458c43004218bc254841510b608cc635928d19d602f4673809f0cb2021a05ec7970f2a19ac31190a30e1233ca04fcbaf18860ea41cf80c719cd021e645862f09b601940438ce70d261f443928cef0cde4d4a043c29f274d01d60258027046e4f42031c02700de012c9ed804509b6125402593db004e011426d84cf0daa338c11b91c9188d012e02284db099e012c03186d5194d018e0258c7f00c6328c315804509b6009c037848f099e010c3cb87930952392457f885b047e08dc62f8c37251a0a046568cab0d26193c6824063804e012c63f8021008a010c31e8075194e18bc254841510be22c40438257013e018c655409f8de648ca043c04b18fe011403a8ca70952009c01080430c5e105442d863d0f2e1e5473c86230cce19b461b8cad04660bdc62f40638f2e1e54031407580964f6c02284db099e027c3868cb2804f009c02593db169638c412b8c7f0c7a011426d84cf00861e5c36a8b01194e2df431784a91236217c45880750dde1bcc17740758f2e1e549198cab00c719843114027808a012c021806318fe2d2c6518087194e1bdc03a8b7d004e13b42ff8c9e80eb00c402284db099e168c05e406380c601d406f4087808a136c0434075808a136c267879501ba05bc3c0877b19fa343c04f80750cde1ac20b7c7970b6a0eac2d585a319a2336432187752775037e031804509b6133c36a8ce280c7011426d84cf0f2e1e542d185b100c6037c0b78c8b19ce12a433586230c8e33ac666852b0a1e333426d85ab0b4618242ff8b0e82df05bc64887950f2e19ac3118647279505be02f816f0ee6191c72084e882df0114254816f19aa011426d84cf0b56168c30485ff133905be02284a90dee136c26787970f2a19ac311864702de313c2d185b10a5630fc2878b110e12315a0b7c2350f2a) (ReplayFast.packedGroup 6 0x7460b4b7198b22eea5b7c3e316e108661c3821892af203c4ab4b6b96f230b2476d31f11d92da61e793428f3b0ee43ce4b67870247125b1c34d1d9104e61f281388e630b1c3984b5f82322eaa5a7c5050a592d2e162815123192d1e3c9924a85071d7c1414b3f869e0af49414b2f87ea0d2a592cd53046235fa58ec1a90abd189e2d28626962f08c459f44a58b8e1cdc2b584a4962723449544b118bd21eea33cc5e30cf12c3e2788b68961b121429841958e2e183a0c8c191032a067c0d08d20832306446b281931a4506460ce81911ca52c265848b0d030a064471a4b0d9612348c0be8d30961306540cf81891a3d2c1e0ce81851d292c162e990e695ff04d486b4afd89de181a32ec5d50cba13cc35f920095f313bc3074ad1871e0d0255bc2bd24212ad63a48c1289c7263c27189a895671d7c4bd47798ef23e5c3bb8faa8ef31de43bf902095534e5449f89470d4a2522550c29f1ad902ee008800b01752a6e0a183550ec20f948394305857e0dbc1824a7d87f23b3a4f2c3f913c9299e1b483b324c5289639d88dc9413402c85d926e8b3718e486344a38946166a4fec23d1e7527c61e485d71cde27c4826472ba0b2316439549f1a722274c48c487f8bea21fa4f2c5f51d9e385c0f349e38cc61cbc31149d3811e00d470b49c1a0b20e3c0ed49b38baa17d41eb904d1cde4b4c76781e7011e385a4cac06508891a5634a866b0c4526362f9831292371c6434748cd80722e1421686450f6522d634b8093093d22c6223861d093d224638892168117017c045468d89fe0d162e3923c867f00cc213425184a20d1411140bd803a14dc2a08543184e0cfc5f040558d1a02f402a889111571e542d585b1118e4e6a448d1c90d1b02f402a801d11221a346034891803a08ec11a8c0290db3be42ae48638b5616c465793b48e9f1e542d187930b621d3c3a886450a591b3e3a891910a591a3611d8231185d196e5f88000817b196c05e42598c6e1c3436740bd803a306c02a8c6b017a08e45ab40bd810a015405e8cbb003a306c63583970b560e7c2d183a504b206941808bd1209a333430482d10bfe2ad44fe93cd03921bfc5c18cef217e310c1a18311155509662d5898f00aa02f465d801d183631ac1cb85a3074a09646458ccd0c1206c42ff87f5060633ac169896884b332ec2318ccc817b00741cb83a5017a017c34682590602046c03f468d80be007460d8c6b05a24a845e84259999a0e5c2d185b10d1a06945e8904d04b2322c2968511156d1a3695081b0817b328c00e8c1b18d60e5c2d183a50b62333405e81a506022f4482682d104b2322c29684510a222aca12ccbd1003a306c1d4839700664b8c3468ce3098a2e0c13f81c904b227c205ecccd1946007460d8c6b072e16ac1cf83a50b622fcc2ae81b1131e150c017845123ae322c1a08c430fea0c3c1818ceb05a62aa202ac0550a7602f2424c01d046e08f460140bd80aa101c05e44cf880e133a346c5a30b62491a32dcf0d00a9029655086db1639015600e8c2b115632cc45a8cf311622f6c02a8c990c6a337c2288a0910b645040528c5700ae45648f1853712023452052c0a5115632cc45a8cf319be22c45ed801d1856015464c863508a2282442d91410cb62dac28885b10b4614b429f88cd18222ffc4248b068cb70074615822f10c6315c6438d1480ab22ac65988b519e6029431d868d1a2a196c4588bdb003a30ac3cb879519be150448d805510da188c8d6866718ae08bc02b8b6b006602045ff83171121246e66f88b519e622ac659845f08ae2dac3618cc892031e543318768919b16ac2d888cc80ab456421b8c5700aa14fc5ff48cd8a7e321c2b248b599be2404052801d185608c411e8c5718222daa455ccdf115634542d5839f074a16c445a8c99119a2ffc2af85450892315c1a5831715a211a42358cf31c322daa466c8ab1a2a1dec3428cf2916b22ac45a8665119924063bd8d14919b233468a48b59156345445a88cd8ef633ca45ac7970f2a18ec31148ab931e22ac6798cdf0cde44943cb879500be188c5b5863b08d63262455c66f11561fdc5b548ab803a08f461540a598f6007461580a504722daa052c8ab18f6007461583a90b6a0e5c2d183a5116231241168bdb0602315c16890bf00ba02945c784eb1a0609fc26b8a67193122ae63d88ab19e61e1c66f48ab916a31ec00e8c2b115608b462b48aba17e029445548b5999222d464c846319bd22d666488b50066337c22b88cd196522d6679846f19bd22c600e8c2b116231ec11c822d16d6315c01791d69163007461587970f2a22c45b5823d045e33cc62b86670c4618ec1518c99199222ce233898e916306ac04248ab9a06332400e8c2b075216d41cb85a309aa2e3c13f84ad04b229f243ec5010a5521e61d083930601097e104825e90d344fc690817d1a5515ee2bd886890d721ac43c8de10952376243cc4ad095e3f02435d0011bce12ac7e6486995e62be42b689d290cb1d74630485f8e6e171c46e485d813a097a424c5471a29210e271864314a509061f7824090330db488147f18bd2294a3f7c6431e1509061b682408fd3308c117823d1ed11f663ae90268fa7159c32147d19e16447c93747b1a15615bc81f4773835215823adc6a916611cd684f925881f3171c27f80f924791c961fb81e68e4712ac6f7470fa076)) (q (ReplayFast.packedGroup 6 0x13943f685fb17ba3d343634bdd87e631641e980d717ba003461393929e9b17dc1f981e702c631640e0812122ce2f7485a93930b4648d2363d11326c912fe25f89830acb07fc47d44bfa58e0e640a28d3d259205644e083d3259e17dc25f8377198a4ac483c81172526167c055801700ca15946808271061112fe9648159028a1b1c15b92c9259e4a640a285fb258e0f640ac89c10bee12fc3e490ad04e2461c38d8059194912fe827933b097e1d448a88fb11d8a3dbc187896f12be2ebc4bf46c7998a045c2c69292897f07042f190ad24c2207425f86c71ed53d2e2f4933b12ee25344be89730af20a2e3f884e10c85051614583f9258e17ec153814486af1d7c8bc8f0a85174b3c14592d1259203144c181fd1216243c1b3875f1e160d5c4718851107e45141c0910c85174b3c3f684e5018a0ab47a581fb11ea23c414589029e97242c487891d0517086c36d828b0fe11af67a58e0a843f056c35e821f058e1da428592cd1e9a2e627b4c7bf05653d7e5cd8091075a1b461768e131732186c3684f4d897e17e25f3c02f17cd095600a80e704a92cbe1108b2e9e97131c3074f3d89de106424649b387f226ca794c0b1002d1cb6396921c9e271b1c35a862295bf1d7c56f47ef8bd21fba632c3f904920f4c69e832919762efc0aa8c6520b10ca60a7810906513b962e9860309de3262764c05b02f11bee36d86fa9d230e3c5ee4e4986c61f9a71ac41d086134f61e98d3c9c3346744574e0d816642da700c7f11bcf427c8054cbf815632fa6f0c67d06c61e426d6c26704de0eb26c5c1170361359608a80b12725354e27a87569a931e5488549e58bae27926a2c0c5026a491269fc3d3187d3486241852a811b122c337808c9a2b36ec8948e7a9a27102c28b4d0f858a2efa686cbbf1e29225e85b889722ee02b40b08cba9a170d945ce4d07857e42325d7c739175d341615f84349a074a641118067211d33f60508dfe8fc319f417083630fc133de1fc8a7d03ce053c5df4c3f8bae39bc8268035187d20963538824987f0fdc61f808f1d9d274e8d889d321591a8e2f186a299e73cdc84f8f0a99e31f046404ce78c8a109266fc24f02c1331e1f985f7198e139266dc5451f7d07ae2fb816903d52cfe8458b3e99ab169c282811d177e4162658c4c5196d194e1eb8cb10ca6335433c4ad582ba2b525fec07715ab42b4059c0ad0166005a31cc6390c6e2e624e0c1d9071e4b1a088c111236122e627888b88b1b023c0d78bfd005a005a088c5f70a02044409189c115aa05a400b843d0b1927062fb85010bba06fc0f29059138205a41cf8f1299b3177482b4cb1807a1fd48fc8b98827304e441f8cb099ab2e145cc4cc98bee13941f990ad2362331e4e981e6998b14240b1810f1c19330e46b9258997f05546034cbb87f22efc0f14cb38eba32ca395c3c907e61caa65bc3d70bc6233433c803d04ea10b43208b98980f0fcc6039250863f086c18f4cb386ca1e32658c8e30e0119ee33d8788995f174c2798608995b12643114cab8baa1f043054ca78be6471a64fd0d9002e108c2964c9b8e920c8a64cc0550b71325e22184450c2e002c2144c95885221f2648c55d0cde0c2a4f2c3d3101202ac82680b113c9321e2ea8c8699171cf48a54c878f7a182a641c619093d31fe019805f00f931ee3998b9897432e842134c75a352463c3074c57883e4ae2423c84718ad318e2fa85d70c191f963e085d50fc9318627a91a898b704949bb4c5791c245aa629c0ad0166017c00b4c4f8bae182257ec5d315f9312e2e990de961f2c3c44688e3244d16362fb912a8a3b0f148ab451b8a36163428e408b8cde022a624c4b523324032587c58d0b161d742a448b98832176408c92b7161e3d7c28285030d7602b440d868309291bee37d88b920c1311e2ea87b2987f17d40b081e69877170479e8f0a986f0f5c99a4081971a0202619c5450a823a42617c24f013530b66168d65045e3b8a616c22d04663512615ced104723d0a613c017025204bc05592da98470f4c0ed4c1f84920a9260dc3992135305e7488e9b0a823a52609d2250f5d303601f912e961f2c3c2d78e3a8fcf08243f34c078b3a079a601c4f50c1d2ffe2f8903497f3175c8d44beda69634fc1834be18bea444438c875697b735245ed8f61045e365a5edc23d0462356a5eac71b0e2249825e8c24705191c1e7e48707201e11b46c54bcb845a3da25e4cfa71e9a08c477747e98fd2308c76d82371e5d2f1e2e0903f201519b61b3866c977b175c8b8871f091d2ed62f98bb523510e9e1d388cf20a648ea5ddc5c7176f3ca49134bb58e3e182a5d9c5d10bea47348884baf86c242425a3c3f9168d2eae86093508f9f177c3d9433b8eba45ac2bb92c0866b0cec19a83ac809b038402687ce86530ca40f346d18c421b425d4c6490dd52e9623b830a8b93172407d85189743002c2224b9f812612e48914b9d8b821ce446290aa8f57176c3d54b9987ae4d1a3d5c6390c6e1eaa5c7c3710ed92e36007800b02e92e2607881d086af0f8c1ab4b0f8bb22c3a32ec7bd0cb91b8e07d86e2853f117c14f4b8788c64e7a1a9c35326e5134e01784d290330fbc40c487d8ba221f2054c3d101512e0e31a9384916b18e48c944bf897e22d214ac6b705292dfe00e8c0296fb007460f4b7b803a303259dc01d16752dde00e8c1a96e7) (q (ReplayFast.packedGroup 6 0x17a42df8601113e414c4a547d18e5626943e8895b0ae217a47008f1692b70aac39589a5129623844689130929730e44a947d18e5626943e885710bd216fc156894b1c021804153895aa2171b9c63cc7632459256e5a083c9037e227c450905311061b9c4a6836d057e4d9463c8da301e20c0c39992af12aa1fc44d7494b8e56269415685710bd216fc7008601054e227c829894b12ba1fc44dc494b9142234444f90532216256c901894a929b2b643f8894c8fa307d42b885e9126e44b49838921119e44cc82984e1126a0aac61c87d0a25b16fc0fa85710bd244b430084e1055a24d289fc0f1026a301a898c9ab24b22502896c89f20a630e41538922a0a307ec48a454d8ec2153257bc26d15ed3b6676c88a2a0270ee4828916a9a171d746854cc9878233ca395c8fb03fe048438185f703f64b3c4c1891519921caa27dc4fb202526fe4df81f5125d44969ac898aa2470fd48ab508b920e02844904ed98fba1bf267fced92155163e2c7894294af33fc00b484f8b7e21dc42792848e2346c43c983c9037e0fbc28e90851629037e0bf90ad0f7e1ab4048801125a649841e5879307de102403d871101be1fa2395c72b1356268c4ba849d14ad1ed62f486430f693c161238f049e2f250489989aa98af315c24f4c7fa116156a62bc69d07592b562ed8c56920713844814a65807a3c5a1abc3e706ad02060d480808adb054c56a451d87de147207cc56d01f10f8e23d8c7e85070f8c1414957837e255a49fc121127d0936125824d093d05a60b481e4940b27340fa8a3e8cf326a436d8952893b265c355894084a712741294217842e00ec01b867893e727cc5028a64a23f226480c511387de1b92886c0330859442e3f889a8a20f18e434350bba1761582873d0e70d1135261f78d48808306a40d380410b21440e39d8a5ca1eb43640db50eda606090232ac5010ca93ab60c58eaca1cf10ec3318560a1bf16748e850d38b3e16742ae50c98926123431d9146a17f10cc9ab46918c361a4285dc5070ed5427e2809093212201f284dc66f10714256125809a9e2f3c5c3fa87b2a12700cc017852ca123016c02f912a8e63141c398508ba2fa1572408d1c91df20d1a398c7650e6110e640884389db71b3c2974d578ac2141c45d4c2d836e09d42484c2b9aae30b46154bcb80664d725e4cbc9179608d411d8eda9e83014c7a0823b1eb308b47ac4f419f1608c47a04bcb97963cba844c6850ab5207e30b881ea10b070c8764c7998f207526abcc2d1aad034e96e80d3025d368e00e83c704ce368a502c3bd07762812839c47508d235ba55ac5db156941ae2458033092525c6331883889bb25c426e897291db109432288ec9e9b1d2c7a650638a02156c03491c6a0c30bdc59b50598cca1582508c5bd1421415e2ef932e992305642fb8c91234d2d1e1248b46a07f00cc78b50338e762432807c3b7076a247a67fc1c319fd04fe019803d035d03d609f891711fa03d44b3500d935213844cb4fc98e72259235ac6b515ef36d45cc4ab182da059400b4aad95ee2ac439b8aac9f6326144c5900b12c13eae7d58a4c9a87167c6a14cd9a572464466c4faba3c20c6a7d3c57912613dbe30b8663085a1242364c2bf06951ade36486b70c450e56268839509a91b360e586cc95230f841f58a909e9702ac7a54f6b916216e27a6c42126fd3d2e05881688b2305742c84f2981563ca2709c49f0c4218743b546c1903a2e6436087cc851717dc1fc905903ce058c5df4121851604846c5c1f112292dbe3af8b6e98b30d6c8864a09a1a6245a2cacc3b121d0486090892e851704841458595054e4c12140c5fb0501165614582a70b29163e2bc858e8b2b28241e981d9209e31640fb8989130a260427085790b1e262c8d890ad256203c404e859512c1316650483d303b2413c090892d126a24c427085790b1e24dc8d890ad256203c404e89250b2b1cec2de85fb0bd21f34937926111421a842ca4a0985520a2a2c8c153002d163e27085bf0e6e1a948a188d511ae2364442887510ee18042c8858f096249fc54a49918e6e0d7481a4873926a07d448147d1924607d4478428b82420a2c381c92f0bd707d447d44e591e607d4492428b89ca35941458373140e4a4c055801702ba362a145c953209e13943e886a305e232dc8d88109215a02ac6b280170e06048414585eb267621cc4b389af0fe2239c43b860113221b1c1b890f31e9521ce82784e50fa21a8c1788cb72362042485680ab1aca005c439870389b61c0c40d843d091921ce27287d10d46048414585eb24de227c829887313511f4609084e5051617ac178904f18b21f444aa895112ba252c4ad84e114111f4662c812109ca0a2c82782f126761f444d88967135e42ac83188ce8fa3316409084e5051617ac3e84e0189c226a23e8c2f1209e0f4c2fd87c51c8e3d2c879896312d613843e84c59855a13925eecf0b0ebe0d5479047d18fa2257a145d04f05e24cec498892d124615e45ee86a3126a17a41454bdd85e20ab45ee4c2782a604240d84bdd9262248c49289351c0224da4e9c3630cfa3b62363c0171036457a272c121130612fe0fb892e828b10f42ae4121838217dc967814507a6413c25f83f9049241640f380cf13a605a4058812103aa308c01d85a304fe0eb415490951c2512fe0a284bf0bee33241f981e702c6) (ReplayFast.packedGroup 6 0x254c2c284a10e561be41f59293013a045c17881c706e605ec2df83c507f6091c52a92590d56038c46a88d7126208042cc8597037a221443a8737101a12cc54a90f9081e03fa37cc12109421cac1b983c525621efc05f8e47120e248449380a106b6375210dcf0b0ebe086a103c75b03e20fa40dd84a10e560dcc1e281210df24ac417881172526027410389b90b1e251a103c12107d207c410386f9923a1be4484458f848e038a103c1211356081c2c7493f8fbe2e24071475b824224d427085e90eb62482071d25907821aac07147a383aa1e8c4e881f11466244c1b983c525620bc408b8999134224fc1e08cf312e60afc0af90ec9467203c6c549eb8af226c24e8c5eb0f4716144974263943628cc6648a50840f091c70c809481c7233c46b80e310520aec103826283ab07544d240df81be27420eac1d503ee260a0ead0111952254c2c281d516824afa0eac1fd1a0a320452789eb0e5624b409083cf022e075404e89310f462482682ca551903341464050118b0a28fa682d2b10e55331e0f881f7140532a62c28c40990307f44f549ef8b82170c4f74c41a60a203c95f4ae391c6223465449f5a0f2168c08b81bf06e60f141f782bf1b5a139a4f0c92303e227d24eec36f02be1d9c1a386730ac10946128864e8c87190c37345858b0a254a3f7c56f0fdd264630f91ae8b0b16144b249779882423a0fdc8f303f62432481c6ab15c516162c2897713060fcc3f689a506e634143b68d030eba19a44ba45859daa25dc2c248f987e632022c2c8fb122a16144c18bc526e23b9a42fc35d2455161647c89cd11f2280c2f4885f131616145a092cf130a26444b7485f978a17841f589a513162d04370898501e2217a47cc3c5202223e43958cc7137923e64d289bd168227741f588fd120a23e41c1838511de0ab448149dd968226941f585e10dc203c44ee885f13c141ce663872aa0230f145e28915168217849288cc701e226941f589ab10be268a7a3c3f306da4c349624cc78bc2494466381da9dcf413c1594ed583f623ea252c35909491ed62b787b48df317a436d86a90df12b7e3ae8ade92ef25dc4b244a58ec212924bbc9770aca4ac48e74e09978a23ea508c5c3142125de8e783cf1c1204844d2856503b202c41b789ab076e25da704c3cf25fa1594407929303b241e42ce906d135638249648977134938266a7918292ef0e9c931835912ed13263b186e7111e1322058c11725261b8405880ab0b3a05540f29165035907461dc81d105a2098a3c6c7390f1a2304461888911a24042420ca9b108248ba64fc5d9193d366e35580a11c1249626aec15123e932b62189109084232b26a5cd5d1a963cac11b8ed69b0f35cc8a54d698722497a077c39101dd35766b48231047a35726b4cf65045e366a6adcd5b1ad208ec1168f609ad33c9c11a8ed49ab73e7c77382311e8d08fe6b48d87046a08fc6ad4d879ec208cc6cb4d739ae641cc78b4d7388c611bc2388d729ad33e7c6b482371e8d11766c3932508ba35ea8a5d3631b09451e01e84289ebb363c80a82371eb945160348170a287287c1048a2c9a2709441a04129801604a2423c1b505f206ba1f2c5ed0ad613fc8b5884711c2125c4418d132659086e472883111c620fc1f2821a95a30e44568410d858a04348d941698bee05a206ec0dd241535ae6b5819d030e34da6b5cd6b030a3a62349c36b0d2542e61b682bf26621a2497586631031256e1f68286905f13fc4ad4219a0a620bc07182190f6d1f8e1c087e2910f1b8c44390b8a0af1b1482b421787ae178c9338216a2671d747908c3895ab005c86c8ad4a2634d6c0e8443587ee10d235cc6b90ea52dbe1b7907c91531b6c5b788a8a25b0f849614ced8f4a33b285cc3bb23e541f615f907c8217042c08d80169c17178c83c925724c2382c40e4d458e2e21c262cc5f31955222e2f6875d249a42e479b485187da217a39ac739077a2eda33dc5ed0eba222c926460d8baa1f04306420d841a005a1c1c73522d50d9e1db862c863b0d9c1fe428385062142146c359115223a442b88e51062238c41f875f228a0e0c1c0828d1a8a0c7218fd2270eba15cc47187db0cf50a1e2e28a2484370d6c10d831f18b207841434b6f91ca20c4471883f16dd06560ca9260a10b174429750778726093c5cd484789fe211a809c5c50da93c5e7e18fff08d6361a550d34105de2a82700c4950cca12324e3c6db138d342e04e8e7699bf1d845ce425f8d4e02548ce825e84331d6410c4c79913e1d6483b4bc581be265a5b3c8e710ee403430047b58eba1ed24adc6e7027a31e24a5c5711a151b961e286e483bb2f140ee4879919e47f446a484f86da139a415c13d0276249a3e8c26710f11d1e127912281bf07fc06f46c199be2d6216bc38b05ad13965b39264866b421409740df81be260a192c7330d81037e82887d10bc61e4c2df872b134a07d42b883c9037e17a44ad90ad186e2e6c04880df064a0fcc847900d16f20cd44a58601054a227c36c92d4864b1cac4d281f501be42b42f183c91736024404e87930ae206fc49a892109c21aa442788e710561b9c493851d2026139206fd0ad0bc60f245cd80912692434461b91b10f261cac4d281bf0f7e20743a380df07e6423c9b283ad064a2de206fc7bf0ae205c406f8ebb027a249a4adc72b134a1a8c80682a71297)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13fc04a858501f60d1414885fd13550a462ca87ed134a16140718974812b245404a8a0b0b2a1fb44d285e70b6e0a442cc82ab201a177c2dd4291922a16542db82ab0521166683682ab0b3a40342cc468d8fda26922fec3cb1ed2391a0ffc56f03fd17961f58a248b934da45014095942202522ddc0df12c9025648a81fd012a16dc4c287ed24f516de0fe8567134a1fb44c140959346025448a85b70b761fb44d282ab0b0a13fc07d8345135516ee0fe81b901be3ec449e896114f6262c46780fb068a13fc4d292cf06f625bc5488f05129d16de0fe9371130502564d189150b6e037c0fe89830b76136c3f689a509fe0fcc4d5809502ae165c350931711aa22144b2873d0b9116ee3f689a501be179c30088a111a216ec2efcbc7135516ee4b6896b210624e22dbc9150382037c3c985df0b2a0fcc1e585b72596055c2cc84db0b2e1acc3629207075a0acc16284e302ae0dc41e580cf052e49ac40d834713c632922ccc7ed134a179c06f86011142228c44187dd0b320f2c0ab837125961fb44d2908d052e0b1c1a38769259a1ecc35086e30dfa25aa2dbc915052216522ccc6e30b090a463f68291134916560fe89828b1f27e42bdc595123d0bbe61d891e84370d5491741ff86aa337a0f5c3552265043e2b3868c81c70af41aa888681bf037c2e185bd0b7e038c0f5810f03fe2d0447e81f5126107fe06f85c30b7a16fc07181eb021e05fa0f5cbc513762d044ec410f81be043c5a0936a821f038c06f85fd0b7a17042dd936b079e41340ff89b105de0b2c103810f17ca32ec0338f4703d630c436b88f881c7037c2dd907926d5037e07180df1c1207fe9688b410596081c98285fb12ae0bbc0f58be50bca004c06892c5134a32ec09a81ff0af627344b7882f130907fe0ff821b11f908ae115869e8503046c03c81b681bf0a0483c859d2562038c16580df0b0a0fe4963906d134a1db493d85fb0f9249da06fc0df125d0a0616580e3257e161414080e305964afc2c283f9258e2694071858f07ce1b9c47488570b6d165e0f385970b3116de4c181fd12120c761d9831c8b1f25bc0fe890e85030dbc68340ff8ade40ba071c2cb01c6081c155828101fe038c1e29073134a0b2c1038b410bf61b043e285b70b1d1b065a083c520e6351c165820718aa1e4c47c91b125a642b40878cbb0d8205d45b580670daf1b5c5d886e5880e30aa140c0e320a223ea07fc0e301be26fa071c3c505960dcc07180ff0b0a31a41558280812b25044d489a5012a233c82982638dce25d207fc0ff1682038c06f8a4f04c503fe06f80e30f320dcc1e282cb0bf628cc4a980ff0dca241c61c88e111a21d6c79a87330f3e24c2372c2cb01fe14dc4a9892107821db44938cf30ec219a4498811f25b1038e1b982cb0bf6038c95886e50b0a40ac9b246e581c6037c958893681c70dcc16580e307e6161496389a51a0e0aac2b7829193521d7433e86e512e9038e4a083c501be0b2c49b80e305561efc9b880ff1c8e02fc29b876d120e24b43ae8cfc81c7037c49a80e3052215bc4d28ab512610a4649880a90fad038e159879306e6037c49a857901c6269427f85e9078a3ba44f387d7125a0afc4e8829919da38440d68cf5052204d4406881918f21802071c0df059614dc07187d706e60f144e88299036d1f5e33e89270ebe1b96785835b258117ae462935e81bf1f5c5a081df0dca31042f581f703ea23d44e289cb13aa273c39583c101be1cdc5db48f58fae1b942f58b4103ee262c4c2893d078233cc5b7896e8faf331c372c5eb0fae2d040fa82cb0bf62a5410385b7120a23bc47e8cc911e916de1f885b70dc92a5616585fb146603fc4a983e9101e2d045278a090992268a527c37320f9282649d897f070625ca3ebc1df02fe0f142f581f1059617ec1b98a3312a603fc1f481bb123e24248b583c1048e23843eb8bb705761ccc39b8a0894670dcc1e282ab0b6e3ba2264c143099117ae2f592b11b15279e35484e11db218024e8c373078a0afc14c9086927f0c0c00e82988eb7200c9af89e68ccf00e48f04229a18208a433384928b6f40ac3e443d1a1821d6c1144299857e31b43a3810a85230f443c982bf04420a6487582910b6e43923a3c1c50e8d1fee99590df0ff5040617e810089bb1b9c26e487580f206ca406c4db1c6a138a3d1d0c1184a1d6e33885608daf185c30c905685df178436b8b68853f0afc891801d06050a6e9a08aa105de0a7c14d46f988b63fb22ccc1e303ce46545fa459797ea00e486f458f8a6e1db43ae8d47205d15c615f83c521d6193a259cfd10a8e3a82207d0bb0ab909b628090ae83d70fe46628be5177e3c540f5420781fe254c2c282068437132447a420791f607d49828bc5040e4dc4156892102fe24dc1e08b410eba0dac5f48930840f17ec98283c5040e0fbc1b684090f8a07d45e2817f16821c4485b91b107d624c413680f10b7a31ec46e42078a6e1db40b9857103ea249c3ae813d1d7107562118532832f065c69841bd878a444a07fc9a501c707544a985850f46081c07181f1122a03fc250872b022e4a4c04e83c509421cac1b9812107d206ec4d5858f128103fe0f884a10e560f1495887bf1c8e086c48740e389421cac1b985bf078a254c2c281210df2038c49b83eb120e06e41e18921260e091c050893f11b1038e2c281211436) (ReplayFast.packedGroup 6 0x49442f0900b11aa221446785670bce2f1c39e84ff0b7a24b4355829103c61c5468844fb878224948a88bb689c70f243a8893712da454414484dd92fe08241b1837125e63baa251c223134a16f404a80df05de0d4408780fb0e6a241a1c4c3890b76037c11185fb0af21cf43a884dc8713088c06f87510946098c4b689eb137245441c483c90bc2413407887e087131b4c554902085bf294c4a8422384c6037c1e582df0f7e4dc41c48217215a0aac72390d104461e4c0df90ad0f7e1ab404883cb103a46c472382ed075a0ffc3df8bd517910e2627182df0af207c41c444e385be098c9b880bf0f7e02545b08fa71bd90b7e13180df0946085c27189650e7615e41dc91b101e208241b182df12fa0dc477144e381be128c4b28579236203c439d87e089bb1f1481644a3812a2454211c1f1125d0e2606f809504c60bbc3df83cb20662f7448783710f5a0d5e10483631ddd0d4649b81f1123d0d3e49a81f112390ca67ba8f9b0a2a394a177c2ef12490c6673e887b036d0bbe0f8890c828313fc0a041e38e6e13fc67c84a282834964467853d03c503f627f85e70e760fb4913875d11ba238447188e701fa220c44688770a2e4ad42a4926f0282184a16bc363041219f47758e791f450b3e1aa84ec85231cec2df92a910f22f1a131c26313050a2639d835510810546123815084c707dc04a892e84b70b5c12d41e3991649620eacb3f03a30f6c9b741ad8a1617e20aad0091f8612bc6f14151857a0d4418c410d82a20432068c095019d02860e280a0819f037c51440c38262070c8cc40a18bb216e424d8c9e812b028434680c3012a02844d289c1019e283c06f89f30bee05648e387590bd24b1c1ec89ab0f722384468849d0f41033e04a80a1134a0344061c0950142037c2fd89a52592030c07f85010bee05642ae8c9100ca035c0678d610936023c62284fc819f030c28085f702b215742ec8c9100ca035c20c84f1174d030e28085f702b215741fc80c31922019406781ac81ff14042fb81590aba471c33781c10f26354424c91371ac24dfc6488321199e0e3c3e740d18bee05648e385010aba07043c985db10de034465e810d1922019404b8ad481a317dc0ac91c7038214042ae85db0f2621bc337876b0c42127c04b92c88143034404a80a103b20e445f1838f0232303c17892570b76055409a815701fe0f8450482bd069e435a0aac58d03c503fe4c0912518a225ba068c09501420bc40a782ae8143250448a80d1017e037c8ee89970142259407f83710ade0d8c6e540ff8a6e1db42b7875d1bd5034606880df01fe24e4484815526e225242b7875d06c62e720aac1fd127903fe9b580950bb2034407f83f326e2055426d8915135616ec2b7875d03fe42ac5ce88cf11ae236482988290fbe45ac61c838912ea055c836810d0b2e16a435081d1013a13442118cbb12a5055606f809501a24dac07f93710bce05540ea87b126e2179c2b78601113e414c61c82ab12b907562ec85e70b0a1fbc4b6856f12be4dd40ab906d0e66043465d85a7023a07520aad36b0bce24343d8891e81ff260c06f81fd26d22432068c0ff012a0bc42fd92570f9603444d4809524ae2aa436985fb132e138427d40ffa6d626a44a080d1132e179c2b789e681a3025406882f1029e0ad2068c09501fe034415940ff81fe25d2068c15720da4b2c08685a701a2033c64f40ff8566037c0aa830d012a098c20c81fd13060fcc2fd8291051203fc16787c481ff14dc186876d0ec603fa167c09517c6098c2e181fd13060fcc0e0879307961cfc3a28b97075a093c40d8e0109b61fba144c28905da4352148c4190bb22d9466a852a84c7170c2f384e30ade190a0d6d0d91c7505560aa80df05de24320aac0df02aa1ccc48687630dce0d542b78f2082ab1e4c29b830d0eda02542ec81c101be06b42c281550b920fcc1e5908f0ec6079c3d992190b4e1acc90d83ad0592187c788852b0832130c2718eaf200e150c7f541ad8bb217ec1fc815503ce078c2d380d1019e43645b2853308462efc5f183910f5e1f345f884070359055609a890d06aa0af41ab40ef98722c4c470409593460254077858502aa098c4d287ed0651098e27f85670b0a17a44d58865077a222c1a2913f1305055604a8155186e4b244d292cb236203c407785850b7a0a4413140ef82aa0dec4d280ef0ace17a42dd886513060b3c155900c859f159c2ca40ef812a0dec4d284ff0ace05542f485bd01be46c49698cb70b2614640778881110604d40d29053111222842a58601085e136c24684dc82ab0254167814f0fda05542c2832981be17ec3a887c90af21cec81642cf82aa02540a785850bc216f44d2856709fe0b3c92880f1068a179455142cf8652037c3a885670bf61f245568a970b3234441f58c3922660b3c53a926511c10ca62b383288b2b17a42ef4155812a16544d287ed130602542ca89a5258e0f649649281215a02b40aa91b1021202cc0a78585076201949488561069a1d6483492308b3316f439d88dd07d62a5a2cad1b101e2053c2c285bd0bca254a148c29111c10ca62f48864829f4a04077814f1a1a0552077c3f91976079c08483290b4e03ba28cc3f903821e4c8d885e30b260f5c0788b9b0a32093c39983ad103a2e6438a86d08523220c36a421b8e76086a04ac9a3122a16dc2ca87ed134a)) (q (ReplayFast.packedGroup 6 0x3bc1e385850242269406e87990bf61f1472384fb03fd03be0028121134a0374087858501de253a087c005018a071c2fd93af059a03140e3834f018a03740f887f111c223444018733000a04844d285e707864bdc49685c3038e3cd4954856f12620bbc4218ba3131d03760628ed5018a001406e80f9000a04844d281f10b86071c0dc85fb0b0a254c9d7835105de0fac156834f0db61ed426d84e1125a0c8c3658c9b0e660f9449840dd800a037407cc2a71305037e03c81b481bb03140028983055a108c4d58005024226944a982df11c2201c06e85e70b860c8c365873301be03e4879897c81f3001409089a512a60b7c47187db0ade378206fc3c707760b2c0ab92cb06e210d46a783a11b6645ec13f8059013a44c206ec005024226942e18679201a1ed2062c0c501ba03e44c181f5021e07ec15380de821f05fc165810f137907d64de820703f605fc087c7990b1e4b3c1c240f981ba03140878983055607d447d8201209e037c4b28201216e027482782e1134a03e41a984c904be26bc2a48ad88993250c2a4893a83eb21cc47d820103ea413c85b892101be027412f8924821f0374062810f11f61c0c1708585070b252c4d242df87d619e4588410f821e161406e80c5139a0b7c4a580c485bf26949678c3b12dd043e50280dd81ba2452064c2bf078e391c1b884e7036206dc6d1815b019103764c180c5000a04844d290dd1a7a0b7c06e8585070a03c408789a2870b32fc9c942df930614cc0028983018a0e141568005209e437409089a50bce13c44cf892d05be266426488e112e623444fa900b12c513c600285ff21ba04844d285e70b8213844d7893509fe06ec26484f109f90e160028983055a001482790dd018a04844d285e70b820e144cf82df0fa626621c2c00521ba031409089a50bce254c1c289af0d4a2cc21c2c0c5000a04841c289a489e3402c39e8878859b0a9c4f040c5818a0b3448f80c5059a14549b8820109e223aa28ac0c512220b364d589830d464dc415587bf01be001410b82010a2a207447888f311de2694399927307d60ee412391331e4a337461c82cd10990b1e65988c11186414c41a92530f7103766328004818b24544d589830a2e0b844d280c501ba037c163897506a62592163c2c711f503761638578818b0b1c96990ad018a23ec10080ad0a9205843888293211d0316163857901be0b844d283d7215a03748bb8e0901664b14062895307d619e461c88e5106215ec8cd89468af72f444a04579a09e382228bc2c70e0503761f783d7236242b43c98b150e222bdc06e42c7800a145c17882c7054e001409089a50ade4cec2f48b670dce2532163c00505e2048485691b102123ca49588793037e0fbc1b8815b18fa477c96682c70ed20d1c02e81b48acf0a9c534454b87f20584110909d1a1e0d2a2a4c3c9112d14f60df811706de139c00e91228a670a9c00242e18fda0b8228cc1f7124908361e6836f0e8e0a6415f84e718da083228bd04f000914563958121000913ee2b784fa83ff26e40ff897c89fb2b644fa896a89f74aa439c89d289e30ab400244e38d7613c426a44dda63215146938e7f046e39ca260c05b02e1128e51d88b91481075e8d18e7d03ad05461dc8150879719f480e438b82b206ba1c4c3b720f502860508c9e870f15ac432429986de0a621abc3c5217106563de819483a30ec40e842e1879241ca16cc5ed2569098e00e8dac84ab07045a342078596081a100c17b1789078e2608c488283177466c40dd83860952067c66f1edd02563ca8c12800b033c04a800503e2286a067c0cf03e20016131800505e22452068d1f70ebe4b02067c141019e03441dc8263000a0bc404a89ef01ba078c39c90ab119e2354829883706c6082417082d901e20e2c1c38d9b22d624b478789a483c7033c04a8a5481bb001413182f1012a241a067c263000a0bc404a80dd26e22d8405f87bf019e176c1e580df24d6078a0a0c0951492160c06f809504c600141788925040227bc49b8739215623543ed814084030374131800505e2025406f83cb0f7e4dc43d680bf16c2078e1048dbe81bb0254131800505e20d3c06880df04ba0d441e585db24d6078c34780dd06ae100410082b281bb001413180d105e202541a7825d06a20f2c06f85db24d6078c1048371124e0e24203868f0bb643143d580dd21ce069c7874389934a2e3c2b787611e4508062ed926b0f260d8c1048201180a17fc2b78053134a1b0c24185010caa06d4295811d02be164417681068523206c833801684471de400341e38cfa078a100c20906c63b8a0f1c20925463cba002c005128105061b19308800b00144d140fd84122b02002c2630282071c07e822301be1d441c4809505220ee4251873d2016233c82980050af240b467987010eb2078c4ba40058a6e0fec0bd8fa70402202c6799239124e00140af8eb68947037c04a826304460e240a0829107921d444f5915117ba1372148c751124a25b42bc915119d20f0481688cf20a633cc380895f0eb2078e1b8871b223d050607e822301be1d44131809506a20bbc39e900b119e414c0a081f10af215ec380837102be1d640da911f104615820a0d00b11aa20dc39e890701f60b8207ec2630946088c4d285670bce037c3a883890dde16f404a84e309f62f1c0f181bb028203f20f1c10f01e2) (ReplayFast.packedGroup 6 0x42f441a815b02324374607809d02863924539415b8e6a171c5754143995e056c2d3920e822f02c406280ef07ea2bbc04ac5d7037e0f5c92b904102421ef483b8095103a1ae493040ef8eba031429b80ef0eda045c3cc87c70bae1ce4824875102324374607911111b6182c81785a70ae614b44c784c5090a4d2486890fc822f4da4077875d018a02c457789b324ae045c52081eb1461045e16791b1021203c492b8acb15b2489c1f6873b0ad623844718a25063e2c3c44187db0b8a2b14217851b0f122b1c205867717fa124207cc3bd1e6e23543ed821b159103be9b480c501f203bc3cc87510f8e2ab41de8fdf0bae045c0a18a45148228643ae81510ad6171c79b86a70bd603c446b938d1cf620a442e4143835a050c57a41ad863e1cd44c785c70b962be45734117877a0f4c827904d01e2054452081f115cd03e686e82b881df4da4077925715dd03be15c80c51fbe175c1e9904f209a03c407740c582f2031405882ab0376031417880b1079206b497980f903be00143cc8b270ea2045a0ddc1ad01f202c406283f105e206ec0efc14f03bd07ae1aa873b0ad617b481141df800a25ec4d68289126506ee00281bb1c1626da0ddc9790f8a07ac8d841ad81620a9c06240f98162031407c8799079240ac7234117800a045c3cc8a810da608247994117800a0ef45458a850ad6274c79b40f9800a031405882ab06e20a9c17880f9236203c408b859314be287c06e8a58822f03148d88109215a0dc42f183c91c8e02c4155897905e214dc0df81df022e087c7064117818a0bc405883c9054e391c0ef90ad236204242f182ab12f214dc0df90771736352404981ac81f300145468b2b164e1d4416b40dd8e7615ac3f040c5a6d20312058c0b1256603e44b240b192a603e4103825f01ba1e6408b83f30376203c949907925360dcc2ce87c50162330438d9299236e4f1465241bb800a0bc412f879915562afc593856b06b644ca08bc0f9040e097c06e8117018a0edc15780b103f60d348964117800a2aac5668aaf076e44b206ec00501f2081c12f853703761db406e8179022e4ac41b98c0715c2495433440dd81f2081c12f80dd256207da06ec00503fa2aac5618acd24ae44b455f83b30ad60374535425f800a41b42ce90791571081e00280f9059a081c17889ad059a0014499897b15c647da103c25f040e05fc06242cd800a03e412f8799059a0f241788e470f8a0ab45b78a2d157e2c9c53585c707822eda166c0f904be05e41e78117060a07fc39983eb0b8e03148df8c1c84bf00140bc92b1136d081e0bc81ff800a2d044d641fd800a2bec9588aae82ff0014252897a82f300144b440f981f207f40bf410f950e1a9c3528a7e81f303e408789f102f207fc08c8aea840329dc1c18ae682f303e4087817f02f207fe2eb85f51cf63a4482641fd877a4d9a087c005021e25620fdc00515ad043e9b4800502fe043c3cc80f9059614dc06283c905e21d4459381fb0eda06ec82482ad080e340c9798faf1eda08b479c41fb82ae0dc4836859d216a25dc0da410f82fe07ec1ee810e83f700140bf879901f214dc3e289b5130e4d9436d875d171e41920fbc005164107ae85683d70bc606fc7af417f800a03e40f5895d12b2495c4f8895502fe253a0f5d36901f207d44f88fdf12de262c92b89850e7615ac0f541f5800a269a0bfc5ed070d03e69b480f8821f00144da836111be2ebc32f89450b9626b45af899c81f3260c17881f514a203e44c1817f021d07d64c182f101f2050c4d1415b981e076408c810d0166056c0d7805d1ad1050e2e38734821f043c0028933000a0bc416580f90f322c9c1de81428377001456e4143800a2eec4d6410f800a2a6452183e90376050c07c83bd0e7245ac5db88e10b8e172c5798ae9181e437445c809d14f22b942b9810f226507c62e58bb682ff3c640bcc0f102a1050e07c81431252248c49a82f1126217b46f38a528287050c07c8179129e0bc478c895501e221420bcc14301f205e473b8f19013a03c417885ef02fe413c1de8151135e20944a1417f877a05444d792f7133105e60a180f9077a26240bc898521ba303c49e809d048e20b43ce41798b8e26242eb90ab02a2235c07888291cf6413404e83d3127a091c4574143828603e20a8c4ff0ad60d120a1c0050e72261c4da82f1135a402c2b589d281f34da44c180f913560f24165853726e242b48d892d30f7e1a8c04e80f102124984723820f21a21a840bc81510286288c4228a16828714dc3b68a631526050c3b182091d0d05468d887bf215a49849b886a30d4203c404e82f102a2286c1dc824704c2209c4428a4b202629420a8c3c90f7e391c351894102a225d207ccee713060bc407c8f1901e205fc0f88aa5144e256c54f41f1930603e40bf82f1163615ac39d8363226505fe3e08a351c1503e60028983136e0bc48d880f1000a26b44ac80f9133904863de86ec821f42f427240f98b8a1792077c9851252256c4c040c595da00160028565018903761929132800b03140fe891501de03140028121134a07dc86e8c65126203741d3893681bb00140778c6501b903be0778585018a00140909369134903be25f80c481bb03140fb800507f617ec9d790dd126204844d285e725620e1c28c40c581ba3b5406240dd81ba0014156898281bb001407c810f000a))) (q (q (ReplayFast.packedGroup 6 0x150c74541439f2a08c47a141419dc61a6476f4133a2a203d473841218bae41e406e4117a0523bcc817410f8be6312a084c5d70dc103f675b81e11c5503e607c8a2b0e6e28ba07cc7392205037604a89a501f2037407e85f30bae182c65787c681bb03e404a89a50bae2ed407c80dd012a26942eb91b481bb03f407c8095134a17cc2eb80dc8207040c88f88991f461dfc81c41038e66229444c901b0f0a3e9207ec0f9012a26942f9806d190e0ae207cc06d012a269407e80f902060504084831b149a22d424382250ee60752084c0051c621d44593810e820702544d291b1215a18e492b81a5020620740ef814321cd040e31c81030e1a2e640a1814e820718e4873815a81f302544d280f9023207c40db40f9812a269407c92cf02b20ddc0da40f9800a040c5938751028203f403680f91cf23cec08b812107be06b41048178820703f492b8103021220749668bd5220d042607e810917321c343e6410981fa040c92b92cd0e36441a081d1b10212495c07e806d215a0f5c2f18095134a050440e9261259a36d4099810301662db20a0d13501fb02544d280fd02fe05040f581a9035606ec2ee831b0a0207646078a4d21260e44322919108524a9c629856083d7050404a89a503d6046418d8c0f149a199c056d281035e0d240568590828305fc07e8095134a06ec08c8a4d028207c423d877283e306bc0af8376837700140dd80fd00da1d4459381eb10f6043e0878f3a83d7001407e8b270ea206ec04a89a502fe01b481d8005164e1d441bb8da502be06bc73e89fc83ab177408c8501181e424c7d58c2703620574059417f800a02544d2806d063203e40dd80fd02fe04640a0813715663eca0ddc0fd0f9105fe00280f90ea22c9c775810fa5f205e207ec06d012a26942f183d7236242b492b81eb01fa069c0d5810f103a4b346da81d50375043e3e691b101fa06ac92b81eb0ca605fc4c740fd83d6495c8d88095134a043c40e92610c7e03f40d2814e8377001492b86531c16131c0dd410fa4ae07ac32991b1021201b485683d7012a269408792cf259205643e68c370d7e335c05991d300ca1c7c3fd410f83d642b404e91b125a601b410b83d701fa06943e680f900fe2fc40fb90d107c2043c66b40fd800a495c0f58653012a26940da815f0ada2b344c784f701f907ae85691b10212495c03683d70bc602544d281eb103a49849668db5170a04cc08180b31c1607c40d58717092907c60f585e324ae2074930863f0ea60f5c85691b1021202544d292cd1b6a04cc081806d016630dc28391a7042e07c40d280f91d3a387477781e1022d07ae04a89a52362042492b90ad0f9a07ec0d581eb087a02cc65b871f092907ee3e690ad013a46c408492d300da085c04a89a50d8e023c96481f1034a03e40fb83e11e12043e07c8733000a25140878853063907de0028a430242381a0f8d0ad25a646c408486c70126495c2f18793037e06d413d81eb892632c424841dfa4c220741eb85e300da02544d291bb149a4b346da910703ab04cc376856121a2111a0ddc707132506b60028a6b151a197c5424195898a36ea0bfc71f02a1056e88390a720b105466c38d7302a23c5c2338fca82a311cc9a2414fa59a1d4c39387f70ac1050e3418481090e158452688390eca1d4a090c00514f208245574117800a450a087c005106a42f44b487e7128903f66c38d731f2a11b47ba40f9800a0d7c1b18aae819f0014581406d819e0a9c0678d65209e02544d287ed03ea17cc2eb91a90a52182c3e184f9012a26940ae80130022040c21e80770d8e0364927806c81df2d2431140dd8c1631843e340cf83ea175c04a89a5176a07d406785d7012a26942f992ac819f02544d281f50a520f4c2eb8d3d209e076440491a90be6410446686b50f26004404a89a5037e13e424f8103087a01dc06784910c722dd2058c3b103a9025604a80b101ba0aac1f8929b25624acc3e240dd812a4acc06e81f701f22dbc07740f981ba025495983cf0162092429e81f701df00144c3817f03fd03769588095812a2592062c5f519ed025604a82f10162031407c8f1901e20aac4f880dd01de0ef439c8151021e0d5489c80fd0b16432c52d410f95b209741538a6e81fb0af41aa8833153503be0778a6114ba28e42f6873b0cfa0d8c59640efa44e238c41f87db15362b6456d867d06c61cec2b5879081bb0bc407c87511e3203c415589f1054e0dc407780dd0e72054452d82d7143903765308a5d01ba288207cc2f105561f044388021054e1af2077cf19021203c473b82f105564a7c153837101de0ef439c8151244e238441a88d12276043c7068c6d05760d8c16d40ef813a489c47090bd106a03bc54483b901fa0d8c12d40ef87da1d742f7873b0ad60d8c9444095a6d202c406280ef022e1d7429b876d012a1ce409080f90bda050c0ad814f094628c42b983552069056e0ec838f181e43740588537269228fc2fa8a7d03ce44445f0889b177e354c8db8e4b0e2600e414d8007120629c20a1ca41159631940a783e70401048691388e3107e2a6c5644095816203140778117028602545678a47057a0d542fa83f915fe079a04ac0b1018a03bc4d992572362048404a8a4101e228f41ec8286828706541678ace822f4da40628fdf147e045c39c80b1018a03bc1fa80950bae489c39a88e10b96) (ReplayFast.packedGroup 6 0x26945c7855709e21d7480d41f183ce0dcc0d581f503521f0c30784f30b2a16dc3058b8f0b4e161c93a8d450f86183c279875103e116de0f381f50f86183c27983730baa17443a885b703e307c43e183a08b6f06a40f381f50f8616545c745a19a863c0a2ccc1c50386206a2cbcb3705710b6e16d82b88b2b3c0c2c9c59f1a863be4274458f8be6183c305847f1801163648885f318c246846a1891f0eb2185438043898b960e222c4c5f309d611ec2c4458b8be20fb40f790a115dd1626178855c89ef13dc49845878066010c21345858b0a07bc98e458589ee1cdc48f45838b0616147e384512009161622b844f1f9d160e7f88fbd03463fa2021c5d1008515fe78d8f0108a23bda2becfd9203211447fc457b8be60bc4436828c859b0b3449b41e783ce15d62ba892e8af319f42b48ec28aeb15cc97f44b389663eda2b9c12103e9079e0fa81a90bea079c1ec83f9130617d415b8bb3190e26ac16689a28adf3be458e444d9f363dec2288f8483ab11340ea4417889a105a21bc44d086d11ae235898e8adb19fc4c7446988d2263a038c071131d15a62be898e88cb11944c7447188e2263a2b2c575131d155e2b9898e8a9315a44c7446188c2263a22fc45f131d116e22d898e88b311644c7445788ae263a22ac455131d114e229898e88a311444c7444f889e263a23ac475131d11ce239898e88df11bc4c744f18d02263a16fc2df09e109461b68250860b039418240058d4200120cdc36f033514fe12490768a7b124c87844239666108a29ac4650ee1081e1b78206829f176c0a7453387f60372296ccf103e914a62a9872c83ff0e5c0ff41df8c76077a1f5c493269908661f582188a37104c5c84519a3d24db40a8451785e238ea231c63b228d04a600981288347118c4c7418d8346063228ad1c70a02422227ec57f131d13ee2809063238e054c05044f7922e07bc4c242df85be3acc2a3901a89e33aa47f685451ff5139662b85b889c3124418c84ef04e9137e35289aa85e717cc17944d98f864aaa264c611235112fe2a88557064101ae339806b0be6112a256c92903da2442255c76d020505c602d8c311dc205c2251c1b7032f064447d418190d206040cb40cf835e033a1a5c5b30b5e21bc2a8834a892b12540cf81891a6d125675a81851b21068e25181a31d5905460a88495131d063e4c7868f02a1062e26f898e830306040c7818b1a4512962568bf6894736140c78d2e892717540fa446d803a43dc49584b51aa1119e3ae89a486bf263493c835e80e701cc4c7431989260c644c7443587c210d222ec2cf1b8e12a46e4429b8536263a206c40d131d10d62f6875d0aee4a22211d0b501b907761e781dc8773161c4c742c786ca15dc3ae85ed058d02461f383b8806f007401b827101720714048851c882305248f343e98f8607d21f2c7c1098e18321efc501116d0f763a3925c87774ef43ab43b986ba1d7c42f92891186162c64643a18e1e0e843ba8781205d0e8681e877720390cbe845892c8453357c2a28d28819f2c2447d408192564d82033c081074214fc1978067220208a418c80cf0be60bc45d543b783e607e448343b38b0226121d3c429272e109a1d0c1a9010a06a4880853f20d64762063c5811345020690980810a7e031c249898e818f0cbc0d49163018d020629f832f089a020418c407b80f6021402f848a84a30afc1f78250870b0f1442743238f7a10420f4c5d71cf64134626805903d10c763e18c0286370e1455d409981320eb218cc319063a0c6c1918d7c871f186c9d14387932247ba1c2c7390e762ca21c1c413172d0d8664a835f90fa00f49bb43538ebe28020c1cd3303063492179c2f30c1504ce3a8812d02650d46048801683b314440ec434f97b612b418f43499f1e0d247d486f71f410d267c783490dea3e7a1a4c6f31f1d06367498d63031a3e221a2c9c713bd0c961928f57045e3c02192c23d046e3b32191c31d08b2363218fc053269e4a3c6aa431d86320c6c23784571afd0c6e23984710df10c6622e932508ea117c7f24309861206840c38eb486133e640c48e98860b09d4073884b16710bc62cf84d885df0c2415f837c85c330cc7c342df8a82150c75f42db86461f1a16ccf49046205e216bc38f18110b3e7bc8f8d0956373a166c5c70cd90aee1b792ee84ef09dc36642b1a3f2109c40a87ce85271684158428d9a8646a2104c58104110a2630b9332850f498c4d2421b86ca086a13dc5010a1204ba12fc47f0fed0976347901684b7183c8c78608844b0f74146421f8aa6384c2dc420986ba082210dc5ed0eba15dc3c6421783822d642dc82930d3a486a104c75f07ce1cdc42f8be90fc62302103c2bf127e483209dc13b244e223c16c41bba0063bcc80341ad874a1e4c3cb8c6f11920c0a0cdc29909cd06662bb8cb282cf185c0b341978332065c0d1819b1a3d06666958e95033238ca002caa910e200140dd86a9035904f609d813d146d080629a908683ff0e9400e830083af0bd40eb41fd93e207d20fdc5770fb107de77a920283e312243fc41eb80b2023c86c8c4c83bf121c019842a83b311a442c90b103a90016002899c83ab00142c441bb800a2a0a0d6c005163d053e08f87490a5d05060a08143029e08c474b85431f0505fe11d82351dad05e67b28f2b045a3e8a0adcbf3199a150c651414f9e7e)) (q (ReplayFast.packedGroup 6 0x2441b683ef057e06ec0fa81bd0f8200dc04f86d31552006c1d6808301762ee2084c09909c902ee1c7810881070afc1e283ef075a0db413a81250176185c1c782410686020c5ec412583760d5a05dc2bf078a0fbc1d681bd0f8206ec1b680bb0213020c15940bba3de431c338866f023e044c2918c5d0922122c4cd81710c06085a04fc9a507560ea400e830301761b4c554875d000e41c404f40bb84fe18fc13b403783760afc1f7836d078a02ec05f8149227a00dc00b9167054e45b41c28303012614741ab8251039609d42d185ab00aa134c248930f103215641c79148818f06ec4d44091821207d495988fb1e32049407881fd125e265c4d180c70be20fb40fd89ab0a5a00841f78733012225d20fdc5c50e6e1eec47088d103761a32084c10902ef06ec33c41098556265c0fa92b311f61a045a081fb0f82042433c89a30b020dac20382a70da62aa47cb410983ea1a0495981fb0f820f3c73781091682175c33f81bf04fa14fc1f88b93051205dc203868082ef23ec15386d321a205dc55490e1092a428c45d874d04450a261f8836d057e448c14f82a7051236ac8e58aa927a909f60fa8681256623ec4d486e904fa0db41ab869284fb19fc4d481f5256623ec34081fb0f820f3c73781091682175c0df869d02e6134c92a90e10be6004486884df0d46007413e82ff05ea087c11146a3818e1b9234ec1f5256623ec34081fb0dd2101c18441fb83ea1a041e78e6f256623ec2eb867f037a182c2f989a502e61db4233818502ee0a9c374867903f51a060fa92b311f61a0434cc1f313051a3684c89a88d071cdc49b4681925e19fe33f81f503fa2ef415c467f83ea07f44f28bbd056d19b62f9850124ea12143ab407d8ba201f484f8b8c8bc33f5439190088b8319b42e085e106663eea336cfcd202a114c7f7466997821472333c3b911f5115622a8fc11ade117c7da44558cce11ac22a8fe28ccf35ec2288d848cbf21bc7d646558c0a3262329c3b90e7233fa321c3ed067518e68a385270c43185c24f8011088d187e347901485df0bbc1bf4619996a11cc6654615833a364221ac3690e6610d2309c6131b1d04ae09580691611184e22d8fee8c1f155c98c46019cfe34cc1178e8c87270dbc15f809b185e0e6c1c99087034a32722ffce4b053517f63ae916b1e3e1e222fdc7a51d0917e62b48a508bdf17bc2fc833308c2363a2fccd8108ea3fba2fbc5f321822eac27445ef9b2e405422f8ff4831f054438d818e8bd738048f581508bd3179c6c78d7508d2365a2f3c5e71f9a11d47ea45e7894e11ac80a4099813216e22f2c8b308e23f322f1c4a3225205422f0c5c11fa9177e38d8318894b160c37f810288bb0d648f642cf859e129422e449f8c32108424f44ada236396a1dbc5c90b2623ec25692cf076d12b60fa85d30b2623ec2e885c9259e12b41f783c506da4cdc04284090c0a05442eec1bb0d1d164e0fa815f06de164c0da45db881a3f4a2c5c58b09ed176632786ff1031171e2ce859f0b8d17262eb81f48b8f45cc2ad45c38cfa155c3c742c7843605f416345c188d211447fa45bf8b0202421afc12d1ccd0cd60b98b7907e617d45c5430b821e24643f285f5038246ac6a8849b096a2f0c9c1826d13220c2c1af424984920fd484083348b7b12d429345bb9bb611446f244f589ea07d2077c6b101dd16de292931487a320041e8456f9b3e11a46bc45678ace388471284531c51159e2b38e1f08d2389a2b3c4510666388a26cc1a9005a2fba24ec49d1bca377c2288dda893b12746ec84531bb9127619984691bad0f06348810286574c2c0814095812a2692170c2e1066611447ed42e1a036114c7e8408f811e45a414580d6855b07241ad890e84c317cc6a8406181b2035c0309390848f0cac91a4189982e06247c085471f3906262a182e0830b062475c81851b2506260cf81891a7106ee15682ab09b2159c4a0899712a612741e08247037620a466141bb83ea06ec1308d0b1229159e4d581f50f8621c438b83be89b313640fa45138436259203dc07b02a10efe30781f485bf0c740fa42438bae025478189a483770efc94b41178be6045c30181ba83cf158423f828c835307d40f380fb0352090a16ac60f1dfa12142d3927484870c744d441a983ea079c07d867d0352090c5c7851308fe122416f424383ea079c07d81a9080e163a0f8c47f08f6232a07dc1e706e606ac0fa8f1903524e441b8834d03e21a3c2db8c59063615b42b780fb04860b542b48a2b154e2b0445491f7151e238446890830acd0b563a88e652032072407c8de51d8600b45f8424393f627a44ff89f70ad21cdc5ff40fb83ea079c0f8868f0b6e0c6c2b68c5906e606ac0d4856f0ea23c649c88371069a03ec121873b0ad24062121ca0113da28542f892ba81f707d40f381f10d1e16dc18d856d18b20dcc0d581a90ade1d4407d91511cd503ee0fa81e703e21a3c2db831b0ada0d340d48371272206ac62c83730ade03ec03785bb01f21ce416a8adb0ebe1c044718821048516ee0fa81e703e21a3c2db831b0ada31641b981ab035215bc3a88407207503ee07d85691cc915be2e893770a021b3c653431b835207d40f3837303e216dc18d85f30ade079c0fa85b70b3e101c781431b98b217cc347912b0ea20c6c27890190ad226ba16fc2df134916de0f381f10d1e) (q (ReplayFast.packedGroup 6 0x25e04b817f02f102860fa81c700aa0484050815f1fbe17cc30281cf0352204409b912b09d200bc0ab85af0a12030c05d80dd084606ec0ca84f90d1e02cc94884f103f615f407c87851d8507ee2268e971c36078407c41cf838e04840e7812109e6071c0af81b506e2028416d41cf8e3e13e20e3c1c703974a1c0fa41c782be071c0fa82431e0616840d781b50b8e164c3b392fb088d071e0af81c38b2a07d20dcc47508d63f720bac56f1b2904861df815f024205d40da85c7035b46a40fa418f88e2115c0d18d6c83133e0c0ef8f7082eb07d40af857a8243057c09081a9102104860af91c902420d1c1b88d691a860a340d7818f01421f243e68cd714c9048602a815f0ece15542a784470022002c7868151021a06bc09083210996059658281f4824344a4214849f0a4d04360868121197211d45a6412188e211bc5aa410d8c322d42050c1f501424a7c084810c814307d42f9816501420eec086c1f500aa057c0c48750814307d409085f302ca057c2ea87bd0f4a1e9c30484f9014204340dc81ad02ea4b343fb84e8837300cc15841758a1206b45fd802d02621362086c16502be06bc423891b0fea4bec9668447053502860fa81650f7a17cc2ea860909f201540af810d0a02329c0ba912b0e7e1d1405087671df2472431186870016126410a88bf1aa106b60fa805502be06264238189181505960fa9287035a0dbc0b28750835b48a40af859482af0edc781815f140e17cc1b788110aba16bc2d88137023606b42b0876513ba055c15f82270c9e1f1c1f58f130a7906b61b782bf18da083400b915517e20e4a0c4c15f0be60dbc408855d0b5e15841db859513ba0bf48f28299176a0dbc3748c2918ba193c1cd87c70d3e1d020bac5f306de057c08f912b10220aea0abc3b71769031e09280c6824f0d943294125932e0f0c59e88cf107a414c35286ef0b9a071c0fa81750cf20fc4092892f244e1c048fb81ed134a1d644ba88fb0be60dc46ae815f026e06d40179116824b07d49c88135024a26943738975004a055c4b2821b11f504960fa9391026a1fb4967828b11f625d43af83e704122adc4d18965024a1404093841f24e905d6385889d125e269496789750ebe0f9c3db416da56614ca0b2c5d51e05049694387c30ba245c49678055061613e2084d1ab0be6057c1b89381238e06d4337825e80fb016c03e40bb8f82048204fd2b300d9025e16c8eea80c300143698006806f00dc030809704ea00f4216863b004a0f0204bc3071796128a030c037004a0f14030830504ea047c9a5937d06060e8c1d28097228e118c1e0409783ea23ec29082750ba2027c084860308ee16e405d81250ab6087c00880971d9e4382092c33502e621fc0ba40bb83ea4e0405d410983ea45c48d4817301771db42338184813f07d44028485235212aa030c1f50ba200dc01283c506020c1c25182c10a3e161c0f884850cda45c44d2876d08ce3b240d8818911f6064c0c38e36806f07d421990f7006e0ba417584a3210a12141784037a1ee3814153843303ea06ec3748679006e4a1c8d5848520de23ec6d1836b18e100de1e2809f1c0a0a9c0fa8433004a1ba433c8037066a047c83782d50b32368a01bc30920be23ea012c3c503ea06f41f782bf03761f0403085f3004a02ec00e8433006e174428086d31552006c0844037857e0fbc1b683c5054e00dc0418c5d02ca05b46d181c521fd02ee15f836d078a4c8c1c24083a61e31fa01bc5af0b6216cc28383ad04c616dc5e0402583ea01842f981bd0f8206ec15f836d078a009401b82a706ae02ec9878c7f09221404283805d01062f4a05dc3ef06da0f1462e8819040a05b42ac849109a64b9c273403783760d5c0dd81f5037a1f043698aa90036018401282bf06da0f1401b80bb21d6007466881ad0f0e338a05dc2bf07de0db41e28c5d103208140b685590402124201bc6e90cf240c47d48787203d00960fa81bd0f8206ec15f83c500aa177401286d31552085c00d85d921d64c3a012c1f5037a177402a8061259e14dc0488037037626a43e082bf07de0db41e282cb04ae0a9c33e8125038602ec1d681cb04c609ac5e085c10e66009462e80518ffe0a6a012c24513520a848ad81b91dee3f5c7dc8ddb1c4618c4012820b0cae01420dcc1b91be236e46ef8da90cae2e0c028c051087106e62578913134225440dc8803039e1b6c10c88ce83874c3c2ec4125812206f401b82bf06da0f1427382731b4607ec00d4061857e0db41e28061013e0492030c06106da06f4251836d078a139c0ff82bf0062421c3e88da316b2070c2cc84c123b2193a092c1f5037a0184092836d078a139c0488037037626a43e082bf011a085c1398da30cfa17040fdcbcf19122e0425781c91225018615f836d078a018404f81fa842f1b4c55485c083f702342ee829b25421ffc02e864e8177328464484511995027e87b9360811b11242ec406183ea02440de80370f8206ec15f83ef06da0f1404f80610b4a174430283ad217e0d5c0dd81510916017c04182b309a615c2041c2a709a60942030c1f5037a06ec0418357054e0f14048836d07de0afc3e08037013e26a4374867900c219f46724061837a06ec1ab82a7057e0fbc1b683c5075a098c125824d1782018413a8ecf011a16e439485231b7902363018151011a266c1204083878a) (ReplayFast.packedGroup 6 0x12960d680db077e124c2c384a48b0702f40fa87850b05161e3868156894b06b4249826b0ea215f40d481b101b603bc252848b0b0b156408144a589261d448a884a48afb06dc1df8715077e101c1c9457b807a43ea2b8c36f034e046c0d5828d0d2211342f5456f8b0a1a0c27b4569877e105423e90d28aab15a427b453d86d6426c181453b9fee117c6cc44598496149205ec4590a76115c05e453b9ee611447bf4533902a040a195c66f065514b680a8fd50346402222ccf811f12113c7ba41f583ea3f047db84591f9507d60fa8fe308a63ffa0fac44f08ca3fb206fc0df03e9037606e81f48187030c0fa416d82da07d204fc09f03e9149e32a81f480fb01f40fa45238bee07d2290c58f03e9045e08b81f48a3f16240fa41f183e207d216ac2d503e9090e12181f48a3b4e040fa41e783ce07d228bc5a103e913a627481f48087010c0fa4509a4ea07d2130c26103e913ce69f81f487cb0f940fa406b80d607d2277c51703e9138627081f4821f043c0fa417182e207d2273c57b03e9139641d81f489bf49b40fa44d3a10a07d2267c62703e9132657e81f485e70bcc0fa43a7874e07d2257cbf903e90c8e19181f486c30d840fa41e983d207d2255c7e503e9127e62d81f4851b0a340fa448f98b207d2231cc4f03e9113626481f485e30bc40fa4293852607d221ccefd03e9096e12d81f4882b3c0c0fa4411980607d2062c0c503e90fae68a81f487b318340fa4225844a07d21e0c9e503e90eee4d981f4876f3b940fa43ab995e07d21d4c41503e90e9661f81f48747318c0fa439f990e07d21ceccab03e90e4e63a81f4870f311c0fa436b994e07d21a8cc4b03e90d0e5d981f4868326340fa43358cba07d218ecaf903e90c2e53e81f4860b123c0fa430390fa07d2022c04503e90c069bb81f485b73c640fa42d9a72207d2010c02103e90b3688c81f4858b4dec0fa42c1923207d215dd11103e90ac695981f485574a7c0fa42a190e207d214fce6f03e90a6e73b81f48523416c0fa428991b607d213fcfdf03e909f692281f484ef39ec0fa426ba35607d2134c61103e9098e8cf81f484bf45c40fa42518eae07d2126d0cf03e9092e2f981f4848f17440fa42458f7a07d2120c5f503e908e63e081f4846713cc0fa422789de07d210fc60b03e9086e30481f482b7181c0fa41098c0a07d2082c60303e9036e2e981f4817b068c7b8408783ea0f341f5904120c1018e0728247006a0d42025c1f50b4616d41d585b10b56182c32a84f50f261f1c0fa85a30b56182c20381f5009616ac1d585b50b62168c305865509ea021c04f88fb00c61ba433c836b18e5018e04382a700c5021e0fa85a30b560eac2da85b10c16195427a8ee50f261b4c5548b7d18de08ec11c8ce309122d6a031c1f50f2616ac2d1860b075616d42d8865509ea1f1a025c1f50b560eac2da85b10b46182c32a84f500c6012c244847d0a7606d405e815f134a240404340bd8b5616c461a855b134a021e06d8087047208cc5bd8b73017a2dfa043cc6718be150463b404b83ea1e4c2d585a30c160eac2da85b10caa13d43e38ee5010e04140378407185a012a082c1f5010e1e4c2d585a30c160eac2da85b10caa13d43e38ee5080e0414242815b199a056c63587950b560e7c3c983a50b621e143bf8ceb19de231c084415b873e1e4c1d293c1273622ac084c1090682057c0d281ff070d04263c98d010d22324c08f9192820b30b45a9810516ad021e0fa85ab075616d42d885a30c16195427a847f099e06d488e939b199a021c63540f3a32e3482031c1f50b560eac2da85b10b46182c32a806301e611fc244810903fe00bc2d5839f0b62134c8ec855d18ba26943b6939b02b504260fa85ab075616d42d885a30436182a079c1f50b6a0eac2d885ab0b46182c47d865509ea1e4c10f80f30211087e0fa85b5075616c42d585a30c1623ec32a84f5033e06742678c668437195427a84ce80c707d42d583ab0b6a16c42d1860b0caa13d4772801d07521e4c3e3821f08fe121410d8227082204b48dc88b70a56039406f827f070e2694002806319a1089e3c9874f192645445eb421f91f6168c2d8821f0e9e089c29780f4844f2f340cf8b34843f23ec00e83a9075616ac2d187930b62104409688b704fe2aa4668819f16b5086e0788c9301e9071e79481c68433476c0fa421783ea027c15389e511f6260c100c1f3125d02ee05d899683f7124414d41cfa166105a0e3c80903e906560a0823b045a3a320c5cb3b162e2d5a0bfcf3d03e9055e40f920a8243002c92d410996a606845a14101834a453a032c06521d103e60cf8b0681df190488640df8a1213a206ec0a102be13d414640c382be028427a87bd01ba037c18e8bf9068e1d9c3b28759073a3f7c0878c61036a04dc14980d90b4601dc2c482af0d6203bc061827104d20524325813102020f6427a8bf9063a13dc07c82cd147d03e618e84f517f213dc2c5858c818702840af81b500ee04dc1a387670eca1ac484a829102160b1406182d706810376384806c818701b43e480a102be030c01d88748187013c05084f517f23f7c8a6820f04e210c44cb92ff0ffa0b3a036c0c301ba03e43e380a102be0fbc0da8137021201dc03c82511a260b14159806d026103e61b887c681bb1f14061c0a102be07d415b83710b1e06d205dc18b1351))))) (q (q (q (ReplayFast.packedGroup 6 0x40a05ec29301b20acc1389094805700a4015848b0876092c10d85a5077e06940f380bd056e1dac348872f1b4638ba05ec02900f212bc06280bd10f60a9c98040bd8496086c24985a50b460efc08582fb05d2093c902402b80f2092c10d84930b4606a409b806d04b60a9c10782fb053100a6245843b00f2092c10d84930b4a168c07784af020206a405e802902be04dc03681e707ea1d9412d802b066e037433482fd053103761df87510c9610141c1402b87ea2d2c1028130805303bc06e80bd09160a4c26f82f1035214dc0bd8523005215647a081790286143c0ea88932186105c5c3802b1e4d050e1788523028505e60c481791ab63b4c73f84a9061e2b4a0c4cf9f1f4612a48c58349161505e61168d5b02f212a48c58b0b0de63d8a014c2f10a4603bc06e824b043606a429b817b1a8606940a181890a2200a20c4ce5506223912014c029082e218444a81d502873e5478d822d1eb5037631a862f1e4d02f62458079020206a40dd80bd01ba3e4c125821b092612bc2ac8d01028606c206ec3bf0352092c10d84930b4612bc0af813701ba030c614819b1f2102f61df81a90376122c21d80790496086c24985a3052603bc26f84af020202f40d281e703121d940618c290356192c0cdc33d03361d420d5c6230dbe08aa061cad10186066c5a58130831306ec125821b092612bc0808d01028706ac14540bd835230644cb84a91cd2162480a402781be000c14980f101de137c17884af020206a405085b300fe4a8429186dd0062009c411852d017a12a44cb40bd80a63d647c5402785e2092c2ad80bd05ca009a06fc0f1020206a402d929100be01dc02e92c90142037c2c685671d523fb40f085f881bf02e42268469046a3d3a05ccf7108d23e02001c0f1020206a429b817b000601e40168031005e028460c81b10172050c0c480df1dba076477141439ca2393c729882308d2395206fc537031219dc06f90c10ab2050c7ba877b1ef9050e33b81d90285062613b81c90ab23dc47c081891f0507260e48f7110463dda0e4c1c91046246c17941c984ee3e547d285111b9a0d4a05cc1a9000600bc0d8802d00f2028401880f1020202e48608559104607241169104862308b472641c984ee0d6c0e48e3d1c8a11a472141c9a20a0724188435b9b6e36e42348db086230d6c18882351ded0c4623485111e5a0c44500435b846a3c6a0c4c5110bba13da05cc6c3005e00b413b8079014200c40788101004e1e1c11d8efe804f3ee47f68e611bbe14440e4835b1401000e07881a90a6e05ec03f847f091202e40d280df004e3ee47f68e610a2200a40ea8893218643e420b8635031218bc7808db31fea0b2c02380031bbd009e0bd8537035203c40d280df0f0e009c226c2351ea9009e0d2817b0a6e06a407880df0f0e200401340df9ee23e047c181d91ca102e603f848908fe06a40d880b914da037c7c085d31f0506260c48fb90c663fe20c4c62b0c523ef206fc44d0ba23fb205cc07f091211fc0d4923701e201fc0c480df08fe06a428f80b881bf11fc06f881b09d216c42908561035206c427a824b06a212242cc81010f4630a41279209067a192c3d486d3054e1f1a19ec2fd1b4d02e630b807f08fe06a42448f8301be206c27485070b6216bc29085610b3203c41168f570f4630a419e8337052e4bc420285730171062623f80df103613a428385b10ac203c42448599020206a40c485cd1fda3e0c1168f570f4630a419e824f1c2a17463c28ff88b9b11fc0d485cd0a3f08ec28f45cd88fe037c40d84e90a0e16c42b080f10b3204040d487a318520cf41278e15089a174c7c0444d8f0e17320c4c47f091206a491b41018496091c13585012122424c284810100fd03c612580f104d6424427540f1806603c432482cd089903c60ef85b5006606a40788f011dbe062403f805d046a3b320c4c24b0b6a077c0788f011dfe0d445e587811e0d03c612585b5081606a40788f81031217441a88bcb0ba71e047c245d1881616d40d48189006601fc02e851f84623cfa078c1df0b6a00cc078851f00fe01742e8451f81e2077c12585b500ee121428f82f102be2eac2e8c22d1ead03c63c381df0b6a00cc7f680f11cbe069427482f1090a20542e640f1849616d40ef8fed006606a40788bef06a22f2c2e6c7831fe116d6019805f114d08763ea88170439163e8bf86f50de6405205ccc2f23be02fc15c82270d76137a049c0b9017e024c26f458d8ac2198c125840e8347068c237858c8347163c22b81a31f71163e2c78fc28b670034008807e8b43168422884691cc1168672e83331cb116567ba83331ee1164e7c584691f11163e2288fe48b1b07d419984691f69162e125858704b5162628884f68b0f1c6c1df45838c761132129c69b04a5010e1238043021a00347b5457b81b6071484b43df84960f7a252c5010a11022e28e808b06d50f7e12383de81df0efc0d6849301b6161c0d6826b01de15ec1df84af02a2069414691e5094a0a2c43381aa8afb1e143c18fca894b0bc412580ef034a1574146866f035a036c24981bb0da60a9c03686911d021daa145c4af260106ae0d281ab049600bc14581e517da486409840ef81de18fc252857d035206b406d849304d6160c85491ca8b07219c2be40ef8afa06a40d881ad01b609ac0778493077e161c2c2848b0b05) (ReplayFast.packedGroup 6 0x11ac644422b88ea129c642421d96aa2d442348b44841f126424d86230882005a0bbc24702262d3a010c2a71c1e0efc36181bb0d1e0f1c2418021222a08340bb89a5041e087209bd1bd221e0dcc09b421da05208742bb82c511f646f41b9906e843b15ac4d880c7122d083e1e382a703761a3c1df84830042383c88a820d02ee269404f809111f646f42bb82c522a24092106c24b05e6087c61a83ef0b8e1022010c1bb054e383c1ce8021049641c433c8467208d077e33c8d6a81ef0c548598b8281c30ae460f82b680e326c407b891e80930a5c18540299a6636748fd8d6680370124014801b08b6117c800401b8092006c0148fe708e2184a024c01b005236046c484570c2500a600d82a30bdd006e00d840b020217a200dc20d041e47240ef801b1ec201240388bdb047e24ac6068ba9270e0c047348def0886392c4ca89d71f5a193475e8e2d0052001c18b80e10112087200dc1df04560834127801b26da43bc0058af104c212d413541df841a3f5411581df0516083a115c20d049e083c00d822b1faa0a14145c5e51f890a1627c87191fc108ae64b824b04560e9c006800b088e22c430b84250a4a0d82127cce3191e18ec8f8420f841a35d49118d96841b006c33b820d1aea2d6c6c7846f1b12083c6d0828504d24724003824f049611b45ed42858c8a339c214800d0016325c458845884d3036c25a865e849f269472585451a69083e3c08d8e841b083c106422b8c7244a2107c4750cee083c2248f5c841f11d423990010036092c236823d1e39083633b85e6840b0b847f941f585ba0ee40cd41e783ce360c1998d9c83cf117c23a8ffa83c311bc2388d9c83bf08cc34741d986fe1b241be418388de11c40c141c98e62188a0dcc24701b636ea0d1c53b202d063e12582470a0204820bac175037240742538fd28243149c10f40c38e2a1a3c09080c3031e02140a8418f8e2a13e2090c715018613e40a980ef0a31030e81f80c30242101c27c818e8337364c80d84611fe5063e81f8121263e091c14482f10bf50486389870d0241030e741903f094500ae061802a83131d741708ffa828f12cc0a385410a863a920a3ccdb1d3d048618c815102864c7a086c15301e2092c12885870105010e021812121dd010e0a38c9700aa14041258247021a16e43108429228e002c0214147a236109419f84270c2e051c18c4179881a13f47e041558496091c84f4153834607d20a4c0db0862134438685a902b503c622a818f08aa03c46b8844f1af9050e1358c970a3104de837930a82031a3c07dc71b0e3a0efa078c45508b622cc7db40d7800610bc12580db06a2020c28090930a3a0d0402a809280db0b7c059824b05be0e7403681a913521ba433c867d1b5e3e82030c0d7090a040416f80b304960e741a881a900ee0a9c36989a9000a03c4012867d01f63e7c80a877f00c103ee1e886911c5e356a078c75122a2158a06fcdcb0ef6374a06bc2df016601e4001842f04960bc42ae815f0173092c10d82f1091609a4348855a8167000c217824b09120bc42ae855b02be30d2041c0030142020c07d80b9034a02cc217868f09b2030c27885bb055a02f62d08e64817302e4050824b073a000c21785611a0213a427384f9081e02f434787ed0106030c4d480d7054e19e433e90370f0a405a06bc9a902ce25045fd85c10d4e380c4d88579126d030e0618f9508a23dda061c42f08a61652059c15300b606942578277016613e205ecd5709d102e607d85730b664c041bd92c92522035a049c24b0b22154c2bd4083806610ac40a81df0142000c21786910ee6040a029c26b0396140427c84b5076d00ae05c8f8280533d8471682852061009e4cb84f70aaa176a001c1a901e2037c00180270cee00a4015807f08ca00c42c9823b00a500ae01586770916092c10d84930b460efc08081a91f263e442ac8751218e06c4323833d02863d02015c24b0436124c14980ef09be0bc408081a90cfa26a40dd89970a6a12a41458079049641b48d392c91a02023c6fc4029804e037c00180f1005206a405e802b0cee122c21d80790cee092c10d84930b4a168c14980ef09be0efc25781010352265c04182cf1eea3de404986f7135206ec2b7877b1ef63df48638751107215643238dfb018604da041c0830f0e08d47a840838496086c2d1829301de137c17884af020206a46128083026e05540a481d3041a024a0aac9970f0e21aa015c079052603bc26f81a92592023c01540bd9ee61e1c7e0402b932e21ac3c382ce805313c4013c0df000603c401380291f7200ac77b81a91eee092c10d84930b460efc08080bd0ab206c42be8fd90ea20cf40a1822d1ea5050e0d481b10f460a6461440bd9f9606a405e8f7680573f2c0d48f770056156405ec77f1fb500ae0d48f77036229b42be8fd88053037c00182f1049600a4018882300fe00ac2ad40299046092c06f800305e203c40d4855b0aba3dc47788801045a3d3a013c24b01be000c10d849301e20bc425781010352009c01484810ab619642ae859b034a057c0158307186a06ec27b91511cc614447f8402b8c7a162c16f9240805301e414980ef09be00a40dd828b2592023c4cb815509521782014c029091601e4125821b092616942d183bf020206a40158c19036216442ac80bd0206191c6d987551c5e417483f40dd8c8e)) (q (ReplayFast.packedGroup 6 0xe143b6809715be15b40c44205823e14c43a48011048e14242d381ef8f8e087a0f4c247023e14242d3821f05e212940d7891b0bfd079e00884f90022091c14880c3219a047c14482f106e64ca4284803320dd078611384ee808b08e414c89ab0b9e0f0c0228351048224bc3309215176e25945ef89a2808b08e44d583c30b9e063c4d4867d0aae08e44d5875d0a6e101c20284010d1e3e5480d83630eda3bcc0228965202e24bc33c8bb70e66081a071c18f0a6e1d740718965037a4a6c3b683f10dd219e482340e381c61d7429b81e104fe0aac4978661135507864ba876d06aa3eca071c34d06e60dc44b2897501c613b44d182bb125d06e6415927c831f063c0dc81bb0385073e39c83bd058d070e11f89828373004447d408f81b606b202cc059011d068674d81a11d7106ce27c819b89ea066c008807311f5063e33f818e835707a401787ff271209f20cdc4f50022021427a801111f60ee438f8d9480970e5c025418f802223ec49781bb0d31054e0aa833e808705440218318829b1a3c08941439dc63bb42a08ede8243172c2e289b081bf1aec0d540398c6a073c5c140118022037a014c247023e4c9a008c02905be00e40908aef0022025448f83b50c5904861b3802905be260a01cc029048a1042014c0390e3a037c008803900523eb41198c9701f747a43ae855720363f442538d9281bf00444d2402980222694014801105b900a613f80110eda1d7401480390466025c1a1833e812f0b841028fbf08d23fea014c011134a00a43ae81e7033500a60088039134a08cc3ac81fb21ee0e3c8a3842504da1da4338809726322d8c199854308be00a205cd319024211d43004097864a093a02dc47103c211bc2a28d328073016c37783bf00720c6c2ef403980224db48f48011077e00e40a882fd02862e8202dc1bb0022016c28c80b900b700444d280df029a43dc07d831900660cfc214807f0cb6191402d805d182a025c0a082d312c905360088095027f036c086c25f2601037e0088449244616d4652892b009e047c72581b281730efc38d815280f306dc0198bee8073004404a803901f6054c0dc825f077e0fa49804067a1be086a028c587063100e6008809500724d542224039802211244d2936d23d209c4307401184960eac00840278496449a008c01100ce009c0df85c9050a108c04f83eb007244840c7402780ce0044028842519ce446c05086910742040c1f4802711da0dda013c0670142004402884250d220cfc894838b00f20cbc008806700a2339c88d83a107d209146dd9129067e009c0d781590add01e6008806700a2339c88d80a1084a1a441d083e9048a0cfc98f801b132e2504355891f03de2bba028c1cb0e3e09aa013cd1b1bd211d46f9401180f2014403380110e3e05d2008c0510e3e019c02882330022090c0e181590376009a03cc71d00a3019c028807901e21a1403380a105ca0a3203cc06700a2208c086405182a2037c0a94011848e140429580670142092c00889710a290046033824b00a20e7c0084051894a014428e4011894a047c12385010a56264403380a104961fdc223821d02a200440ae90630466218c8c98c8310dd019e27a826b021e019c03c81b7036a02e42ac813f02a200f49ae8102827f13d42c340b98632123401e858280f313d417883bf00f2000c21784e902be1c6c05c40df885e000a033c10f09ea09ac0d48067051a037c13f823d0d22054409f842c81bf13d425782df2601019e08784f504d606a411e81510866019c0ac8323095e0b7c06f814d26ba15bc6a540df835213d4087826b047a054421983190ab2019c07780df069e265a06fc4f5021e09ac1468067047a0bec0a8843301be34646e0822f1b7108f627a82df0b15037e18180df05d21dec6f68d17048a1d4417b823c85d30c0c06f84f50cee0c646ff82450ea20dbc86082e886071df43c38dea85f713d46e881a906320bec6f48d1b1be61dec6fe830b21820c0a185c1a91a360cc4181c2371b850bee6e882fb09ea37440d483191bca1ddc6fb8df5048a06a48a8836f0eda15642b881ae85f713d40d481510f0237b417d82fd8e2a059217dc1a91a2e10cc11ec23d1b6d0ba66e28d1d046e37d216ec1bb059f025498042c584824c02156c71b02b50a6606389aa84b70b14497825b11f60a6426d81f3055a260a162c25b11f60a6426d82410956260c0fc839304a224544d289a307ae0e9467d8974855b08e41df4299859e0ab44d482c503fa0a62162c4db055a260c0fc82c512290ab64cb84db055a23ec4d5892f0b9607b448a85c9035a269434c80910e6a2592167c25b11f50b163e383a284b7136c156824104b6136c156825f09260904128828505b21fb409a89a505322c8c509867b16310ab626d83bf050a4c0411c930113520a664d5828b824a2452142c4af012909b6281872709a5093e5928d40847f07e448a422b81ca00ec00b420f84821c9201cc039007a09da0efc12d22a60f1461041298dd2077a090cd311a5a11a4699411382a2089c10e81fb094a044c11983030a02091c12581210932126c25b84b9041e04a422091370536054411987c70395083e252830303f6111c86d866f13220dac15090750076072c3d3859682270c0c3a18501048e044c08f8f4d04da092c1138233213e1a3c0fd820f0242087610e822b1996) (q (ReplayFast.packedGroup 6 0x1114221800b0c2e146410a8213033609cc13880870f8e05d200ec03f1e8a0074050857306ee0bd41c58038803b00fc1bf82e306fa3d1400e803d003e08740a8805b03360fd48c2403f803e00f401f824b239210bc06d806d194a0234020406d80060212020c01f007a00fc12591c901b622fc65281512632015402d80a900da01a42a8857b0b7212e4020837d06fe05ac0ee931a815305440cd805501b619bc4378499096e188c325883901420cb4193918506fd01b612591c700da0ddc1be82b102de1552036c0a107ea076202dc15103360ada01fd1c923d23eb472589a501724c64036854508d211d46bb403d85464db412580db055a1a3a00fd2230b6a472400f866b13ae4704054800b007a00fc45f805b0856428c8e487090fd1016e1258421195a140420984ca807f19244958b01195900f68e0800b13ae092c2da91c9007a0b34236868b225e2ea4180403d898a4f5c0cd91c100d2275c12585b52392036c45f8ca504d202fc0468b37079a35a41bb401f8b6a472400f803f263200f47d68e4b134a01b423a8229046213746a6403da39216d445f9319194a131426184b50336036c12580bf05ae02340708b3707222e9430b839704c216e4215834b194a00f402d92ed07160dd205fc2b9011b101c10f405b879a2cdc0048666807f007c25a801d059a192401f804f04260a54311866f00b6092c130906325c1016e0cd85b5132a392c4d2805b00120b0404688fb00e615946c68d310ada04f202dc995098a2d740cd91c9056e03841fc80232635007e00f805b0c9202ce580816480b716d48e4831f2632023c05f401f8b6a4724066831f0d42007c98c846f08e22d5c062805b1f5a02ca02dc4710b6a11bc5ab80c5237612ec06d886f00b5031625f8e4a80b711c42378b5701b6016c4d2824b01de0e540c188fa817f3eb472580b380b62692054c6410d29029624680f0813309ec274409781b6104c22586230026126461e4083891213e203bc1a5004101b698c86010a8a36747b3822f1e5901860048285260100ee0048574804300242b99301048205bc010403980124c02010c00900220ada004c0210012269404a80e31229008600489a5012a00e2006c61b20a90026008803b0d1e00ec008810f00ee01841b9800d051e101c20183ff099e15a4004802101060ce408382b2801b00ec0308373001a01b473c84070107043c12183bf0ad202fc241804080db00ec030810f080e0082030c03b00c2198c008848f021e055c059813700da0014111406d807601843318011091e043c0ab80b3026e096c33b87ed054e01b2030c011091e00ec0878157016604dc12d81b502be19dc3f686890c360184153876b00db088c4d589a90d4a2a7437d8a4a80c300ec00886890c3602cc0da815f091e043c0ab8137000a1dac111403b8076123c0308003085e092c12380230a020c4c28e81a51db5018601d808300c201b2041c03b0022020a01dc48f00760dcc1b88097009e101c20a81cb0b3e1d448a885231a95025e0528099035e00ec24781fb06e2025c1b9853d1ffa430403b8011080e100c1ff84cf0a2e4a2c1d680a90da6001482140a984ce352a052c03b03f60dc41b980990a7a123c8a84099807607ec1b9848f034e15642528751080e0e8204bc03b0127036c040c407082900ee03b824b036e06d40ae803b00460f14085809701b6043c2bd84150aa2024c0fd83990101025e04c80110076008c04b81b709c207ec219934b01264df204cc03b036a15642a8815f036e092c08182ff1756329201dc03b036a06dc0728077091e092c3a8809905360a1404f81152242074c294810281331d440728131007a16140fd403b814a06d40ae81b701ca01dc1258e0d021e00ec08e81e8807704c401e803b03f64724652409789f2178a049c1b7036a0574085811b078a057c03b8099012e043c04985328133071412581fb02a215442ac810902060bb404c40a5836a057c0db809703f6156408182ed0aa2057403b824b048e072c87a81c5014a10040e54097836a057c0db8275007a040c2a98097048e047c0e58339080206d42c881c500ee092c052c4050131025e01e8691085901de2d1804b0359011611c89aa8073011448a4009877e0bcc004851680531d74052402385620b2c286811f012e07840c480a9078a0dcc83781ff050201dc2cc81f1005213ac586848902ee12944d280c504ae0a9c064916725b21db476482c107e645bc1d682eb0eba00e445e82351cae374c7be8023028500e67368df51fb63cb4011c023007103161b983c500221c1476480c5056500a604b80a906e60a0483783c5023e0624123825f035a00a438292691d9100a604b80a906e641bc03b811f05e2142447f82470a5e1d2c01481ad04be07c42cc82d50312004415380c90dd24b643b68ec90cea1004075851a8153004415c8097023e091c0c4814f01521db416182b100224c0415d825f0f8e43343a48f130a62107c23b8483018a1ba492a86748313033c0d481b0829f091c0088415156a1f1a054c097023e0044054836f0f8e0b548374097829e025c08f8189035201e20a7c09703ce43340a784c305e1062608f81b706e6062400887c683d3024c27d418985620aec0c483732601062604b811f00f1025e08f850905e207a4361811f094a07a48f481a9134a00445f78031040a) (ReplayFast.packedGroup 6 0x6000800f002d0006000800b03360142007c0db003a089c12f800f07d20c72007c00f003e0074000800b044e029420e801902fe0c7447d90c9004e029431d86890c3a4bac9208041030a125411c8347031a03e456f80290de60a9c0dc82591a69009e47d817306ae46240208190803f043c00ec18f0d1e0066000800b03f60c6426182a1098a0a6c113801b096a066c00780db004e092c00f82a71c0a00744ef856d011a032c02a80530b6e241400c83070d4e454482289c2804f00040058319044e066c00788fb134a01cc2b28d8d0ada39d200fc00100160c64113819b001e00744ef83450ada1ba40d1401d8002002c18c822700e613c418c82270772363200cc92b0fea077a00bc00f11f60ae44c181f9002b413c48a400181b6003c00c801522c600048e181ad02e209f200ac18f001e00047738013941a23ea000c00f0032036c0d68001001e006406d825e8003003c06a800f010a00640098017000200540a4843109ca0ae436585a900bd005606d889100cd000600780170002021400c81bb054e0fc4149824d09be00b46848637014607348ec83c924e2306c1c1823902cd004e0058001001e458c2608019010a122c83591d90836269400a886701650006007801900820074007801901b6097c00780d5000200640474001801e458c26080190082002c000829d0406438c0ec4001803201044d282a904ae02142508295003e005c009837d06fe00041fa82cb01ee03846088146803f00640208085091641ac20d91d90c46038433a83f50ed900760c782b88033089c0424017890e0212007c00b001e005c1138019091602940098e308033005c113800f003e4e1c0074017801e005c02780231255005e005800f00221a3c0fd8031035201dc5f7400f801e036c12f8060801f003c00882270d1d003e005800f002e0c6426281fa802f003c004801101b6035c03b809509b2089c08640158282007400b400f8022002c00a80d7012a0064007401d847608d476885391d9900660048227027d005e00b8195045a3d6c2a18f56802f3c6c78085431cfd003e005801500ee06a400880d7001212844d4856d003a017403f800f003200cc24e802b017a15fc16882b70572005c720829704ae0a542b38089014e1fac3f9804d1026082c5c186251d46188c1108ec8803b002c00a8077035201e4015801d047608d476684531d9500762bf822d1eb63d5c2288f52802b00ec00a80178012004402482b6802b0c640fd84c30012004465282b9013e2cdc1e6803904fe0dda005c0db0016089c00e803f002a005c004825f007a19ac33982b9004e135416b806501c1009e0058227002e005400482b90d96009a01ec0170012002c023841b007e0054113803d0571005e0058047083610642da803f002a089c00b803d05720a6c1a8824b089604ac47d40178016011c2da803f002a016c00e82270ce6329400b8041880e0efa00bc00b008e00fc00a805b0b6a0074339843f083a19bc3358063002e1b2c15c4017844e036c5fa82e708c6005c02082b880c7002c01f8015044e018c5fa805e8083329402082d7056e4c6c2a58beb06e9018e01f801501b6059c611801500164c6c120805f8f8e132202dc66508f2482c1314015807e002c113801508f2052200ac03f0016011c20d805b087619cc00a405b81b6188c24c84e2802b004400581bb008e16d400e8ca506fe0df445f8419083600fc19a874d083a089c06d801517ea0b9c04b866f087e2eb498d83f702c2076200ac00b0376004402385b5003a32941be837f057e010445f8419083600fc19a874d083a12ec35d866f087e016c00a850b064209048a281d9165e0e6c06c809a80b70044652837f008222fc00b8bad00b60c84120931a80b70df407680e91ad20bba023c00b007e09341138292807f01a4008805f001601a4008805b008e00fc00e8227055e054420c841b097a133436f80df01821c843378673087e091465280410e9a0df41bf83f503b2018c1779313079e334c152406980b600fc15c405b8012016c02fc05f1159016e023801d00160c741a8806b080e3292023c00b08f2199411380db008e188c82586af0d11011e23c82270c6e011a01fc03f0016089c13c8047a1be0d42020c18b10922ddc1178c42807f16d400e800b08f2036c11380b5015e106c25e803f24264c644d280b700820b14004857711f501061a8800a807f092c798843d0826295a01ec0db0c461adc9c5402780120a2200fc0cd02c90076005801d044e036c33284790c7a188c24c904b008e139200ec00b085e007402f847b00624b9c001844b0c2e004c109401d8016089c0a8841b083a2c040a58164802709cc1388262801700fc7a2801d001201040dd801f002611142218e4b11f6002c30b8213054e04a200fc1bb029609cc1c6800b05660f1422383f102ce08e42044013803a0a84125803d007e3d140208009003e036c10f84010226004c01384d701ba2c02013c26500d20cac22340138012472488e854f0cde1dac0138c5d0026002c0978196808300fc00e804100d200247a2805b088623ec30b86eb1611016e049801c8083036c0408444803b007c01e803f003a01041258f4501b6054402d819b057209cc138826f09ae126c0ed806d00d208ac251406d836a05bc98d40419f5a03ec4d2401d807e3d1401e801f003a)))) (q (q (ReplayFast.packedGroup 6 0x1a941fd800f0f8e24dc0fc8305123d003e0c78001003e23ec01981f3132e26a4354894100221a8401089a507aa0e1c007801594a207e400a8916801f1ccc186801f07f60de447d8021134a00d410b931b0e7e095416491a505da003c0458180806b063c4d483fb00422694186801f06f223ec1b4803d006a044401c801f11f607e44864039803e23ec1b483b103f20af40e88283121500d63af801f11f607cc1ed8925156e05f405840338ebe20fc42a803503a200ca01ac18f003e23ec4d4883f107a230447183db06d21ccc3c586f10f6d00ce0c78001003e23ec4d4883f10aa265c35280110d4200844d283db06d20ff41d78387201e26c424f896c8043007c01088fa8047063c000801f11f60da44d48389132d004600f801080430da48ff85ed070200ca00fc18f1352008400f83b500460d64112828706f6254a011c02104fe25d2010c3fb0ae9007e1fd8573122900460088017803e24ba008c03b11f616040088941078213cc00a84670eda063c33c86e9204d00560c783d3053e02ac10c803507823d2c0b486790dd2016424a4011807600440c7800d0b920fec0f74011831e095c1fd8042800300340c7800107f6036c0f7818f001a1e4c4d48001002200541fd83510cfa005c47d80ff0046119c4d288d324763c7c2e14017801a063c06d821b06a20f840bd823f06d20cec0d58017029a2692008c00107f64c0400a803911f6025408c8010802b008400a8001008e05b447d404787f64c02010c039002b0054006818f00020fec06d81ee802b00540008021077608fa010c00d031e00541a883b9135219e4374867d04b9005600a88fb02b2008200ac001002a24bc1fd81f3059e23ea00ac18f134a00041fd804700920f8433c85ed0f76238c44689a30a920ad400a84ff0bda07e447d827f004225d409a854c8093011c024800d134a17b40b78135134601342a484ff04fe442c4ba404d800207e447d4049801a063c06d821f00020fec48a83bb0f8d011e006835080870eec15a403b847e23ea01cc92f03e6000200fc1f311f500060008983001a063c4d4803b134a007c2bb8351073a19f401c80430082083c09a85131355010e0c789a90cfa0fb42fe8fc9135501064d28937039e249201fc00901ea00248a88751025a39aa01dc009007623ea01ec18f0cfa0ee401e403b831e26a4087867d077200ea01ec68f1f2900ee0c7810f00121a3c04280731b1900e61b685dd1f2a061c0ce81931d6636343ff8e64800300044c18975001a0d4425582d9038200e400f8e4b0eda119c08081f4807304d4004803b135600e447d403b801a063c03e8053029900060008983031e26a40048003021e19e4374867d0202199c80b40398412268a000c001209e00e482782a72635004e49b81ed1209000601d8013007624bc0c7800d135200041f288f712de1d7c09c896116820ecc33e803c800300340c780db0002089c0d6815b00061f1a000c00d037e036c02a898305b60a6c0018035000216e48908292807b0d7406840018a0e000201dc0091305000e233800280670f9c22e4031848e4ca2008c011015900be0c78c34805b01dc670402b831e4902014c24725ad004600880d6803b086414f8035025d0036016801f04822834018802d003e15dc01789a90066002416d829b006a00a433c867d003a08e4082800d1ffe01ec2c784cd04b50036017802d001a0a9c0008d5904b60014800401d805e26a4018802d003e15dc014867d0cf200ac2ce85a7037a00741df803b203a0034079868e807700b415383ef24e20f2401780330b5a16ac2ce84c7186e14fc71f401d806200b401583ef24e2167416d802f005219e415381d7037a0f2414d8035001216b42d58be7025e0074073800121d600343f44029805a00c400f8577005200bc0199028805300b4203802f0066092c016801f001209041848f9900521852019c6d9006200b400f90a50eba15dc08b800104b500c612589a4805f06ec016402b805a092c120802a805b092c0168095058900b647d898304820802015c75d0007000c0dc801e800700240b9876d0006007c20381a08053458c26040178482005a013c4f90085007e00488fa8007000c76080291d62007c11382a280073aec0148eb1003e089c234833308ea3a9c7558d3b00ea000c1f1401f803e3b0475d802d005e38e40138d3b003e3b0475d80291d6200ac2428ea70f0e3a740d488fb10b2216c8a0847f1d5619442bb877b086e3b1c02b8c111d1d00be01580291d62009c69d847f1d76007c760802f00ee23ec2bb8787134a3a7417c8098804f01bc067801f1d8200a4758806f004e07ec75d8275005b1e04762402b805206cc758401f80523ac40cd80831a7600a4758819b09f23aec0cf80291d62120c7538ebb08fa066c00f866324863b144ed850f10c21e1444a800d0d123a740ea863d0a6e3a243b7822f06623a3a00fceab1d8e158400f89a48053136c1df40279a7600ac69d80291d763b1c337802d0b3a17241238027001206d401885371e2207942b584f68063269421e823713923a3a016c41500523b1c3378ebb0f0247bc762402b88ea3aea014c47d1d821dec75d402788fe23ec0cf8d3a803f151c2a08eba803b00d41ee82491729006648780c712fd005e0df84c5053e09dc1e785bd03c5003e282850880171ce48558efb0331) (ReplayFast.packedGroup 5 0x8e448f89b10006000400488fb004a00643b6869106ba001c01b832900260b640b18559005a00ac2484007801e101c002c18f001a0004007800911f626a41ce83a9000a009400380150b0200bc1e54015831e003400783a9073a10e400080231351001e006818f000e0004007839d07520024002802500321d7c47d83c5077e40bc1d08577222a08344d24007801a063c000800f073a0ea40048439000a009400c875f11f6265c4d482111a02001c81786a5002d00160068439002a003a001c00d0002003c00181b307b1000e0068021048e00144d28055001e0024000801b003e009400182c105b20fcc5bc8b8d16e2385c2d78030803f063c000800f001223ec4cb89a9003e04942e5800b1219007e00780010532247a00dc18f135219f400289a5001e000400488fb03fa024400d8abd126e0d94321401b831e00040078021000a07f400f80c3079245dc048829b05b626a433e89a5001223ec4cb86a50b96002c00d8925098207ac08092948043063c00289a50002003c00488fb132e26a40908027136204940058020804f063c4d48005134a19f4000800f001223ec2b2899719f6103409d80270032009401f80f5025a12b2013c001001e002447d81fd01220102011c9b1024a245a008c025003100160c7800f001223ec4d4800507721a3c1e54005831e003c000800911f6265c4d480c3000a004400d81551362048433e8125024e008648b809112cd00460c78001132e26a43528011136100160c78001018602ec007800911f6265c4d4850d0042001433e8023036605e2011c00f00020fac88d88ed007d00860008997081a003c00488fb09fa006c0a98fcc801f003c4c1401f801a0ea200bc581136100560048132802306cc135400f80220034123821f031e003c4d2801f11f60fec3e380151282005c1ea8435070d005e0c7800f134a0fec3e380151282007c47d87a904f207e414f8914802b007c53388fa801f003400a85010002007c00b855b0ece003a00bc18f087619940aa8026802b072c0c783fb0f8e063c000801f002a05543478026802b003c96783fb003e4c6c00683fb0396003c3c98501048e00040df83d70b7200541c3913704a64b4c8bb8b9b038e2ac40a24015831e140434b802924420722007c97507f600844d280150022005c00f88fb001e008c08881c28047063c4d4867d07721a3c011901c802f007c00b4023831e00044d4867d0772030c30f40118022268a00ac3db004626aa007c18f0002265c4d486a912821a9400886a10042269400f88fb03e6003c01990cd002900ce0c7800d00220fec4d887c70871003e0c78001003e23ec0f989971352)) (q (ReplayFast.packedGroup 3 0xf7c28085b922422e7c10b8679203d001e0c7800f00020a2c4d44003831e003c00282390002002447d89971352048400186a5024a004448b87370f3623543ed885f003200943a880f5000d0046000800f000a08e400481fd05b60a6c1e48091003a1d448a880e52692085c06980fd125d000e006800f000a08e4000800911f626c400181fd05b60f24048801d157a24dc8a880e501d20d941f685f102764a244d287590abd000e0078005047226c4000800911f601c400187330ea216fc0084003801e001411c8001001223ec0388007004a000c00c835d0ebe101c7ce4007801e001411c800922a20d7a001c00f000a) (q (ReplayFast.packedGroup 2 0x26a409286a5001223ec0018577134a160412d89a3122a091c1288501037e0a6c048804b0b7202744b2849703ee12c2002c00f008a0012001c00f000a08e44d5818f00060004007800911f6265c4d486a50b96001c0488011134a002c4b24011801a063c00782db0246000414d81bf04a2012c12380050472) (ReplayFast.packedGroup 0 0xc7800d0002265c00285cb001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32719 : (runProg 6 (evenMask 217) (s32719,get4 s32719 0) p32719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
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
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h63 h64 h72 h80 h84 h88 h103 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R (R (R Z4017 u8 8) u39 39) u72 72) u103 103)
  have u81 := (R (R (R (R Z4018 u8 8) u39 39) u72 72) u103 103)
  have u33 := (R (R (R (R Z4019 u8 8) u39 39) u72 72) u103 103)
  have u97 := (R (R (R (R Z4020 u8 8) u39 39) u72 72) u103 103)
  have u20 := (R (R (R (R (R Z4791 u8 8) u39 39) u72 72) u84 84) u103 103)
  have good : Claims4 f s32719 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,(R Z7798 u108 108),(R u1 Z4 1)⟩,⟨(R u16 (R Z798 u8 8) 16),Z5131,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u88 Z1641 88),Z6350,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R Z2456 u64 64),Z7039,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z191 u84 84),Z3707,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1148,Z5476,Z1148,Z1148⟩,⟨Z1854,Z6538,Z1854,Z1854⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7315,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z481,(R (R Z4746 u8 8) u72 72),Z481,Z481⟩,⟨Z1354,(R (R Z5762 u39 39) u103 103),Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z6684,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u88 Z2870 88),Z7533,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z568,(R (R Z4850 u8 8) u72 72),Z568,Z568⟩,⟨(R u29 Z1469 29),Z6078,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2258 60),Z6851,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3066 60),(R Z7698 u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3510,(R Z7824 u108 108),(R u1 Z39 1)⟩,⟨Z980,Z5220,Z980,Z980⟩,⟨Z1755,Z6386,Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R Z7130 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,Z3759,Z267,Z267⟩,⟨Z1186,(R (R Z5560 u39 39) u103 103),Z1186,Z1186⟩,⟨Z1924,Z6578,Z1924,Z1924⟩,⟨Z2734,(R Z7355 u108 108),Z2734,Z2734⟩⟩,⟨⟨Z502,(R (R Z4769 u8 8) u72 72),Z502,Z502⟩,⟨Z1385,(R (R Z5830 u39 39) u103 103),Z1385,Z1385⟩,⟨Z2171,Z6753,Z2171,Z2171⟩,⟨Z2887,(R Z7549 u108 108),Z2887,Z2887⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4874 u8 8) u72 72),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1493 93),Z6132,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z6875,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7719,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3579,Z7846,Z87⟩,⟨(R u20 Z1013 20),Z5261,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1811,Z6426,Z1811,Z1811⟩,⟨(R u113 Z2554 113),Z7207,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z298,Z3858,Z298,Z298⟩,⟨(R u93 Z1286 93),Z5636,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1961,Z6614,Z1961,Z1961⟩,⟨Z2775,(R Z7387 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z530,(R (R (R (R Z4805 u8 8) u39 39) u72 72) u103 103),Z530,Z530⟩,⟨Z1407,Z5986,Z1407,Z1407⟩,⟨Z2197,Z6797,Z2197,Z2197⟩,⟨Z2979,Z7580,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4931,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),Z6178,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),Z6965,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3306,(R Z7741 u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1119 u24 24),Z5308,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1828,Z6502,Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z7259,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3882,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1333,Z5700,Z1333,Z1333⟩,⟨Z2044,Z6654,Z2044,Z2044⟩,⟨Z2820,Z7514,Z2820,Z2820⟩⟩,⟨⟨Z550,(R (R Z4827 u8 8) u72 72),Z550,Z550⟩,⟨(R u60 Z1426 60),Z6018,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2239 u108 108),(R Z6817 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 Z3009 60),Z7618,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z5034 u39 39) u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6240,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2364 109),(R Z7009 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3339,(R Z7762 u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3456,Z7803,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z894 20),(R (R Z5157 u39 39) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1655 u80 80),Z6362,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7085,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1170 u24 24),Z5492,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1863,Z6546,Z1863,Z1863⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7319 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z486,(R (R Z4753 u8 8) u72 72),Z486,Z486⟩,⟨Z1358,Z5772,Z1358,Z1358⟩,⟨(R u109 Z2122 109),Z6694,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2875 88),Z7537,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4855 u8 8) u72 72),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1474 29),Z6088,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2264,Z6858,Z2264,Z2264⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7705 u108 108),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,(R (R Z7829 u64 64) u108 108),(R u1 Z44 1)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5239 u39 39) u103 103),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1761 u97 97),(R Z6398 u64 64),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2524 49),(R Z7152 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3765,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u88 Z1231 88),Z5592,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1936,Z6586,Z1936,Z1936⟩,⟨Z2750,Z7364,Z2750,Z2750⟩⟩,⟨⟨Z506,(R (R Z4773 u8 8) u72 72),Z506,Z506⟩,⟨Z1391,Z5848,Z1391,Z1391⟩,⟨Z2182,Z6766,Z2182,Z2182⟩,⟨(R u113 Z2927 113),Z7553,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z599,(R (R (R (R Z4879 u8 8) u39 39) u72 72) u103 103),Z599,Z599⟩,⟨(R u93 Z1497 93),Z6140,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),Z6895,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3199,Z7723,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,(R Z7852 u64 64),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1815 u97 97),Z6434,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2558 113),Z7212,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3864,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1304 u81 81),(R (R Z5655 u39 39) u103 103),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1967,(R Z6628 u64 64),Z1967,Z1967⟩,⟨Z2779,Z7490,Z2779,Z2779⟩⟩,⟨⟨Z535,(R (R Z4811 u8 8) u72 72),Z535,Z535⟩,⟨Z1411,Z5994,Z1411,Z1411⟩,⟨Z2210,Z6801,Z2210,Z2210⟩,⟨Z2991,Z7585,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z682 16),Z4985,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1529 93),Z6204,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2336 45),Z6984,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7747 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1124 88),Z5436,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1832,Z6510,Z1832,Z1832⟩,⟨(R u113 Z2612 113),Z7278,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3886,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,Z5720,Z1341,Z1341⟩,⟨(R (R Z2053 u8 8) u39 39),Z6662,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7518,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z556,(R (R Z4833 u8 8) u72 72),Z556,Z556⟩,⟨(R u60 Z1432 60),(R Z6026 u64 64),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2244,Z6834,Z2244,Z2244⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7622 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),Z5060,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1567 29),Z6258,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7019 u108 108),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3359,Z7773,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,Z7810,(R u65 Z24 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5165 u39 39) u103 103),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1733 u33 33),Z6370,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7089,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3725,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1175 88),Z5521,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1868 u108 108),Z6556,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7344,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z492,(R (R Z4757 u8 8) u72 72),Z492,Z492⟩,⟨Z1369,Z5798,Z1369,Z1369⟩,⟨Z2151,(R Z6705 u64 64),Z2151,Z2151⟩,⟨(R u88 Z2879 88),Z7541,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4861 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1485 93),Z6102,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),(R Z6865 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7709,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,Z7833,(R u65 Z64 65)⟩,⟨(R u20 Z993 20),Z5247,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6410,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2529 49),Z7174,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z290,Z3813,Z290,Z290⟩,⟨(R u88 (R Z1249 u84 84) 88),Z5606,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z1948,Z6596,Z1948,Z1948⟩,⟨Z2764,(R Z7376 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z510,(R (R Z4777 u8 8) u72 72),Z510,Z510⟩,⟨Z1395,Z5958,Z1395,Z1395⟩,⟨(R Z2186 u108 108),(R Z6772 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2942,Z7557,Z2942,Z2942⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4887 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),Z6150,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),Z6949,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3208,(R Z7731 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1820,Z6442,Z1820,Z1820⟩,⟨(R u49 Z2578 49),Z7239,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z343,Z3874,Z343,Z343⟩,⟨Z1321,Z5666,Z1321,Z1321⟩,⟨Z1972,(R Z6636 u108 108),Z1972,Z1972⟩,⟨Z2783,(R Z7494 u108 108),Z2783,Z2783⟩⟩,⟨⟨Z541,(R (R Z4817 u8 8) u72 72),Z541,Z541⟩,⟨(R u20 Z1415 20),(R Z6002 u108 108),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2230,Z6807,Z2230,Z2230⟩,⟨(R Z2995 u124 124),(R Z7590 u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z696,Z5006,Z696,Z696⟩,⟨(R u93 Z1533 93),Z6212,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2356 109),Z6989,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,(R Z7752 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3651,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u88 Z1133 88),Z5454,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1836,Z6518,Z1836,Z1836⟩,⟨(R u113 Z2616 113),(R Z7291 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,(R (R Z4737 u8 8) u72 72),Z459,Z459⟩,⟨Z1345,Z5732,Z1345,Z1345⟩,⟨Z2068,(R Z6670 u64 64),Z2068,Z2068⟩,⟨Z2841,Z7522,Z2841,Z2841⟩⟩,⟨⟨Z560,(R (R Z4839 u8 8) u72 72),Z560,Z560⟩,⟨Z1445,Z6038,Z1445,Z1445⟩,⟨Z2249,(R Z6841 u108 108),Z2249,Z2249⟩,⟨(R (R Z3050 u124 124) u127 127),Z7688,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z781 16),Z5089,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1581 93),Z6270,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7023,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3376,(R Z7779 u108 108),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3503,(R Z7820 u108 108),Z35⟩,⟨Z936,Z5211,Z936,Z936⟩,⟨Z1749,Z6378,Z1749,Z1749⟩,⟨(R u113 Z2507 113),(R Z7094 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1181 88),Z5537,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z1905 109),(R Z6568 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z7349,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z498,(R (R Z4762 u8 8) u72 72),Z498,Z498⟩,⟨Z1381,(R (R Z5819 u39 39) u103 103),Z1381,Z1381⟩,⟨Z2159,Z6725,Z2159,Z2159⟩,⟨Z2883,(R Z7545 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z580,(R (R Z4869 u8 8) u72 72),Z580,Z580⟩,⟨(R u93 Z1489 93),Z6120,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2310 45),Z6870,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3158,(R Z7714 u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3568,Z7840,(R u65 Z68 65)⟩,⟨(R u20 Z1003 20),Z5256,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6418,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2550 113),(R Z7187 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3826,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R (R Z5627 u39 39) u103 103),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1954,Z6606,Z1954,Z1954⟩,⟨Z2771,(R Z7381 u108 108),Z2771,Z2771⟩⟩,⟨⟨Z518,(R (R Z4800 u8 8) u72 72),Z518,Z518⟩,⟨Z1402,Z5974,Z1402,Z1402⟩,⟨Z2191,Z6777,Z2191,Z2191⟩,⟨(R u60 Z2959 60),Z7564,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4899 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z6158,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),Z6953,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7735,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z5293,Z1114,Z1114⟩,⟨Z1824,Z6494,Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z7248,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3878,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1329,(R (R Z5683 u39 39) u103 103),Z1329,Z1329⟩,⟨Z1976,(R Z6644 u108 108),Z1976,Z1976⟩,⟨Z2787,Z7499,Z2787,Z2787⟩⟩,⟨⟨Z545,(R (R Z4821 u8 8) u72 72),Z545,Z545⟩,⟨(R u60 Z1420 60),Z6010,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2235,Z6812,Z2235,Z2235⟩,⟨Z2999,Z7606,Z2999,Z2999⟩⟩,⟨⟨(R Z720 u80 80),Z5022,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1553,Z6226,Z1553,Z1553⟩,⟨(R u109 Z2360 109),(R Z6994 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3327,Z7756,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z182,Z3689,Z182,Z182⟩,⟨(R u88 Z1137 88),Z5459,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1847,(R Z6530 u64 64),Z1847,Z1847⟩,⟨(R u60 Z2642 60),Z7311,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z475,(R (R Z4742 u8 8) u72 72),Z475,Z475⟩,⟨Z1349,Z5738,Z1349,Z1349⟩,⟨(R (R Z2079 u72 72) u103 103),Z6677,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7528,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z564,(R (R Z4843 u8 8) u72 72),Z564,Z564⟩,⟨(R Z1462 u124 124),Z6058,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2254 60),(R Z6847 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3056 60),Z7692,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z5119 u39 39) u103 103),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1593 93),Z6284,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z7028,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3384,Z7784,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3422,(R Z7799 u108 108),(R u1 Z5 1)⟩,⟨(R u16 (R Z802 u8 8) 16),(R (R Z5140 u39 39) u103 103),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u88 Z1643 88),Z6352,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2469,Z7054,Z2469,Z2469⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3708,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1161,(R (R Z5483 u39 39) u103 103),Z1161,Z1161⟩,⟨Z1856,Z6540,Z1856,Z1856⟩,⟨Z2660,Z7316,Z2660,Z2660⟩⟩,⟨⟨Z482,(R (R Z4747 u8 8) u72 72),Z482,Z482⟩,⟨Z1355,(R (R Z5763 u39 39) u103 103),Z1355,Z1355⟩,⟨(R u109 Z2115 109),(R Z6688 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2871,Z7534,Z2871,Z2871⟩⟩,⟨⟨Z569,(R (R (R (R Z4851 u8 8) u39 39) u72 72) u103 103),Z569,Z569⟩,⟨(R u29 Z1470 29),Z6080,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2259 60),Z6854,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3067 60),Z7699,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3512,(R Z7825 u108 108),(R u1 Z40 1)⟩,⟨(R (R Z983 u81 81) u84 84),Z5223,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1756,Z6390,Z1756,Z1756⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7131,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3761,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1187,(R (R Z5564 u39 39) u103 103),Z1187,Z1187⟩,⟨Z1925,Z6580,Z1925,Z1925⟩,⟨Z2743,Z7356,Z2743,Z2743⟩⟩,⟨⟨Z503,(R (R Z4770 u8 8) u72 72),Z503,Z503⟩,⟨Z1388,(R (R Z5833 u39 39) u103 103),Z1388,Z1388⟩,⟨Z2172,(R Z6757 u108 108),Z2172,Z2172⟩,⟨Z2893,(R Z7550 u108 108),Z2893,Z2893⟩⟩,⟨⟨Z585,(R (R (R (R Z4876 u8 8) u39 39) u72 72) u103 103),Z585,Z585⟩,⟨(R u93 Z1494 93),Z6134,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z6876,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3183 u61 61),Z7720,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R Z7847 u64 64),Z88⟩,⟨(R (R u20 Z1015 20) u24 24),Z5263,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6428,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2555 113),(R Z7208 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3859,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1287 93),Z5645,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1962,Z6616,Z1962,Z1962⟩,⟨Z2776,Z7390,Z2776,Z2776⟩⟩,⟨⟨Z531,(R (R Z4806 u8 8) u72 72),Z531,Z531⟩,⟨Z1408,Z5988,Z1408,Z1408⟩,⟨Z2198,Z6798,Z2198,Z2198⟩,⟨Z2982,(R Z7581 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4953,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),Z6182,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2333 45),Z6968,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3310,Z7742,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1120,(R (R Z5423 u39 39) u103 103),Z1120,Z1120⟩,⟨Z1829,Z6504,Z1829,Z1829⟩,⟨(R u113 Z2603 113),Z7262,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3883,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1335,Z5708,Z1335,Z1335⟩,⟨Z2047,Z6656,Z2047,Z2047⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7515 u108 108),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z551,(R (R Z4829 u8 8) u72 72),Z551,Z551⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6020,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R Z2240 u108 108),Z6831,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3018 63),Z7619,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z771 u80 80),Z5036,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1564 29),Z6242,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2365 109),Z7010,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3341,(R Z7769 u108 108),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3469,Z7805,(R u65 Z19 65)⟩,⟨(R Z908 u17 17),Z5158,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1712,Z6366,Z1712,Z1712⟩,⟨(R (R Z2484 u80 80) u108 108),Z7086,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z206 1),Z3718,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1171 u24 24),Z5499,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1865 u108 108),Z6548,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2677 u84 84),Z7321,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z488,(R (R Z4754 u8 8) u72 72),Z488,Z488⟩,⟨Z1359,(R (R Z5792 u39 39) u103 103),Z1359,Z1359⟩,⟨(R Z2133 u97 97),Z6696,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u88 Z2876 88),(R Z7538 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z573,(R (R Z4857 u8 8) u72 72),Z573,Z573⟩,⟨(R u29 Z1477 29),Z6094,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),(R Z6862 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7706,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3533,(R Z7830 u108 108),(R u1 Z45 1)⟩,⟨(R Z988 u81 81),Z5240,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1762 u97 97),(R Z6400 u64 64),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2525 49),(R Z7155 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z281,Z3767,Z281,Z281⟩,⟨(R u88 Z1236 88),Z5593,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1937,Z6588,Z1937,Z1937⟩,⟨Z2754,(R Z7369 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z507,(R (R Z4774 u8 8) u72 72),Z507,Z507⟩,⟨Z1392,Z5864,Z1392,Z1392⟩,⟨(R Z2183 u108 108),Z6768,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2928 113),Z7554,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z605,(R (R (R (R Z4881 u8 8) u39 39) u72 72) u103 103),Z605,Z605⟩,⟨(R u93 Z1498 93),(R Z6142 u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),Z6918,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3205,Z7724,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6436,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2574,Z7213,Z2574,Z2574⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3866,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1307,Z5656,Z1307,Z1307⟩,⟨Z1968,(R Z6630 u108 108),Z1968,Z1968⟩,⟨Z2780,Z7491,Z2780,Z2780⟩⟩,⟨⟨Z536,(R (R Z4813 u8 8) u72 72),Z536,Z536⟩,⟨Z1412,Z5996,Z1412,Z1412⟩,⟨Z2211,Z6803,Z2211,Z2211⟩,⟨Z2992,Z7586,Z2992,Z2992⟩⟩,⟨⟨(R u16 Z683 16),Z5003,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1530 93),(R Z6206 u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2337 45),(R Z6985 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3314 u127 127),(R Z7748 u108 108),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1125 88),Z5438,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1833,Z6512,Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z7280,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4733 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1342,(R (R Z5725 u39 39) u103 103),Z1342,Z1342⟩,⟨(R (R Z2055 u8 8) u39 39),Z6664,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7519,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z557,(R (R Z4834 u8 8) u72 72),Z557,Z557⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z6028 u64 64),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u60 Z2245 60),Z6835,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7625,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z776,(R (R Z5065 u39 39) u103 103),Z776,Z776⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6262,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2386 45),(R Z7020 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3372,Z7774,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R Z7811 u64 64),(R u65 Z25 65)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5168 u39 39) u103 103),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1734 u33 33),Z6372,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2490 49),Z7091,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3726,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1177 88),(R (R Z5524 u39 39) u103 103),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1869 u108 108),Z6558,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2682 49),Z7345,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z495,(R (R Z4759 u8 8) u72 72),Z495,Z495⟩,⟨Z1374,Z5800,Z1374,Z1374⟩,⟨Z2152,(R Z6708 u64 64),Z2152,Z2152⟩,⟨Z2880,Z7542,Z2880,Z2880⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4863 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1486 93),Z6106,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2305 45),(R Z6867 u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7710,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,Z7834,(R u65 Z65 65)⟩,⟨(R u20 Z997 20),(R (R Z5250 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6412,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2530 49),Z7177,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z291,Z3816,Z291,Z291⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z5610,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1949,(R Z6600 u64 64),Z1949,Z1949⟩,⟨Z2768,(R Z7377 u108 108),Z2768,Z2768⟩⟩,⟨⟨Z511,(R (R Z4779 u8 8) u72 72),Z511,Z511⟩,⟨Z1396,Z5962,Z1396,Z1396⟩,⟨Z2187,Z6773,Z2187,Z2187⟩,⟨Z2946,Z7558,Z2946,Z2946⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4889 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1502 29),Z6152,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),Z6950,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,(R Z7732 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1088 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1821,Z6444,Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R Z7241 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3875,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1322,(R (R Z5672 u39 39) u103 103),Z1322,Z1322⟩,⟨Z1973,(R Z6638 u108 108),Z1973,Z1973⟩,⟨Z2784,Z7495,Z2784,Z2784⟩⟩,⟨⟨Z542,(R (R (R (R Z4818 u8 8) u39 39) u72 72) u103 103),Z542,Z542⟩,⟨Z1416,(R Z6004 u108 108),Z1416,Z1416⟩,⟨Z2231,Z6809,Z2231,Z2231⟩,⟨(R Z2996 u124 124),Z7591,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z715,Z5007,Z715,Z715⟩,⟨(R u93 Z1534 93),Z6214,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2357 109),Z6990,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,(R (R Z7753 u64 64) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3672,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 Z1134 88),Z5455,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1837,Z6520,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z7307,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z466,(R (R Z4738 u8 8) u72 72),Z466,Z466⟩,⟨Z1346,Z5733,Z1346,Z1346⟩,⟨Z2070,(R Z6672 u64 64),Z2070,Z2070⟩,⟨Z2843,Z7523,Z2843,Z2843⟩⟩,⟨⟨Z561,(R (R Z4840 u8 8) u72 72),Z561,Z561⟩,⟨Z1451,Z6046,Z1451,Z1451⟩,⟨(R u60 Z2250 60),Z6842,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3051 u127 127),Z7689,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u16 Z783 16),Z5100,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1582 93),Z6272,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),Z7024,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3378,(R Z7780 u108 108),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3505,(R Z7821 u108 108),(R u1 Z36 1)⟩,⟨(R u20 Z941 20),(R (R Z5214 u39 39) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1750,Z6380,Z1750,Z1750⟩,⟨(R u113 Z2508 113),Z7122,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z3739,Z244,Z244⟩,⟨(R u88 Z1182 88),(R (R Z5543 u39 39) u103 103),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 Z1906 109),Z6572,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z7351,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z499,(R (R Z4763 u8 8) u72 72),Z499,Z499⟩,⟨Z1382,(R (R Z5821 u39 39) u103 103),Z1382,Z1382⟩,⟨Z2160,Z6728,Z2160,Z2160⟩,⟨(R u88 Z2884 88),(R Z7546 u108 108),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z581,(R (R Z4870 u8 8) u72 72),Z581,Z581⟩,⟨(R u93 Z1490 93),Z6126,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6871,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7715 u108 108),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,(R Z7841 u64 64),(R u65 Z69 65)⟩,⟨(R u20 Z1004 20),Z5258,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1799,Z6420,Z1799,Z1799⟩,⟨(R u113 Z2551 113),Z7204,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3829,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1254,(R (R Z5628 u39 39) u103 103),Z1254,Z1254⟩,⟨Z1956,Z6608,Z1956,Z1956⟩,⟨Z2772,(R (R Z7382 u64 64) u108 108),Z2772,Z2772⟩⟩,⟨⟨Z519,(R (R Z4801 u8 8) u72 72),Z519,Z519⟩,⟨Z1403,Z5976,Z1403,Z1403⟩,⟨Z2193,(R Z6778 u64 64),Z2193,Z2193⟩,⟨(R u60 Z2962 60),(R Z7565 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4912,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),Z6162,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2329,Z6954,Z2329,Z2329⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7736,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1116 u24 24),Z5294,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1825,Z6496,Z1825,Z1825⟩,⟨(R u49 Z2589 49),(R Z7250 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3879,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1330,Z5691,Z1330,Z1330⟩,⟨Z2030,(R Z6648 u108 108),Z2030,Z2030⟩,⟨(R u63 Z2796 63),(R Z7500 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z546,(R (R Z4822 u8 8) u72 72),Z546,Z546⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6012,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R Z2236 u108 108),Z6813,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z3002 60),(R Z7612 u108 108),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z721 u80 80),Z5024,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1554 29),(R Z6232 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2361 109),Z6995,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3333,Z7757,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3690,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1138,Z5462,Z1138,Z1138⟩,⟨Z1848,(R Z6532 u64 64),Z1848,Z1848⟩,⟨(R u60 Z2645 60),Z7312,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z478,(R (R (R (R Z4743 u8 8) u39 39) u72 72) u103 103),Z478,Z478⟩,⟨Z1350,Z5745,Z1350,Z1350⟩,⟨(R (R Z2080 u72 72) u103 103),Z6678,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7529,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z565,(R (R Z4844 u8 8) u72 72),Z565,Z565⟩,⟨(R (R Z1463 u84 84) u124 124),Z6064,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2255,Z6848,Z2255,Z2255⟩,⟨(R u60 Z3060 60),Z7694,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 Z790 16),Z5120,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1606,Z6286,Z1606,Z1606⟩,⟨Z2435,Z7029,Z2435,Z2435⟩,⟨Z3385,Z7785,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3427,(R Z7800 u108 108),(R u1 Z9 1)⟩,⟨(R u16 (R Z803 u8 8) 16),Z5146,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u88 Z1647 88),Z6358,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2475,Z7082,Z2475,Z2475⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3710,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1167,Z5489,Z1167,Z1167⟩,⟨Z1857,(R Z6542 u108 108),Z1857,Z1857⟩,⟨Z2666,Z7317,Z2666,Z2666⟩⟩,⟨⟨Z483,(R (R Z4749 u8 8) u72 72),Z483,Z483⟩,⟨Z1356,(R (R Z5764 u39 39) u103 103),Z1356,Z1356⟩,⟨(R u109 Z2116 109),Z6690,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2872,Z7535,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4852 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1471 29),Z6082,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2261 60),(R Z6856 u108 108),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3068 60),Z7702,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,(R Z7827 u108 108),(R u1 Z41 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5227 u39 39) u103 103),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1759 u97 97),Z6394,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2522,(R Z7138 u108 108),Z2522,Z2522⟩⟩,⟨⟨(R Z269 u8 8),Z3762,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1200,Z5570,Z1200,Z1200⟩,⟨Z1930,Z6582,Z1930,Z1930⟩,⟨Z2748,Z7360,Z2748,Z2748⟩⟩,⟨⟨Z504,(R (R Z4771 u8 8) u72 72),Z504,Z504⟩,⟨Z1389,Z5841,Z1389,Z1389⟩,⟨Z2179,Z6758,Z2179,Z2179⟩,⟨(R u49 Z2895 49),(R (R Z7551 u64 64) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z593,(R (R (R (R Z4877 u8 8) u39 39) u72 72) u103 103),Z593,Z593⟩,⟨(R u93 Z1495 93),Z6136,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),(R Z6882 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,Z7721,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R Z7848 u64 64),(R u1 Z89 1)⟩,⟨Z1042,Z5264,Z1042,Z1042⟩,⟨(R (R Z1813 u97 97) u103 103),Z6430,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2556 113),Z7209,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3860,Z300,Z300⟩,⟨(R u93 Z1292 93),Z5653,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1963,Z6620,Z1963,Z1963⟩,⟨Z2777,(R Z7396 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z533,(R (R Z4808 u8 8) u72 72),Z533,Z533⟩,⟨Z1409,Z5990,Z1409,Z1409⟩,⟨Z2199,(R Z6799 u108 108),Z2199,Z2199⟩,⟨Z2989,Z7582,Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4955,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z6190,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),Z6969,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7743,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1121 u24 24),Z5432,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1830,(R Z6506 u108 108),Z1830,Z1830⟩,⟨(R u113 Z2604 113),(R Z7272 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3884,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,Z5712,Z1336,Z1336⟩,⟨(R Z2051 u39 39),Z6658,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2835 u127 127),Z7516,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z554,(R (R (R (R Z4830 u8 8) u39 39) u72 72) u103 103),Z554,Z554⟩,⟨(R u60 Z1429 60),Z6022,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2241,(R Z6832 u108 108),Z2241,Z2241⟩,⟨Z3041,Z7620,Z3041,Z3041⟩⟩,⟨⟨(R Z772 u80 80),Z5037,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1565 29),Z6250,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,(R Z7016 u108 108),Z2382,Z2382⟩,⟨Z3351,Z7770,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3470,Z7806,(R u65 Z20 65)⟩,⟨Z926,Z5160,Z926,Z926⟩,⟨Z1723,Z6368,Z1723,Z1723⟩,⟨(R Z2485 u80 80),Z7087,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z207 1),Z3719,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1172 u24 24),Z5501,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1866 u108 108),Z6550,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7326,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z489,(R (R Z4755 u8 8) u72 72),Z489,Z489⟩,⟨Z1360,(R (R Z5794 u39 39) u103 103),Z1360,Z1360⟩,⟨Z2136,(R Z6700 u64 64),Z2136,Z2136⟩,⟨Z2877,(R Z7539 u108 108),Z2877,Z2877⟩⟩,⟨⟨Z574,(R (R Z4859 u8 8) u72 72),Z574,Z574⟩,⟨(R (R u29 Z1483 29) u61 61),Z6096,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2298 45),(R Z6863 u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7707,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3534,(R (R Z7831 u64 64) u108 108),(R u65 Z62 65)⟩,⟨(R u20 Z991 20),Z5242,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1763 u97 97),Z6406,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2527 49),Z7158,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z282,Z3769,Z282,Z282⟩,⟨(R u88 Z1242 88),Z5601,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1940,Z6592,Z1940,Z1940⟩,⟨Z2757,(R Z7370 u108 108),Z2757,Z2757⟩⟩,⟨⟨Z508,(R (R Z4775 u8 8) u72 72),Z508,Z508⟩,⟨Z1393,Z5954,Z1393,Z1393⟩,⟨(R Z2184 u108 108),Z6769,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2933 113),Z7555,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4884 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1499 93),Z6146,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),Z6946,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3206,Z7725,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3596,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z5280,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z6438,Z1818,Z1818⟩,⟨Z2575,Z7221,Z2575,Z2575⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3868,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1309,Z5658,Z1309,Z1309⟩,⟨Z1969,(R Z6632 u108 108),Z1969,Z1969⟩,⟨Z2781,Z7492,Z2781,Z2781⟩⟩,⟨⟨Z537,(R (R Z4814 u8 8) u72 72),Z537,Z537⟩,⟨Z1413,Z5998,Z1413,Z1413⟩,⟨Z2212,Z6804,Z2212,Z2212⟩,⟨(R Z2993 u124 124),(R Z7587 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z684 16),(R (R Z5004 u39 39) u103 103),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1531 93),(R Z6208 u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2338 45),Z6986,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7749 u108 108),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z139,Z3647,Z139,Z139⟩,⟨Z1131,Z5441,Z1131,Z1131⟩,⟨Z1834,Z6514,Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z7281,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4734 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R (R Z5727 u39 39) u103 103),Z1343,Z1343⟩,⟨(R Z2056 u8 8),Z6666,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7520,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z558,(R (R Z4836 u8 8) u72 72),Z558,Z558⟩,⟨Z1440,Z6030,Z1440,Z1440⟩,⟨Z2246,Z6839,Z2246,Z2246⟩,⟨(R (R Z3048 u124 124) u127 127),Z7630,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z778 16),Z5066,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6264,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7021 u64 64) u108 108),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3373,(R Z7776 u108 108),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,(R Z7818 u108 108),(R u65 Z28 65)⟩,⟨(R (R Z933 u81 81) u84 84),Z5176,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1735 u33 33),(R Z6374 u108 108),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7092,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3729,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1179 88),Z5526,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1870 u108 108),Z6560,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2708 113),(R Z7346 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z496,(R (R (R (R Z4760 u8 8) u39 39) u72 72) u103 103),Z496,Z496⟩,⟨Z1377,Z5807,Z1377,Z1377⟩,⟨Z2156,(R Z6712 u64 64),Z2156,Z2156⟩,⟨(R u88 Z2881 88),Z7543,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4864 u8 8) u72 72),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1487 93),Z6114,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),(R (R Z6868 u64 64) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7712 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,Z7835,(R u65 Z66 65)⟩,⟨(R u20 Z998 20),Z5252,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6414,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2532 49),(R Z7181 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5612,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1951,(R Z6602 u108 108),Z1951,Z1951⟩,⟨Z2769,(R Z7379 u108 108),Z2769,Z2769⟩⟩,⟨⟨Z512,(R (R Z4780 u8 8) u72 72),Z512,Z512⟩,⟨Z1400,Z5964,Z1400,Z1400⟩,⟨(R Z2188 u108 108),Z6774,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u60 Z2947 60),Z7559,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4894 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z6154,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2325 109),Z6951,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7733,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1091 u81 81),(R (R Z5290 u39 39) u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1822,(R Z6446 u64 64),Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z7242,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3876,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1327,(R (R Z5681 u39 39) u103 103),Z1327,Z1327⟩,⟨Z1974,(R Z6640 u108 108),Z1974,Z1974⟩,⟨Z2785,Z7496,Z2785,Z2785⟩⟩,⟨⟨Z543,(R (R Z4819 u8 8) u72 72),Z543,Z543⟩,⟨(R u60 Z1417 60),Z6006,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2232,Z6810,Z2232,Z2232⟩,⟨Z2997,(R Z7598 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R Z718 u80 80),Z5010,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1535 93),Z6220,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),(R Z6991 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,Z7754,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3675,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 Z1135 88),(R (R Z5456 u39 39) u103 103),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1838,Z6524,Z1838,Z1838⟩,⟨Z2626,Z7309,Z2626,Z2626⟩⟩,⟨⟨Z471,(R (R Z4739 u8 8) u72 72),Z471,Z471⟩,⟨Z1347,Z5734,Z1347,Z1347⟩,⟨Z2073,Z6674,Z2073,Z2073⟩,⟨Z2846,(R Z7524 u108 108),Z2846,Z2846⟩⟩,⟨⟨Z562,(R (R (R (R Z4841 u8 8) u39 39) u72 72) u103 103),Z562,Z562⟩,⟨(R Z1460 u84 84),Z6050,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2251,Z6843,Z2251,Z2251⟩,⟨(R u60 Z3054 60),(R Z7690 u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z5107 u39 39) u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1590 93),Z6274,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),Z7025,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3380,Z7782,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3506,(R (R Z7822 u64 64) u108 108),(R u1 Z37 1)⟩,⟨(R Z962 u17 17),Z5215,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1751,Z6382,Z1751,Z1751⟩,⟨(R u113 Z2511 113),(R Z7127 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨(R u88 Z1183 88),(R (R Z5551 u39 39) u103 103),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z1917 109),(R Z6574 u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2726 113),(R Z7352 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z500,(R (R Z4764 u8 8) u72 72),Z500,Z500⟩,⟨Z1383,(R (R Z5824 u39 39) u103 103),Z1383,Z1383⟩,⟨Z2162,Z6729,Z2162,Z2162⟩,⟨(R u88 Z2885 88),(R Z7547 u108 108),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4871 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1491 93),Z6128,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),Z6872,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7716 u108 108),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R Z7842 u64 64),(R u65 Z70 65)⟩,⟨(R u20 Z1005 20),Z5259,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1800,(R Z6422 u108 108),Z1800,Z1800⟩,⟨(R u113 Z2552 113),Z7205,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3830,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1255 29),(R (R Z5630 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,Z6610,Z1957,Z1957⟩,⟨Z2773,Z7383,Z2773,Z2773⟩⟩,⟨⟨Z522,(R (R Z4802 u8 8) u72 72),Z522,Z522⟩,⟨Z1404,Z5978,Z1404,Z1404⟩,⟨Z2194,Z6793,Z2194,Z2194⟩,⟨Z2965,(R Z7566 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4913 u39 39) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1507 29),(R Z6168 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2330 45),Z6957,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3304,Z7738,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1117 u24 24),Z5296,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1826,Z6498,Z1826,Z1826⟩,⟨(R u49 Z2590 49),Z7251,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3880,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1331,Z5693,Z1331,Z1331⟩,⟨Z2041,(R (R Z6649 u64 64) u108 108),Z2041,Z2041⟩,⟨(R Z2810 u39 39),Z7512,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z547,(R (R Z4824 u8 8) u72 72),Z547,Z547⟩,⟨(R u60 Z1423 60),Z6014,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2237 u108 108),Z6815,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7613 u108 108),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z722,(R (R Z5029 u39 39) u103 103),Z722,Z722⟩,⟨(R u29 Z1555 29),Z6237,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2362 109),(R Z7002 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3335,(R Z7758 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3691,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1140,Z5464,Z1140,Z1140⟩,⟨Z1850,Z6534,Z1850,Z1850⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z7313 u108 108),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z479,(R (R Z4744 u8 8) u72 72),Z479,Z479⟩,⟨Z1352,(R (R Z5753 u39 39) u103 103),Z1352,Z1352⟩,⟨(R (R Z2081 u72 72) u103 103),Z6680,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7531,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4845 u8 8) u72 72),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6068,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 Z2256 60),(R Z6849 u108 108),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3061 60),Z7695,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z793 16),Z5122,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6290 u64 64),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u16 Z2448 16),Z7034,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3390,Z7789,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3452,(R Z7801 u108 108),(R u1 Z12 1)⟩,⟨Z883,Z5152,Z883,Z883⟩,⟨(R u88 Z1650 88),Z6360,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2482 u108 108),Z7084,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z194,Z3715,Z194,Z194⟩,⟨(R Z1169 u24 24),Z5490,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1860,(R Z6544 u108 108),Z1860,Z1860⟩,⟨(R Z2675 u124 124),Z7318,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z485,(R (R Z4751 u8 8) u72 72),Z485,Z485⟩,⟨Z1357,Z5768,Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z6692,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2873 88),Z7536,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4854 u8 8) u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1473 29),Z6084,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2262 60),Z6857,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3072 60),Z7703,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3530,(R Z7828 u108 108),(R u1 Z42 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z5233,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1760 u97 97),Z6396,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2523 49),Z7139,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3763,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 Z1229 88),Z5591,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1935,Z6584,Z1935,Z1935⟩,⟨Z2749,(R Z7361 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z505,(R (R Z4772 u8 8) u72 72),Z505,Z505⟩,⟨Z1390,Z5845,Z1390,Z1390⟩,⟨Z2180,Z6765,Z2180,Z2180⟩,⟨(R u113 Z2921 113),Z7552,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z594,(R (R (R (R Z4878 u8 8) u39 39) u72 72) u103 103),Z594,Z594⟩,⟨(R u93 Z1496 93),Z6138,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),Z6887,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3197,(R Z7722 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3593,(R Z7851 u64 64),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z5266,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6432,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2557 113),Z7211,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3861,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1293 93),Z5654,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1966,Z6624,Z1966,Z1966⟩,⟨Z2778,(R Z7397 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z534,(R (R Z4809 u8 8) u72 72),Z534,Z534⟩,⟨Z1410,Z5992,Z1410,Z1410⟩,⟨Z2209,Z6800,Z2209,Z2209⟩,⟨Z2990,Z7583,Z2990,Z2990⟩⟩,⟨⟨Z671,(R (R Z4971 u39 39) u103 103),Z671,Z671⟩,⟨(R u93 Z1528 93),Z6200,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2335 45),Z6982,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7745,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1122 88),Z5434,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1831,(R Z6508 u108 108),Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R Z7275 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3885,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1337,Z5718,Z1337,Z1337⟩,⟨(R (R Z2052 u8 8) u39 39),Z6660,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2836 u103 103),Z7517,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z555,(R (R Z4831 u8 8) u72 72),Z555,Z555⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6024,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2243,Z6833,Z2243,Z2243⟩,⟨Z3045,Z7621,Z3045,Z3045⟩⟩,⟨⟨(R Z773 u80 80),Z5058,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6256,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2383 45),(R Z7017 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3352,Z7771,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,(R Z7807 u64 64),(R u65 Z21 65)⟩,⟨(R (R Z930 u81 81) u84 84),Z5163,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1730,Z6369,Z1730,Z1730⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7088 u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3722,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1173 u24 24),Z5514,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1867,Z6552,Z1867,Z1867⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7331 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z491,(R (R Z4756 u8 8) u72 72),Z491,Z491⟩,⟨Z1368,Z5797,Z1368,Z1368⟩,⟨Z2150,Z6704,Z2150,Z2150⟩,⟨Z2878,Z7540,Z2878,Z2878⟩⟩,⟨⟨Z575,(R (R (R (R Z4860 u8 8) u39 39) u72 72) u103 103),Z575,Z575⟩,⟨(R u93 Z1484 93),(R Z6100 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),(R Z6864 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7708,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R (R Z7832 u64 64) u108 108),(R u65 Z63 65)⟩,⟨(R u20 Z992 20),Z5245,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1765,Z6408,Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z7165,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z283,Z3773,Z283,Z283⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z5603,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1943,Z6594,Z1943,Z1943⟩,⟨Z2763,Z7375,Z2763,Z2763⟩⟩,⟨⟨Z509,(R (R (R (R Z4776 u8 8) u39 39) u72 72) u103 103),Z509,Z509⟩,⟨Z1394,Z5956,Z1394,Z1394⟩,⟨(R Z2185 u108 108),Z6771,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2934 113),(R Z7556 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4885 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1500,Z6148,Z1500,Z1500⟩,⟨(R u109 Z2322 109),Z6948,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3207,Z7730,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z5283,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,Z6440,Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z7238,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z340,Z3873,Z340,Z340⟩,⟨Z1310,Z5661,Z1310,Z1310⟩,⟨Z1971,(R Z6634 u108 108),Z1971,Z1971⟩,⟨Z2782,Z7493,Z2782,Z2782⟩⟩,⟨⟨Z539,(R (R Z4815 u8 8) u72 72),Z539,Z539⟩,⟨Z1414,Z6000,Z1414,Z1414⟩,⟨Z2229,(R Z6805 u64 64),Z2229,Z2229⟩,⟨(R Z2994 u124 124),Z7588,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z685 16),Z5005,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1532 93),Z6210,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2339 45),Z6987,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3317,(R Z7751 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z141,Z141⟩,⟨(R u88 Z1132 88),Z5447,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1835,Z6516,Z1835,Z1835⟩,⟨(R u113 Z2615 113),Z7285,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z455,(R (R Z4736 u8 8) u72 72),Z455,Z455⟩,⟨Z1344,(R (R Z5730 u39 39) u103 103),Z1344,Z1344⟩,⟨Z2067,Z6668,Z2067,Z2067⟩,⟨Z2840,(R Z7521 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z559,(R (R Z4838 u8 8) u72 72),Z559,Z559⟩,⟨Z1442,Z6032,Z1442,Z1442⟩,⟨(R u60 Z2248 60),Z6840,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3049 u124 124),(R Z7631 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z780 16),Z5071,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1580 93),(R Z6266 u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),Z7022,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3375,(R Z7777 u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3500,(R Z7819 u108 108),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z934 u81 81),Z5208,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1736 u33 33),(R Z6376 u108 108),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2506 113),Z7093,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1180 88),(R (R Z5534 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1871,Z6564,Z1871,Z1871⟩,⟨(R u113 Z2713 113),Z7347,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z497,(R (R Z4761 u8 8) u72 72),Z497,Z497⟩,⟨Z1380,Z5812,Z1380,Z1380⟩,⟨Z2157,(R Z6724 u108 108),Z2157,Z2157⟩,⟨(R u88 Z2882 88),Z7544,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z579,(R (R (R (R Z4868 u8 8) u39 39) u72 72) u103 103),Z579,Z579⟩,⟨(R u93 Z1488 93),Z6118,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2308 45),Z6869,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7713 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,Z7837,(R u65 Z67 65)⟩,⟨(R u20 Z999 20),Z5254,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1789 u33 33),Z6416,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2549 113),Z7186,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z293,Z3824,Z293,Z293⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R (R Z5625 u39 39) u103 103),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1953,(R Z6604 u108 108),Z1953,Z1953⟩,⟨Z2770,(R Z7380 u108 108),Z2770,Z2770⟩⟩,⟨⟨Z513,(R (R Z4782 u8 8) u72 72),Z513,Z513⟩,⟨Z1401,Z5966,Z1401,Z1401⟩,⟨Z2189,Z6775,Z2189,Z2189⟩,⟨(R u60 Z2958 60),Z7562,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4896 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1504 29),Z6156,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2326 109),(R Z6952 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7734 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,Z5292,Z1095,Z1095⟩,⟨Z1823,(R Z6448 u64 64),Z1823,Z1823⟩,⟨(R u49 Z2587 49),Z7246,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3877,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1328,(R (R Z5682 u39 39) u103 103),Z1328,Z1328⟩,⟨Z1975,(R Z6642 u108 108),Z1975,Z1975⟩,⟨Z2786,Z7498,Z2786,Z2786⟩⟩,⟨⟨Z544,(R (R Z4820 u8 8) u72 72),Z544,Z544⟩,⟨(R u20 Z1418 20),Z6008,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2233,(R Z6811 u108 108),Z2233,Z2233⟩,⟨(R Z2998 u124 124),Z7599,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5013 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1536 93),Z6224,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2359 109),Z6992,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3323,Z7755,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z176,Z3677,Z176,Z176⟩,⟨(R u88 Z1136 88),Z5457,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1845,Z6528,Z1845,Z1845⟩,⟨Z2628,Z7310,Z2628,Z2628⟩⟩,⟨⟨Z472,(R (R Z4740 u8 8) u72 72),Z472,Z472⟩,⟨Z1348,Z5736,Z1348,Z1348⟩,⟨(R (R Z2078 u72 72) u103 103),Z6676,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2852,Z7525,Z2852,Z2852⟩⟩,⟨⟨Z563,(R (R Z4842 u8 8) u72 72),Z563,Z563⟩,⟨(R (R Z1461 u84 84) u124 124),Z6052,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2252 60),Z6846,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3055 60),Z7691,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z787 16),Z5115,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1591 93),Z6278,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),(R Z7026 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3382,Z7783,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3508,(R Z7823 u108 108),(R u1 Z38 1)⟩,⟨Z979,Z5217,Z979,Z979⟩,⟨Z1753,Z6384,Z1753,Z1753⟩,⟨(R u113 Z2512 113),Z7128,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z256,Z3758,Z256,Z256⟩,⟨(R u88 Z1184 88),Z5557,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6576 u108 108),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2731,Z7353,Z2731,Z2731⟩⟩,⟨⟨Z501,(R (R Z4766 u8 8) u72 72),Z501,Z501⟩,⟨Z1384,(R (R Z5828 u39 39) u103 103),Z1384,Z1384⟩,⟨Z2170,Z6748,Z2170,Z2170⟩,⟨(R u88 Z2886 88),(R Z7548 u108 108),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4872 u8 8) u72 72),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1492 93),Z6130,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),(R Z6873 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7718,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,Z7844,(R u65 Z71 65)⟩,⟨(R u20 Z1009 20),(R (R Z5260 u39 39) u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1801,(R Z6424 u108 108),Z1801,Z1801⟩,⟨(R u113 Z2553 113),Z7206,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3854,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1281 93),Z5633,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1960,Z6612,Z1960,Z1960⟩,⟨Z2774,Z7386,Z2774,Z2774⟩⟩,⟨⟨Z525,(R (R Z4804 u8 8) u72 72),Z525,Z525⟩,⟨Z1406,Z5980,Z1406,Z1406⟩,⟨Z2196,Z6795,Z2196,Z2196⟩,⟨Z2978,Z7579,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4929 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z6170,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2331 45),(R Z6958 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3305,Z7739,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1118 u24 24),Z5303,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1827,Z6500,Z1827,Z1827⟩,⟨(R u49 Z2591 49),(R Z7258 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨Z1332,Z5694,Z1332,Z1332⟩,⟨Z2042,(R (R Z6652 u64 64) u108 108),Z2042,Z2042⟩,⟨Z2817,Z7513,Z2817,Z2817⟩⟩,⟨⟨Z548,(R (R Z4826 u8 8) u72 72),Z548,Z548⟩,⟨(R u20 Z1424 20),Z6016,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2238 u108 108),Z6816,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7616 u108 108),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z724,(R (R Z5032 u39 39) u103 103),Z724,Z724⟩,⟨(R u29 Z1556 29),Z6238,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2363 109),Z7003,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3337,Z7761,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3696,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1146,Z5474,Z1146,Z1146⟩,⟨Z1851,Z6536,Z1851,Z1851⟩,⟨(R u20 Z2647 20),Z7314,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z480,(R (R Z4745 u8 8) u72 72),Z480,Z480⟩,⟨Z1353,Z5759,Z1353,Z1353⟩,⟨(R u45 Z2084 45),Z6682,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2867,(R Z7532 u108 108),Z2867,Z2867⟩⟩,⟨⟨Z567,(R (R Z4847 u8 8) u72 72),Z567,Z567⟩,⟨(R (R Z1465 u84 84) u124 124),Z6072,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2257,Z6850,Z2257,Z2257⟩,⟨(R u60 Z3062 60),Z7697,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z796 16),Z5125,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u88 Z1637 88),(R Z6292 u64 64),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u16 Z2453 16),(R Z7036 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3413,(R Z7797 u108 108),Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32719 ok32719)
