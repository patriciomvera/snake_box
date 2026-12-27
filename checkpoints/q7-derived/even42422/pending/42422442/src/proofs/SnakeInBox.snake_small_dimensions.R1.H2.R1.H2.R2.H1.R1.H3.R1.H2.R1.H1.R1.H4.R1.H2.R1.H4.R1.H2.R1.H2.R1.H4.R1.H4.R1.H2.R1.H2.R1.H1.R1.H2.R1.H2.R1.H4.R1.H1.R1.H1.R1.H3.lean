import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s30469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105537) (lf 57349) (lf 57349)) (node (lf 303139) (lf 107213927809068) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 900815587817930782) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 140747018371086) (lf 1827027) (lf 1827027))) (node (node (lf 9740205143286557491204) (lf 3391797) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452171) (lf 1008911876090257472) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 1008918477992099916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 9076734923155465437220) (lf 1876069) (lf 1876069))) (node (node (lf 95667176464522) (lf 3539291) (lf 95667176464522) (lf 95667176464522)) (node (lf 97318524493969) (lf 123156577779808) (lf 97318524493969) (lf 97318524493969)) (node (lf 61028197523471) (lf 8265006136212335362102) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484331) (lf 9002947957855609290808) (lf 16980484331) (lf 16980484331))) (node (node (lf 118207768879251) (lf 109962102702152) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957927) (lf 918817891967811608) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 1099008059235991579) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664461525) (lf 9003074076237361938520) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1204363) (lf 3211529) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 819749701120606252) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 918834384642424862) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 891794094777991188) (lf 16980353237) (lf 16980353237))) (node (node (lf 110512261243017) (lf 3522875) (lf 110512261243017) (lf 110512261243017)) (node (lf 95119232770189) (lf 117653516173379) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745221) (lf 864785691690139692) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099008067021611172) (lf 7969885243834116915238) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 936845489248239752) (lf 3309929) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3691421747) (lf 1008901983707070510) (lf 3691421747) (lf 3691421747)) (node (lf 15101206729) (lf 7896125303430559924288) (lf 15101206729) (lf 15101206729)) (node (lf 13503516619794991923246) (lf 1098987168514752580) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 48929945346069) (lf 138551552508028) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 7084360455804573614104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 8781478916191355863048) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 135805995245751))) (node (node (node (lf 9463472261) (lf 3277079) (lf 9463472261) (lf 9463472261)) (node (lf 6715398561535624495238) (lf 1008901980485607470) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 869299194305118384) (lf 1008916274136809502) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338137) (lf 9002839852772854530070) (lf 6510338137) (lf 6510338137))) (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 92369178460184) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443769480) (lf 864786791201767470) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 1062946276330995760) (lf 16577847527) (lf 16577847527))) (node (node (lf 10182981044251920580612) (lf 3424633) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93091568025198314593337380) (lf 918839886764146752) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369477) (lf 8265105225299742343240) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040730801) (lf 140753863868484) (lf 16040730801) (lf 16040730801))) (node (node (lf 84122774184073) (lf 83568118751256) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 7896107267041817853976) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973385241) (lf 1153035862943596552) (lf 5973385241) (lf 5973385241)) (lf 1693418338862694456))) (node (node (node (lf 4765048839) (lf 3260711) (lf 4765048839) (lf 4765048839)) (node (lf 101716705222793) (lf 900825489529700416) (lf 101716705222793) (lf 101716705222793)) (node (lf 97926681079912863791333380) (lf 864785697729937452) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843811) (lf 7674674287159932289060) (lf 843811) (lf 843811))) (node (node (lf 13758472325) (lf 3342675) (lf 13758472325) (lf 13758472325)) (node (lf 8781505959783715651750) (lf 100065222246430) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 864790089736650804) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 1153055656837546032) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 10939924510) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 117657408553038) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007239381) (lf 78073580519438) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986913395) (lf 1153051260267364422) (lf 7986913395) (lf 7986913395))) (node (node (lf 221203) (lf 109964249595934) (lf 221203) (lf 221203)) (node (lf 516139) (lf 11274928158) (lf 516139) (lf 516139)) (node (lf 977398781112287384) (lf 7969930265536739541004) (lf 977398781112287384) (lf 977398781112287384)) (lf 1153060609204256956)))) (node (node (node (node (lf 286739) (lf 17248821441) (lf 286739) (lf 286739)) (node (lf 1400995) (lf 105564391891008) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 1008901980485435422) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 8707800029585975410702) (lf 1810525) (lf 1810525))) (node (node (lf 92918464454791) (lf 3522869) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941055131685) (lf 1135014321366990912) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964805) (lf 1135030262674980960) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 9003074047650059616292) (lf 7047258149) (lf 7047258149))) (node (node (lf 97316511015053) (lf 3440993) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702673) (lf 864785696119324716) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 1008906378532208694) (lf 1712209) (lf 1712209)) (node (lf 16980484325) (lf 9002983986652628320312) (lf 16980484325) (lf 16980484325))) (node (node (lf 118209782145171) (lf 112159850332227) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 1008889885857398808) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 7969660047360073564168) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980596) (lf 1153055659521900632) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1597587) (lf 3326217) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 878307491996762156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 1008906378532012062) (lf 12953575599) (lf 12953575599)) (node (lf 2072797) (lf 8560181044298291658772) (lf 2072797) (lf 2072797))) (node (node (lf 7379454317793297612932) (lf 3440961) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812884133) (lf 963886874261880899) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933703852041) (lf 9298023798844391161900) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274567) (lf 1153040263003439142) (lf 7047274567) (lf 7047274567))) (node (node (lf 5570224147) (lf 3309933) (lf 5570224147) (lf 5570224147)) (node (lf 12282405043) (lf 900818891184865332) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 963875879145553984) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 1062963868517138500) (lf 16040911023) (lf 16040911023))) (node (node (lf 31337759301641) (lf 92369916723224) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655861) (lf 8264952076524132401176) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603593) (lf 972852292208853000) (lf 48934106603593) (lf 48934106603593)) (lf 1112522164304265398))) (node (node (node (lf 11074117765) (lf 3440927) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 954862087988478004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620096901296) (lf 1008918473160097822) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 141302345490641) (lf 1098960780235669526) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9731940491) (lf 3424585) (lf 9731940491) (lf 9731940491)) (node (lf 91277957943849737030778894) (lf 864774701003046936) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5302214667) (lf 9298023799943902789678) (lf 5302214667) (lf 5302214667)) (node (lf 16577781927) (lf 7969885249331675054128) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 1008911879311720512) (lf 101716973740197) (lf 101716973740197)) (node (lf 51133264076869) (lf 9298113888429124780108) (lf 51133264076869) (lf 51133264076869)) (node (lf 17248919761) (lf 8781587036667273412678) (lf 17248919761) (lf 17248919761))) (node (node (lf 119307280507017) (lf 1008889885857701912) (lf 119307280507017) (lf 119307280507017)) (node (lf 101716973658265) (lf 1008889885857792024) (lf 101716973658265) (lf 101716973658265)) (node (lf 123709622509781) (lf 1153049057083326472) (lf 123709622509781) (lf 123709622509781)) (lf 1024123))) (node (node (node (lf 13355786375) (lf 3440941) (lf 13355786375) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 918839888039215168) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 47834058006599) (lf 1008901985317683246) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 972867685371641892) (lf 1876163) (lf 1876163))) (node (node (lf 25840603750411) (lf 3473749) (lf 25840603750411) (lf 25840603750411)) (node (lf 1450033) (lf 9664315422) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 9298023803242437673012) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 1044936275599589432) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830836387863) (lf 13087604880) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 1008922874427998292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269854716114) (lf 936838890701586468) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16443662515) (lf 8707836094666878156880) (lf 16443662515) (lf 16443662515))) (node (node (lf 12617678988) (lf 13086867486) (lf 12617678988) (lf 12617678988)) (node (lf 94905178124558540946620442) (lf 810742494416699422) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761939) (lf 6493920524759159963662) (lf 761939) (lf 761939)) (lf 17249001711)))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 112161461657676) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548469) (lf 918833285130780702) (lf 1548469) (lf 1548469)) (node (lf 6241820749) (lf 1153051256509267982) (lf 6241820749) (lf 6241820749))) (node (node (lf 84122371432581) (lf 3506487) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416781) (lf 1008916274136809539) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874311) (lf 7527082324569524437036) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 1153018272770555942) (lf 7852564517) (lf 7852564517))) (node (node (lf 97316510998665) (lf 3539297) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751766673) (lf 963864887921655852) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 7527172407557188288576) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980484269) (lf 9076843020541638803512) (lf 16980484269) (lf 16980484269))) (node (node (lf 963870386017198226) (lf 116557896908867) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 135801968418967) (lf 963862689435271192) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415255) (lf 792708305771692040) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041811574325428) (lf 1153055660864077932) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2483101701) (lf 3244301) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 1008900880973791267) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564847) (lf 105558351282206) (lf 1564847) (lf 1564847)) (node (lf 6510338079) (lf 7674584207470803320854) (lf 6510338079) (lf 6510338079))) (node (node (lf 1006739467) (lf 3547567) (lf 1006739467) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 1135023665269669972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906183) (lf 8265096202707324796972) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927719) (lf 7305739412282139934768) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 3309935) (lf 12013723795) (lf 12013723795)) (node (lf 16308953267) (lf 1008905282241953844) (lf 16308953267) (lf 16308953267)) (node (lf 102158438002440724053245970) (lf 8265096213702441074752) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248936173) (lf 1044953867785797700) (lf 17248936173) (lf 17248936173))) (node (node (lf 5972893717) (lf 878297595049787416) (lf 5972893717) (lf 5972893717)) (node (lf 4362543157) (lf 7379562404179991855128) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 7674737322161552801800) (lf 6510288983) (lf 6510288983)) (lf 7986815065))) (node (node (node (lf 1543577607) (lf 3178789) (lf 1543577607) (lf 1543577607)) (node (lf 97318121824393) (lf 1135006073083625524) (lf 97318121824393) (lf 97318121824393)) (node (lf 680003) (lf 123151745400862) (lf 680003) (lf 680003)) (node (lf 1013431976714764496) (lf 9076770944255903072278) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13758472331) (lf 3457357) (lf 13758472331) (lf 13758472331)) (node (lf 97318524477583) (lf 954846693550620696) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388921925) (lf 8265096203806836424750) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621353597059760200) (lf 9002947953457562779696) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10268876933) (lf 3441021) (lf 10268876933) (lf 10268876933)) (node (lf 134702322573461) (lf 954873081829687368) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 1008923970718318670) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248886961) (lf 8707836089169320017990) (lf 17248886961) (lf 17248886961))) (node (node (lf 119309428007061) (lf 94568939094046) (lf 119309428007061) (lf 119309428007061)) (node (lf 864792845495992472) (lf 9298167903037351002136) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622509721) (lf 7674584201973245181964) (lf 123709622509721) (lf 123709622509721)) (lf 14020088513050675347516))) (node (node (node (lf 11208417415) (lf 3359023) (lf 11208417415) (lf 11208417415)) (node (lf 8560118009301034123400) (lf 107215269249088) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 98531217785703672605851654) (lf 1008906383364194358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 7969885242734605287460) (lf 1892547) (lf 1892547))) (node (node (lf 9961593097067773902854) (lf 3424599) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 167129056133164) (lf 138548129792030) (lf 167129056133164) (lf 167129056133164)) (node (lf 1062970472298815690) (lf 1008905279020580916) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1071986469458493610) (lf 7674737348549831868472) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47830836371463) (lf 107214061830190) (lf 47830836371463) (lf 47830836371463)) (node (lf 65424767508519) (lf 1135030261064368224) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364884) (lf 140749837393976) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007157) (lf 1153049061915164752) (lf 2007157) (lf 2007157))) (node (node (lf 120958896734348) (lf 117660831105054) (lf 120958896734348) (lf 120958896734348)) (node (lf 1564851) (lf 94563234840606) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 6789194530728616263694) (lf 778315) (lf 778315)) (lf 140753999085758)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 99517413531813) (lf 123158389915744) (lf 99517413531813) (lf 99517413531813)) (node (lf 2072765) (lf 1008905279020367902) (lf 2072765) (lf 2072765)) (node (lf 15101305037) (lf 7674638249566820237332) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187370117) (lf 3391803) (lf 110511187370117) (lf 110511187370117)) (node (lf 90673421238059478307651596) (lf 1008918477656555596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259986953) (lf 7084369473998944649260) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 972868784883269670) (lf 15638241445) (lf 15638241445))) (node (node (lf 792713258540826760) (lf 3342691) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11879653521) (lf 918829991159496750) (lf 11879653521) (lf 11879653521)) (node (lf 114912724066449) (lf 8265042170506912530496) (lf 114912724066449) (lf 114912724066449)) (node (lf 61030076637231) (lf 1153055657374416952) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1253401) (lf 123154966773827) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 6641611576436974796824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 9002803816279254106120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986798647))) (node (node (node (lf 4630618117) (lf 3195157) (lf 4630618117) (lf 4630618117)) (node (lf 100616656707719) (lf 1135001672419401772) (lf 100616656707719) (lf 100616656707719)) (node (lf 11806208975238779568176) (lf 1135012667535654942) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321431) (lf 9002803823975835500566) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624254603) (lf 3293509) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 1135024762163740739) (lf 1433647) (lf 1433647)) (node (lf 1044953874766045382) (lf 8264952088618760306734) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16040927463) (lf 891809487940780080) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801122323) (lf 3506547) (lf 46732801122323) (lf 46732801122323)) (node (lf 64324987412517) (lf 918834389206007862) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309215443) (lf 9298167925027583557696) (lf 16309215443) (lf 16309215443)) (node (lf 16040927441) (lf 1108004263508508740) (lf 16040927441) (lf 16040927441))) (node (node (lf 5972893705) (lf 864780748853870616) (lf 5972893705) (lf 5972893705)) (node (lf 106115288719541) (lf 7896071238244798824472) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287332425) (lf 1153030365385375752) (lf 53332287332425) (lf 53332287332425)) (lf 7852597305))) (node (node (node (lf 2617368583) (lf 3326245) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402121) (lf 954863182198366262) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734412161093) (lf 1135023662652096542) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214430691536) (lf 7674593222366639472676) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 11611021453) (lf 3408207) (lf 11611021453) (lf 11611021453)) (node (lf 131403384971431) (lf 11275468830) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 7379517383576880857140) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241449) (lf 1153040263674527792) (lf 15638241449) (lf 15638241449))) (node (node (lf 12147925125) (lf 3383707) (lf 12147925125) (lf 12147925125)) (node (lf 134702591025317) (lf 954875280852942924) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974708232082422267924) (lf 9298167937122211463254) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153052362330144944) (lf 8707908146763358076998) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 972878684850667668) (lf 105564055535646) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499763) (lf 100066832859166) (lf 499763) (lf 499763)) (node (lf 119311307448473) (lf 972854491232108556) (lf 119311307448473) (lf 119311307448473)) (lf 141304224719085))) (node (node (node (lf 1122313) (lf 3244337) (lf 1122313) (lf 1122313)) (node (lf 3154468875) (lf 963875879145463872) (lf 3154468875) (lf 3154468875)) (node (lf 118210990497927) (lf 1008911880922333248) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 8560226089090658467876) (lf 1925283) (lf 1925283))) (node (node (lf 96216999387271) (lf 3391835) (lf 96216999387271) (lf 96216999387271)) (node (lf 106114751783085) (lf 109962438246472) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062970472298815628) (lf 7379562420672666271798) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 59930564993069) (lf 9002902921859335503928) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 84023517546404981246148614) (lf 105562780467235) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 810731499300306968) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 134148203773979) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 8781695132953935151192) (lf 7852433461) (lf 7852433461))) (node (node (lf 6509813785) (lf 138546786885662) (lf 6509813785) (lf 6509813785)) (node (lf 1548349) (lf 1135001672419213342) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 891790796243107854) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2105597))))) (node (node (node (node (node (lf 90117) (lf 17248821441) (lf 90117) (lf 90117)) (node (lf 319523) (lf 95668787241006) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 918829986595848222) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 7969885230639977381902) (lf 1827019) (lf 1827019))) (node (node (lf 1188989885655097350) (lf 3424565) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 15772016811) (lf 1008913531800387648) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 123156577386574) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726437) (lf 1153035864822644772) (lf 7315726437) (lf 7315726437))) (node (node (lf 95667176464518) (lf 3318163) (lf 95667176464518) (lf 95667176464518)) (node (lf 11879702697) (lf 138549740568700) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929465414) (lf 9298023804341949300790) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726093) (lf 8560262128882793775160) (lf 15906726093) (lf 15906726093))) (node (node (lf 100615582834823) (lf 109960827043907) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957911) (lf 83568118448152) (lf 101717107957911) (lf 101717107957911)) (node (lf 103366625961301253300994070) (lf 140753863868443) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664461493) (lf 1153051261475323992) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1335435) (lf 3227913) (lf 1335435) (lf 1335435)) (node (lf 6641602578041397330052) (lf 819749694678155308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309023) (lf 100060793061406) (lf 4228309023) (lf 4228309023)) (node (lf 1810645) (lf 972858889278619668) (lf 1810645) (lf 1810645))) (node (node (lf 6198790635083801870468) (lf 3350935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739125925) (lf 123151745400899) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933166948361) (lf 7822284272944942678060) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 8560181054193896308774) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3342697) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 1135002773273673774) (lf 3557187603) (lf 3557187603)) (node (lf 14027399313) (lf 8265060184905422045248) (lf 14027399313) (lf 14027399313)) (node (lf 1958123) (lf 140750776483908) (lf 1958123) (lf 1958123))) (node (node (lf 1677910025) (lf 89620398456856) (lf 1677910025) (lf 1677910025)) (node (lf 1515577) (lf 7379508360984463310872) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 9002839845076273135624) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781975))) (node (node (node (lf 10000343173) (lf 3424537) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707362447522) (lf 864790088998453300) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1153027620231151800) (lf 1135017065582231582) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510288977) (lf 891795194289618966) (lf 6510288977) (lf 6510288977))) (node (node (lf 42334217674763) (lf 3260743) (lf 42334217674763) (lf 42334217674763)) (node (lf 61026049777679) (lf 774702708455473176) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874766045320) (lf 7822284274044454305838) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040911047) (lf 1098975073886830640) (lf 16040911047) (lf 16040911047))) (node (node (lf 83418980840614172431630340) (lf 3449251) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 105562780581952) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610195) (lf 9298167929425630068808) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248919785) (lf 7969930297422576746566) (lf 17248919785) (lf 17248919785))) (node (node (lf 101715094462613) (lf 954846689523949592) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107875993) (lf 8265042148516679974936) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510288969) (lf 8560262102494514708488) (lf 6510288969) (lf 6510288969)) (lf 13872483031964266987576))) (node (node (node (lf 9597689991) (lf 3309863) (lf 9597689991) (lf 9597689991)) (node (lf 128105521225897) (lf 900825483422752832) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926681115941660810297348) (lf 918828893258481708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1153022670682914852) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13758734477) (lf 3375445) (lf 13758734477) (lf 13758734477)) (node (lf 8781442908838841073806) (lf 105562780467230) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827885064449117683724) (lf 7822284277342989189172) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 891813885987291192) (lf 7449976939) (lf 7449976939))) (node (node (lf 17044108140563) (lf 9664225310) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424759972) (lf 123154966773838) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510599237781) (lf 82471627030550) (lf 121510599237781) (lf 121510599237781)) (node (lf 111830139851395719213236274) (lf 1153052359779008582) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 221195) (lf 112155286855710) (lf 221195) (lf 221195)) (node (lf 417835) (lf 116559507521566) (lf 417835) (lf 417835)) (node (lf 1008925627905540248) (lf 8560262104693537964044) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1153060609204125884)))) (node (node (node (node (lf 548883) (lf 3162371) (lf 548883) (lf 548883)) (node (lf 1466531) (lf 107215269986368) (lf 1466531) (lf 1466531)) (node (lf 1581245) (lf 1135002771930857502) (lf 1581245) (lf 1581245)) (node (lf 6510321749) (lf 8560262105793049591822) (lf 6510321749) (lf 6510321749))) (node (node (lf 110510650499207) (lf 3359031) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403964965) (lf 918844280247222339) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259987013) (lf 7084333445201925619756) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 1153055656032239652) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697059469) (lf 3473761) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751766697) (lf 918828891647868972) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535523156041) (lf 8265096208204882935862) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906676941) (lf 9076770962947600744504) (lf 15906676941) (lf 15906676941))) (node (node (lf 118209782145159) (lf 112163273441356) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669479) (lf 1134990677302820888) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 6789077433839769534472) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513849524) (lf 9076897090125446414440) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 7158066364012550996100) (lf 3391755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 900814494413422636) (lf 1368103) (lf 1368103)) (node (lf 1581247) (lf 1135007169977434142) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 9002983966861419020308) (lf 1826911) (lf 1826911))) (node (node (lf 7379454317793767399558) (lf 3473729) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739076749) (lf 963886881576763476) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874249) (lf 8265042159511796252716) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 9003074048749571244070) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 918833289694380084) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1008911876090347584) (lf 5839167571) (lf 5839167571)) (node (lf 1958063) (lf 1071971067906097220) (lf 1958063) (lf 1958063))) (node (node (lf 48929945346057) (lf 107213659242520) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558553) (lf 7084369463003828371480) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401685) (lf 1044909887320522760) (lf 5973401685) (lf 5973401685)) (lf 7986913385))) (node (node (node (lf 11074183301) (lf 3473695) (lf 11074183301) (lf 11074183301)) (node (lf 92919941079177) (lf 954862082686738484) (lf 92919941079177) (lf 92919941079177)) (node (lf 565315) (lf 1135019264605519902) (lf 565315) (lf 565315)) (node (lf 141302345474265) (lf 7969885235038023893014) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 95117487743115) (lf 3375437) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524510375) (lf 900803498022076440) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980235) (lf 8265042160611307880494) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 8560181059691454447664) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235091) (lf 3375485) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740181) (lf 1135012668878323776) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610181) (lf 8265105227498765598796) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248919729) (lf 9002947965552190685254) (lf 17248919729) (lf 17248919729))) (node (node (lf 119309428007063) (lf 1008913529116033048) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288604825) (lf 7896161310237346398232) (lf 106115288604825) (lf 106115288604825)) (node (lf 119311441764553) (lf 9003074032256896827400) (lf 119311441764553) (lf 119311441764553)) (lf 1007731))) (node (node (node (lf 10134610055) (lf 3457325) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034123428) (lf 918839882200670272) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 43435608825863) (lf 954862088324022324) (lf 43435608825863) (lf 43435608825863)) (node (lf 1876131) (lf 1044925280483311652) (lf 1876131) (lf 1876131))) (node (node (lf 43432789794827) (lf 3539285) (lf 43432789794827) (lf 43432789794827)) (node (lf 35737416622125) (lf 116557896908830) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082829) (lf 7822320306140008218676) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 1062950674377506872) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447000599) (lf 94568939913260) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 1135023663994601556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 990910679573217428) (lf 1098975074356985904) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16577880275) (lf 8781623070961850581072) (lf 16577880275) (lf 16577880275))) (node (node (lf 14765162636) (lf 116553870237726) (lf 14765162636) (lf 14765162636)) (node (lf 1564861) (lf 864785690750451742) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 6789077437138304417806) (lf 761931) (lf 761931)) (lf 17249001695)))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 1204357) (lf 1204357)) (node (lf 10773348927599370608674) (lf 11275624526) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16980091061) (lf 98961281417246) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 1153052356020912142) (lf 8389369941) (lf 8389369941))) (node (node (lf 92918464454789) (lf 3522871) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403915789) (lf 1008916280780783688) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 7822230229749414133804) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 9002839861568947552294) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697043081) (lf 3162467) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953460909) (lf 1008900884195442732) (lf 12953460909) (lf 12953460909)) (node (lf 1513262256791076936) (lf 900825483825446976) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 15906480301) (lf 9003074058645175894072) (lf 15906480301) (lf 15906480301))) (node (node (lf 7896026202252887867526) (lf 117657408553027) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 1008898685709058072) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 7305703361494888349704) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 1153055660998295662) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 3293453) (lf 4630585349) (lf 4630585349)) (node (lf 100617059377319) (lf 1008900885470511148) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581121) (lf 954868679756480542) (lf 1581121) (lf 1581121)) (node (lf 6376054863) (lf 6789194535126662774806) (lf 6376054863) (lf 6376054863))) (node (node (lf 80396297311661228071944203) (lf 3178821) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8707709976289488486540) (lf 1135023662652096579) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502125705) (lf 8265105209906579554348) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798663) (lf 7969822198936891752496) (lf 7986798663) (lf 7986798663))) (node (node (lf 945853788350218387) (lf 3342703) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8929043885775664726162) (lf 1135006071808557108) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 9298113881832055013440) (lf 14430150867) (lf 14430150867)) (node (lf 16040960209) (lf 1062968266563715140) (lf 16040960209) (lf 16040960209))) (node (node (lf 31337759285257) (lf 810731500307120152) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 7527136356769936703512) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348761) (lf 7969885227341442498568) (lf 53332287348761) (lf 53332287348761)) (lf 7986815033))) (node (node (node (lf 2617319431) (lf 3195173) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289447) (lf 1135006070465912884) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630403) (lf 138546787237918) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942040) (lf 1153040261929697302) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9731940485) (lf 3490125) (lf 9731940485) (lf 9731940485)) (node (lf 131403519221927) (lf 963853892805378072) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162635) (lf 8265105211006091182126) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638257865) (lf 9076734929752535203888) (lf 15638257865) (lf 15638257865))) (node (node (lf 12147957909) (lf 3473789) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447573) (lf 963880281084444744) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632900) (lf 1135030259721961550) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15638077617) (lf 8781623065464292442182) (lf 15638077617) (lf 15638077617))) (node (node (lf 119309428007049) (lf 94562496643102) (lf 119309428007049) (lf 119309428007049)) (node (lf 833265998702641304) (lf 94569274638366) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441666201) (lf 7674674273965792755724) (lf 119311441666201) (lf 119311441666201)) (lf 14020088513050675216444))) (node (node (node (lf 13355901063) (lf 3457327) (lf 13355901063) (lf 13355901063)) (node (lf 8560118009301034107016) (lf 954868679756505152) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 98531217821732469624815622) (lf 900825489865244736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 8560181053094384680996) (lf 1892515) (lf 1892515))) (node (node (lf 9961593105863866925062) (lf 3473751) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1369129474381430828) (lf 94569275457580) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 990906280989769868) (lf 8265096207105371308084) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1941613) (lf 7969885253729721565240) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 98966986424372) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508503) (lf 92369177526296) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269854716052) (lf 108859906113604) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7852679253) (lf 9003074071839315427408) (lf 7852679253) (lf 7852679253))) (node (node (lf 2080563215) (lf 123156241842206) (lf 2080563215) (lf 2080563215)) (node (lf 1564843) (lf 954857684640038942) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 1153018271159943182) (lf 680011) (lf 680011)) (lf 140753998954686)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 138549740724348) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592311) (lf 1135006070465789982) (lf 4362592311) (lf 4362592311)) (node (lf 16980386013) (lf 9002803822876323872788) (lf 16980386013) (lf 16980386013))) (node (node (lf 92919001391241) (lf 3440955) (lf 92919001391241) (lf 92919001391241)) (node (lf 90673421238057828838834188) (lf 1008918473160097859) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933703852101) (lf 8264961094718503436332) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 1044926379994939430) (lf 16443613413) (lf 16443613413))) (node (node (lf 936828446616682632) (lf 3178857) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953460881) (lf 95667175931950) (lf 12953460881) (lf 12953460881)) (node (lf 15101206733) (lf 9298059838636526469184) (lf 15101206733) (lf 15101206733)) (node (lf 61029808201775) (lf 936857579513495620) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1677910037) (lf 123158389719136) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 7084333434206809341976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 7674674271766769500168) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7986667575))) (node (node (node (lf 2483200005) (lf 3277077) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360903) (lf 864786790463569966) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197744825) (lf 918844280247222302) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843423) (lf 7305739397988488773654) (lf 1843423) (lf 1843423))) (node (node (lf 11476787339) (lf 3342661) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 1135030259721961539) (lf 26941189349415) (lf 26941189349415)) (node (lf 972891882211819656) (lf 8264961095818015064110) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16577798375) (lf 936845484885573680) (lf 16577798375) (lf 16577798375))) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 1008906381753581622) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 8265060189303468556360) (lf 14430134419) (lf 14430134419)) (node (lf 16040927409) (lf 140751984590916) (lf 16040927409) (lf 16040927409))) (node (node (lf 5973155865) (lf 864774695835664408) (lf 5973155865) (lf 5973155865)) (node (lf 101717107974313) (lf 8265006119719660945432) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510288981) (lf 7969930263337716285448) (lf 6510288981) (lf 6510288981)) (lf 7852466233))) (node (node (node (lf 4764852231) (lf 3162407) (lf 4764852231) (lf 4764852231)) (node (lf 97318121808009) (lf 1008906378532118582) (lf 97318121808009) (lf 97318121808009)) (node (lf 42336097181701) (lf 1008923970718318622) (lf 42336097181701) (lf 42336097181701)) (node (lf 876645) (lf 7674638258362913259556) (lf 876645) (lf 876645))) (node (node (lf 13758505101) (lf 3440975) (lf 13758505101) (lf 13758505101)) (node (lf 105015105872015) (lf 94567664025630) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162573) (lf 8264961099116549947444) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108474212521) (lf 9003056039848619868208) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14295408773) (lf 89620399390744) (lf 14295408773) (lf 14295408773)) (node (lf 134702591025301) (lf 1008918476381487180) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400518164) (lf 1098953083653939208) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1071986469257216176) (lf 9003056051943247773766) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 972878684850667656) (lf 105557613084702) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499739) (lf 105564391079966) (lf 499739) (lf 499739)) (node (lf 123709622395033) (lf 1044912086343778316) (lf 123709622395033) (lf 123709622395033)) (lf 141304224719069))) (node (node (node (lf 1188963496369373188) (lf 3309873) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11745468587) (lf 963877535526600768) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789314) (lf 1135012670488936512) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990851) (lf 8707800041680603316260) (lf 1990851) (lf 1990851))) (node (node (lf 783705509597364358) (lf 3440987) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524526737) (lf 112161461502028) (lf 97318524526737) (lf 97318524526737)) (node (lf 44535523139655) (lf 7527136373262611120182) (lf 44535523139655) (lf 44535523139655)) (node (lf 59930162339885) (lf 1153030368606601272) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 84023517546408279848181766) (lf 105564056191040) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730989123407855638) (lf 819738698689265688) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 140750776483867) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329169461) (lf 9003056061838852423768) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6510092319) (lf 138546787147806) (lf 6510092319) (lf 6510092319)) (node (lf 4362575925) (lf 810743593928343582) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 972855590743736334) (lf 1827037) (lf 1827037)) (lf 17249050849))))) (node (node (node (node (node (lf 155653) (lf 17249050849) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 107214062026798) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 95662746484766) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 8560181040999756775438) (lf 1728715) (lf 1728715))) (node (node (lf 1188989885655097348) (lf 3473717) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8633859947400709554314) (lf 1135012670153392192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 1008922876038611028) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 8560262117887677497380) (lf 7852597349) (lf 7852597349))) (node (node (lf 95667109314694) (lf 3375457) (lf 95667109314694) (lf 95667109314694)) (node (lf 106114751783057) (lf 783720902826508332) (lf 106114751783057) (lf 106114751783057)) (node (lf 100948774286038799349235726) (lf 8265042165009354391606) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726061) (lf 8707836081472738623544) (lf 15906726061) (lf 15906726061))) (node (node (lf 118207768879239) (lf 109964250185800) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669491) (lf 954846689523646488) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151126) (lf 9002650693891923230728) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664330421) (lf 1153052360986968152) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1597579) (lf 3260681) (lf 1597579) (lf 1597579)) (node (lf 8412490009117514285188) (lf 864785697394393132) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228243487) (lf 954863182198259742) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 1044916484390289428) (lf 16980353229) (lf 16980353229))) (node (node (lf 7379382255801213173892) (lf 3375425) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125901) (lf 123158389325902) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259970569) (lf 7896071249239915102252) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 1153030367398641702) (lf 7449944167) (lf 7449944167))) (node (node (lf 1543675923) (lf 3195245) (lf 1543675923) (lf 1543675923)) (node (lf 7717953587) (lf 819754097892048948) (lf 7717953587) (lf 7717953587)) (node (lf 15101206673) (lf 9298077853035035983936) (lf 15101206673) (lf 15101206673)) (node (lf 16040943791) (lf 972891874627551300) (lf 16040943791) (lf 16040943791))) (node (node (lf 3825410071) (lf 83567380250648) (lf 3825410071) (lf 3825410071)) (node (lf 35737953558581) (lf 7527082313574408159256) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 891787497708224520) (lf 1777753) (lf 1777753)) (lf 16577781943))) (node (node (node (lf 11074084997) (lf 3359007) (lf 11074084997) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 878307492533633076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231151792) (lf 954875276826345502) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 12986944728738600517712) (lf 972859988790247446) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42334217674757) (lf 3293511) (lf 42334217674757) (lf 42334217674757)) (node (lf 91276186993368266130636814) (lf 783709907710230552) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663051) (lf 7896071250339426730030) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 140749300072496) (lf 16040911015) (lf 16040911015))) (node (node (lf 10182981059645284720644) (lf 3539321) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93091568025196665124454420) (lf 954868683783176256) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972369429) (lf 1008918473160114252) (lf 48933972369429) (lf 48933972369429)) (node (lf 15906709713) (lf 8560226107782356140102) (lf 15906709713) (lf 15906709713))) (node (node (lf 119307280507029) (lf 963853888912908312) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288703145) (lf 7822338305145354944536) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510288921) (lf 9002983960264349253640) (lf 6510288921) (lf 6510288921)) (lf 1693418338057388088))) (node (node (node (lf 10134560903) (lf 3326247) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289417) (lf 900827140743299136) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681115943859833552900) (lf 1008900885806055468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 891802890871013412) (lf 1892581) (lf 1892581))) (node (node (lf 7527046280383705464964) (lf 3391829) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 109960827043870) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 7896071253637961613364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 936849882932084792) (lf 16040960235) (lf 16040960235))) (node (node (lf 17044108140551) (lf 13087408158) (lf 17044108140551) (lf 17044108140551)) (node (lf 9002857885867424759956) (lf 138548129792078) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771093) (lf 140747555692566) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577896691) (lf 1153055658313941062) (lf 16577896691) (lf 16577896691))) (node (node (lf 12684796045) (lf 112163272884254) (lf 12684796045) (lf 12684796045)) (node (lf 1007667) (lf 123156577386526) (lf 1007667) (lf 1007667)) (node (lf 1008925627771322520) (lf 8707836057283482812428) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 1153060608667254972)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 109962438402120) (lf 1351717) (lf 1351717)) (node (lf 16980123837) (lf 864790088797028382) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 9002983963562884136974) (lf 6510321741) (lf 6510321741))) (node (node (lf 92919001325703) (lf 3408183) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055082509) (lf 1008916274136809507) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 8264925065921484406828) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 7674638259462424887334) (lf 7315693605) (lf 7315693605))) (node (node (lf 97316511015049) (lf 3490145) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318390276241) (lf 94567664304172) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750412365) (lf 8265105215404137693238) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676909) (lf 1153040264211398712) (lf 15906676909) (lf 15906676909))) (node (node (lf 819738705199775878) (lf 9664315459) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802102669463) (lf 864783497632940056) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 8781325793804024987656) (lf 135804250415303) (lf 135804250415303)) (node (lf 1103514964915290292) (lf 1153055660595642472) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 954857684640227372) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819292335) (lf 900825483422728222) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 9003074038853966594068) (lf 6510338135) (lf 6510338135))) (node (node (lf 7379454317793767399556) (lf 3506497) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 6936768500368374268044) (lf 1008922871206674499) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745161) (lf 8265060173910305767468) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986864231) (lf 1153052357631524902) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013707411) (lf 3244399) (lf 12013707411) (lf 12013707411)) (node (lf 16308936883) (lf 954862086713409588) (lf 16308936883) (lf 16308936883)) (node (lf 7718215763) (lf 1135012667535769664) (lf 7718215763) (lf 7718215763)) (node (lf 16040911023) (lf 1098992666072973380) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677893641) (lf 774708756306296856) (lf 1677893641) (lf 1677893641)) (node (lf 4362543159) (lf 7379517368183718068248) (lf 4362543159) (lf 4362543159)) (node (lf 48934106603545) (lf 1098953083654275080) (lf 48934106603545) (lf 48934106603545)) (lf 7986913369))) (node (node (node (lf 1105927) (lf 3522847) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 1008905279020490804) (lf 128104447402149) (lf 128104447402149)) (node (lf 581699) (lf 116553870327838) (lf 581699) (lf 581699)) (node (lf 141302345474257) (lf 8560181045397803286550) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 112709673787531) (lf 3391821) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318524510351) (lf 918817896531591192) (lf 97318524510351) (lf 97318524510351)) (node (lf 1053954476615417994) (lf 8265060175009817395246) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1908841) (lf 1153030368069730352) (lf 1908841) (lf 1908841))) (node (node (lf 12147925139) (lf 3391869) (lf 12147925139) (lf 12147925139)) (node (lf 134702591025331) (lf 918844284810657864) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972254741) (lf 9298167931624653324364) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906513073) (lf 1153035867104346182) (lf 15906513073) (lf 15906513073))) (node (node (lf 101715094446217) (lf 1134990677303123992) (lf 101715094446217) (lf 101715094446217)) (node (lf 7084382990303170461848) (lf 8265096191712208519192) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 119311441764505) (lf 1153055654153191432) (lf 119311441764505) (lf 119311441764505)) (lf 2072701))) (node (node (node (lf 11208351879) (lf 3506477) (lf 11208351879) (lf 11208351879)) (node (lf 8560081976655523119240) (lf 918841539252813888) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 56630687948871) (lf 1008905283852566580) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925351) (lf 140748494766116) (lf 1925351) (lf 1925351))) (node (node (lf 43433863667727) (lf 3359063) (lf 43433863667727) (lf 43433863667727)) (node (lf 1369129474381430828) (lf 117657408552990) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130305886871693) (lf 8265042163909842763828) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 1098979471933341752) (lf 16040943787) (lf 16040943787))) (node (node (lf 47832446984211) (lf 94567664214060) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 1008923973939626070) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 1098979471933243419) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880243) (lf 9002983999846767853648) (lf 16577880243) (lf 16577880243))) (node (node (lf 14765490324) (lf 116561319460894) (lf 14765490324) (lf 14765490324)) (node (lf 1548467) (lf 900814488306286622) (lf 1548467) (lf 1548467)) (node (lf 761883) (lf 7674584203072756809742) (lf 761883) (lf 761883)) (lf 17249001663)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 123156577935456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1548461) (lf 954862082686615582) (lf 1548461) (lf 1548461)) (node (lf 8389369933) (lf 1153055654555844622) (lf 8389369933) (lf 8389369933))) (node (node (lf 110510650499205) (lf 3277113) (lf 110510650499205) (lf 110510650499205)) (node (lf 90671650296583557193433100) (lf 954875276826345539) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745223) (lf 8264952087519248678956) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906709733) (lf 891803990382641190) (lf 15906709733) (lf 15906709733))) (node (node (lf 114910844559501) (lf 3195235) (lf 114910844559501) (lf 114910844559501)) (node (lf 11879686289) (lf 810743600102408238) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 7822320312737077985344) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298226494919463764140) (lf 9003083065844430651448) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 963870386017198214) (lf 123154966773795) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135801968320663) (lf 7084324427007554584600) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 7674638242969750470664) (lf 135804653068487) (lf 135804653068487)) (lf 7986896951))) (node (node (node (lf 1409392645) (lf 3244303) (lf 1409392645) (lf 1409392645)) (node (lf 96218610196615) (lf 1008900880973979692) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362592305) (lf 963875879145439262) (lf 4362592305) (lf 4362592305)) (node (lf 6376054815) (lf 7305703369191469744150) (lf 6376054815) (lf 6376054815))) (node (node (lf 9597722763) (lf 3195205) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 1008923970718318659) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 9298167914032467279916) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 9002839867066505691184) (lf 7986798631) (lf 7986798631))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 864791193677463606) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 8265105220901695832128) (lf 16309199059) (lf 16309199059)) (node (lf 16040960177) (lf 1071975465952673860) (lf 16040960177) (lf 16040960177))) (node (node (lf 48929945329673) (lf 819738699561877528) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362543129) (lf 864774696573861912) (lf 4362543129) (lf 4362543129)) (node (lf 5973401673) (lf 8560181037701221892104) (lf 5973401673) (lf 5973401673)) (lf 7986683961))) (node (node (node (lf 4764803079) (lf 3227941) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335497) (lf 864791188510081078) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663171) (lf 963886874261880862) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942032) (lf 1153055655092715542) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 95117487743109) (lf 3539277) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015240155279) (lf 1008889889079164952) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551710789) (lf 9298167915131978907694) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257833) (lf 8560262124484747264048) (lf 15638257833) (lf 15638257833))) (node (node (lf 14295441557) (lf 3506557) (lf 14295441557) (lf 14295441557)) (node (lf 134702859493557) (lf 1008916277358231624) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762089264516544363790356) (lf 8265105231896812109908) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248690353) (lf 9002983994349209714758) (lf 17248690353) (lf 17248690353))) (node (node (lf 828746454143238280) (lf 95668450738206) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495894168) (lf 95668786282526) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 123709622493385) (lf 1153022669072302092) (lf 123709622493385) (lf 123709622493385)) (lf 14020088513050138345532))) (node (node (node (lf 13356032135) (lf 3178801) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 954870336271843392) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768159698950) (lf 918839888374759488) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990891) (lf 1153030367264423972) (lf 1990891) (lf 1990891))) (node (node (lf 9961593105864873598982) (lf 3490135) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 167130062790702) (lf 95668787085358) (lf 167130062790702) (lf 167130062790702)) (node (lf 1062963875027697804) (lf 8265105214304626065460) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 68726792478797) (lf 8560181064089500958776) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 84022336846697872777953286) (lf 98965710725172) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633159703) (lf 774702701744472088) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 118753161936923) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 1153055658985029712) (lf 8389566549) (lf 8389566549))) (node (node (lf 86441664369572064459407374) (lf 123151745310750) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466539) (lf 963864884028997662) (lf 1466539) (lf 1466539)) (node (lf 1007699) (lf 7969822180245194080270) (lf 1007699) (lf 1007699)) (lf 140753462083774)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 99517145063557) (lf 878297596391964716) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592303) (lf 864791188308672542) (lf 4362592303) (lf 4362592303)) (node (lf 1843421) (lf 7969822183543728963604) (lf 1843421) (lf 1843421))) (node (node (lf 110511187435657) (lf 3473723) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307602444) (lf 1008918479804039244) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 7379562415175108132908) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 140748628983846) (lf 15906676901) (lf 15906676901))) (node (node (lf 936845489248256140) (lf 3211625) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 7084346957107568115856) (lf 954858788178526254) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 123709085556881) (lf 918839882334961728) (lf 123709085556881) (lf 123709085556881)) (node (lf 1648378493627318350) (lf 972886377069330500) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 13745439023113) (lf 138549405024380) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 8264925054926368129048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 7969822176946659196936) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577880279))) (node (node (node (lf 4630683653) (lf 3162391) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 107214061289518) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197728441) (lf 109956397858846) (lf 141300197728441) (lf 141300197728441)) (node (lf 1827031) (lf 7969822184643240591382) (lf 1827031) (lf 1827031))) (node (node (lf 13624270987) (lf 3162439) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 1135030264486920288) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044949476249747592) (lf 7379562416274619760686) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257863) (lf 972874282441408560) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801122309) (lf 3375481) (lf 46732801122309) (lf 46732801122309)) (node (lf 64325255864357) (lf 1135007171320184886) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929188018558074372242) (lf 1008916274136858696) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248936145) (lf 140753058463812) (lf 17248936145) (lf 17248936145))) (node (node (lf 48932092846089) (lf 878307490654584856) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107974297) (lf 9298023787849274884120) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332377) (lf 8560226073697495678984) (lf 53332287332377) (lf 53332287332377)) (lf 7047159865))) (node (node (node (lf 2617434119) (lf 3211559) (lf 2617434119) (lf 2617434119)) (node (lf 101716168319113) (lf 1008913531129298998) (lf 101716168319113) (lf 101716168319113)) (node (lf 55531042086981) (lf 1135024762163740702) (lf 55531042086981) (lf 55531042086981)) (node (lf 827459) (lf 9002803831672416895012) (lf 827459) (lf 827459))) (node (node (lf 112711552868493) (lf 3457359) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384938639) (lf 95667175669790) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 7379562419573154644020) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638012073) (lf 9003074054247129382960) (lf 15638012073) (lf 15638012073))) (node (node (lf 14295670933) (lf 83572547936280) (lf 14295670933) (lf 14295670933)) (node (lf 134702859460757) (lf 1135019265948090444) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771155) (lf 1098955282677194764) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153052362329948336) (lf 1153049061244076102) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 972878684850651272) (lf 107215269134366) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1007677) (lf 109962437656606) (lf 1007677) (lf 1007677)) (node (lf 1008925627905638600) (lf 7969885229540465754124) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 141304224719037))) (node (node (node (lf 9740205143286557491204) (lf 3326257) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11611234443) (lf 1008911876090232867) (lf 11611234443) (lf 11611234443)) (node (lf 963880284776317062) (lf 963880282695057480) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990819) (lf 8781587017975575740452) (lf 1990819) (lf 1990819))) (node (node (lf 79174434898054) (lf 3473755) (lf 79174434898054) (lf 79174434898054)) (node (lf 11879702701) (lf 116559508013140) (lf 11879702701) (lf 11879702701)) (node (lf 61028331806791) (lf 864791189248278582) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792233005) (lf 7969930289725995352120) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84023517546408279781031942) (lf 105562780491840) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93696104703966975552176150) (lf 864774695634059288) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 47834326425623) (lf 1098992666543030352) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664576213) (lf 9076843038133824847960) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6510092313) (lf 138551552344094) (lf 6510092313) (lf 6510092313)) (node (lf 4362575917) (lf 819750793317302302) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 1044913185855406094) (lf 1810643) (lf 1810643)) (lf 17249050817))))) (node (node (node (node (node (lf 155659) (lf 17249050817) (lf 155659) (lf 155659)) (node (lf 1368227) (lf 98967322124340) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 954858784151683102) (lf 12953559221) (lf 12953559221)) (node (lf 122060556353738) (lf 1153030365788028942) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 84122371432583) (lf 3506485) (lf 84122371432583) (lf 84122371432583)) (node (lf 1417261) (lf 1135012667535679552) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 1008923975550238806) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 1153040262869221412) (lf 7047258181) (lf 7047258181))) (node (node (lf 79724190736521) (lf 3408225) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953460911) (lf 810742500590780460) (lf 12953460911) (lf 12953460911)) (node (lf 100949364644900102929465358) (lf 8265060179407863906358) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 8781623057767711047736) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782161559) (lf 112161125957708) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091735) (lf 963853888912605208) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215052822) (lf 6789068426640514777096) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513980628) (lf 9076897081329353392216) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1335443) (lf 3293449) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 864785690951942188) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575607) (lf 963870381587218462) (lf 12953575607) (lf 12953575607)) (node (lf 1810637) (lf 7674737328758622568468) (lf 1810637) (lf 1810637))) (node (node (lf 7379454313395251101828) (lf 3408193) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304007577741) (lf 138546787237955) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333810761) (lf 8265006130714777223212) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986815079) (lf 8560262118987189125158) (lf 7986815079) (lf 7986815079))) (node (node (lf 3422740499) (lf 3244397) (lf 3422740499) (lf 3422740499)) (node (lf 7717969971) (lf 864790094165835828) (lf 7717969971) (lf 7717969971)) (node (lf 1008921229187940496) (lf 954868679756595264) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1958119) (lf 1044949469739221060) (lf 1958119) (lf 1958119))) (node (node (lf 5972893719) (lf 107212584501272) (lf 5972893719) (lf 5972893719)) (node (lf 31339772813337) (lf 7822230218754297856024) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348821) (lf 936823494653018120) (lf 53332287348821) (lf 53332287348821)) (lf 16577650871))) (node (node (node (lf 10000375941) (lf 3408159) (lf 10000375941) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 900818886352986164) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1153027620231119024) (lf 963882476215304222) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025179345) (lf 1044917583901917206) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1206988890263601156) (lf 3342663) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 91277957943850287122169870) (lf 819738704729260056) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302231115) (lf 8265006131814288850990) (lf 5302231115) (lf 5302231115)) (node (lf 16577781959) (lf 7674737344151785357360) (lf 16577781959) (lf 16577781959))) (node (node (lf 10268876947) (lf 3187075) (lf 10268876947) (lf 10268876947)) (node (lf 93091568025198314593222676) (lf 963875883037933632) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 46734814781461) (lf 8265096220299510841420) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906709681) (lf 8707800060372300988486) (lf 15906709681) (lf 15906709681))) (node (node (lf 101715094462601) (lf 1008895936929988632) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 8265060162915189489688) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973286937) (lf 1153040260990173192) (lf 5973286937) (lf 5973286937)) (lf 1693417238545760312))) (node (node (node (lf 11208302727) (lf 3391789) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 918839882200645667) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 819750800967778350) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 936838887815807012) (lf 1990885) (lf 1990885))) (node (node (lf 1171471) (lf 3424597) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 112159850332190) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939107644646129676) (lf 8265006135112823734324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726091) (lf 972878680487919672) (lf 15906726091) (lf 15906726091))) (node (node (lf 30238650343447) (lf 11275624592) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002839869819446395028) (lf 963886878154211412) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206549) (lf 936838887815544859) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662547) (lf 8560262142076933308496) (lf 16443662547) (lf 16443662547))) (node (node (lf 14832279693) (lf 5235040286) (lf 14832279693) (lf 14832279693)) (node (lf 352283) (lf 138549740404766) (lf 352283) (lf 352283)) (node (lf 778333) (lf 9002983962463372509196) (lf 778333) (lf 778333)) (lf 1139544861982818492)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 29140078338053) (lf 109964250382408) (lf 29140078338053) (lf 29140078338053)) (node (lf 12685058221) (lf 900818886352863262) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 9003074035555431710734) (lf 8389402717) (lf 8389402717))) (node (node (lf 110511187370119) (lf 3424567) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416805) (lf 1008916278633300040) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933703852103) (lf 7084360466799689891884) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564549) (lf 9002803832771928522790) (lf 7852564549) (lf 7852564549))) (node (node (lf 114908697059465) (lf 3514795) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879686313) (lf 954857688666898476) (lf 11879686313) (lf 11879686313)) (node (lf 53331750412361) (lf 9298167919530025418806) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484301) (lf 9003056044246666379320) (lf 16980484301) (lf 16980484301))) (node (node (lf 963853893275631750) (lf 13087408206) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135801968418983) (lf 900812294651969560) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441649815) (lf 7674584199774221926408) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298262528114529304756) (lf 9003083094431732973676) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1409359877) (lf 3195149) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 963864889196724268) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1564855) (lf 918839882200645662) (lf 1564855) (lf 1564855)) (node (lf 6510338127) (lf 1153055654958497812) (lf 6510338127) (lf 6510338127))) (node (node (lf 1138699) (lf 3522881) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 1008922877850550356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99135164195684672269221896) (lf 1008900880974069804) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927751) (lf 1153055656166457382) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 963869285968166964) (lf 12282388627) (lf 12282388627)) (node (lf 5704933395) (lf 7896161332227578953792) (lf 5704933395) (lf 5704933395)) (node (lf 16040960233) (lf 140751447654468) (lf 16040960233) (lf 16040960233))) (node (node (lf 3825410069) (lf 878296495538143256) (lf 3825410069) (lf 3825410069)) (node (lf 3825655833) (lf 8264961083723387158552) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348809) (lf 140746615717896) (lf 53332287348809) (lf 53332287348809)) (lf 7986913337))) (node (node (node (lf 1006706695) (lf 3244321) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222823) (lf 1008913530995081268) (lf 101716705222823) (lf 101716705222823)) (node (lf 614467) (lf 117653516173342) (lf 614467) (lf 614467)) (node (lf 9445746397716005191888) (lf 9002983967960930648086) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11610988683) (lf 3440973) (lf 11610988683) (lf 11610988683)) (node (lf 105015240155303) (lf 83572548026392) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679437) (lf 1008901980485697582) (lf 1679437) (lf 1679437)) (node (lf 7047258185) (lf 7969930285327948841008) (lf 7047258185) (lf 7047258185))) (node (node (lf 14295408787) (lf 3416479) (lf 14295408787) (lf 14295408787)) (node (lf 99517816152213) (lf 109960827093064) (lf 99517816152213) (lf 99517816152213)) (node (lf 51132995510293) (lf 1008922871206674510) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248886993) (lf 8560262136579375169606) (lf 17248886993) (lf 17248886993))) (node (node (lf 119307280490633) (lf 11275624478) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495992488) (lf 8265105198911463276568) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123709622509769) (lf 7969669056758351577100) (lf 123709622509769) (lf 123709622509769)) (lf 14020088513050675347548))) (node (node (node (lf 13355835527) (lf 3522861) (lf 13355835527) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 105558351306816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 98530627489893313900199942) (lf 900819992307105846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990887) (lf 7674737337554715590692) (lf 1990887) (lf 1990887))) (node (node (lf 9961448981879698046982) (lf 3408215) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1369129474381430828) (lf 123154966773790) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130306155323533) (lf 8265060178308352278580) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 140749836943416) (lf 15772246187) (lf 15772246187))) (node (node (lf 30238650327047) (lf 95668451541038) (lf 30238650327047) (lf 30238650327047)) (node (lf 31339772698647) (lf 1135024763506229334) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098997070630109332) (lf 140749836845083) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1108019665060905138) (lf 1153040265822011472) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 14765490316) (lf 117653516083230) (lf 14765490316) (lf 14765490316)) (node (lf 1548459) (lf 918828887084204062) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 1153012773601722382) (lf 778323) (lf 778323)) (lf 140753999085790)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 10773348927598900822020) (lf 123156577386563) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980091053) (lf 963869282075574302) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 7674584206371291693076) (lf 15101305045) (lf 15101305045))) (node (node (lf 92919001325701) (lf 3359035) (lf 92919001325701) (lf 92919001325701)) (node (lf 90673421238059478307651620) (lf 963882476215304259) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166964745) (lf 9297969755648862617644) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 936839987327434790) (lf 16443580645) (lf 16443580645))) (node (node (lf 114910844559497) (lf 3309923) (lf 114910844559497) (lf 114910844559497)) (node (lf 12953460905) (lf 864786795630952494) (lf 12953460905) (lf 12953460905)) (node (lf 14027432137) (lf 7896107289032050409536) (lf 14027432137) (lf 14027432137)) (node (lf 1957999) (lf 9076897063737167347768) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 123156242235488) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 8264916047727113371672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 7969786148149640167432) (lf 135804116066455) (lf 135804116066455)) (lf 7986798679))) (node (node (node (lf 2483134469) (lf 3326223) (lf 2483134469) (lf 2483134469)) (node (lf 127005338443943) (lf 1008913530458210348) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362543153) (lf 1008911876090232862) (lf 4362543153) (lf 4362543153)) (node (lf 6375989279) (lf 7674638250666331865110) (lf 6375989279) (lf 6375989279))) (node (node (lf 11476770955) (lf 3260741) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 1008923977362178134) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668906121) (lf 7084360467899201519662) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 1153022671488221232) (lf 6912794663) (lf 6912794663))) (node (node (lf 46730922074131) (lf 3424627) (lf 46730922074131) (lf 46730922074131)) (node (lf 29140480991253) (lf 900819990696493110) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 9298122889031309770816) (lf 14295916691) (lf 14295916691)) (node (lf 17248936169) (lf 1098997064119550020) (lf 17248936169) (lf 17248936169))) (node (node (lf 3825410057) (lf 864774695634100248) (lf 3825410057) (lf 3825410057)) (node (lf 11511056563710617616408) (lf 7822284261949826400280) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 5973401625) (lf 9002902895471056437256) (lf 5973401625) (lf 5973401625)) (lf 7852597337))) (node (node (node (lf 1543626759) (lf 3309861) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160359) (lf 918834384642531382) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728707) (lf 1008922871206674462) (lf 1728707) (lf 1728707)) (node (lf 1153045214564909264) (lf 1153056754604359702) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 112709673787525) (lf 3359055) (lf 112709673787525) (lf 112709673787525)) (node (lf 96218744414351) (lf 1134990678645768216) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 7084369478396991160372) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108608430249) (lf 9002983982254581809200) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117110136316053) (lf 3539325) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 1135017066924834888) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 9298167936022699835476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153052362330144976) (lf 1153040265150922822) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 972861642219094152) (lf 98960543219742) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 864792845361676440) (lf 98967321215006) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123709622493337) (lf 891789696731480076) (lf 123709622493337) (lf 123709622493337)) (lf 114852565098911132447113276))) (node (node (node (lf 7305658333200028598407) (lf 3211569) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154485291) (lf 963875879145439267) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 954868685393788992) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 7969930278730879074340) (lf 1925315) (lf 1925315))) (node (node (lf 96216999387275) (lf 3359067) (lf 96216999387275) (lf 96216999387275)) (node (lf 167130062790700) (lf 105564391735360) (lf 167130062790700) (lf 167130062790700)) (node (lf 8707854109071898132620) (lf 9298167918430513791028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792478765) (lf 8781541992974418231352) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 84023517438318590189256710) (lf 107214464483380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93694038668630720082395158) (lf 783709901133430808) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254343) (lf 118755510911044) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566517) (lf 8707908156658962727000) (lf 8389566517) (lf 8389566517))) (node (node (lf 4362330137) (lf 123158389325854) (lf 4362330137) (lf 4362330137)) (node (lf 104466222563498) (lf 1008900880973791262) (lf 104466222563498) (lf 104466222563498)) (node (lf 614427) (lf 9002839848374808018958) (lf 614427) (lf 614427)) (lf 135255903944894)))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 810742501865848876) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592287) (lf 900819985864507422) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 9002839851673342902292) (lf 14832804045) (lf 14832804045))) (node (node (lf 110512261177481) (lf 3506491) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390292621) (lf 1135019264605519939) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 7527136367765052981292) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 7674737338654227218470) (lf 16443547813) (lf 16443547813))) (node (node (lf 936845489248256136) (lf 3260777) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1466419) (lf 963865987433283630) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 7822338327135587500096) (lf 14027432081) (lf 14027432081)) (node (lf 1648378493627318318) (lf 1044943972181000260) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 31337759301653) (lf 138548129792067) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 6715425574329711493144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 8707691939896383438856) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577880247))) (node (node (node (lf 4630814725) (lf 3211543) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298439) (lf 1008901984982138926) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197695665) (lf 954873077803057182) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 8781478923887937257494) (lf 1843297) (lf 1843297))) (node (node (lf 909820592747806859) (lf 3211591) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 61026184060967) (lf 83572547633176) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044953874296258696) (lf 7527136368864564609070) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257831) (lf 1044931877553078320) (lf 15638257831) (lf 15638257831))) (node (node (lf 10182836929063844724740) (lf 3408249) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325255864341) (lf 900825488254632000) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 8265096218100487585864) (lf 1744981) (lf 1744981)) (node (lf 17248936113) (lf 140753326932036) (lf 17248936113) (lf 17248936113))) (node (node (lf 84628054252196339615170568) (lf 918817891968114712) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115288719529) (lf 7822320290746845429784) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973385289) (lf 9002947931467330224136) (lf 5973385289) (lf 5973385289)) (lf 1693418338862825528))) (node (node (node (lf 4764917767) (lf 3227943) (lf 4764917767) (lf 4764917767)) (node (lf 128104447385737) (lf 1135007169977540662) (lf 128104447385737) (lf 128104447385737)) (node (lf 46734412128261) (lf 1135030259721961502) (lf 46734412128261) (lf 46734412128261)) (node (lf 843843) (lf 7305739405685070168100) (lf 843843) (lf 843843))) (node (node (lf 11610988677) (lf 3178833) (lf 11610988677) (lf 11610988677)) (node (lf 7010555477762724118670) (lf 98965710602270) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 7527136372163099492404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1049465172316979368) (lf 1153052358302613552) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7822230218758660702340) (lf 107212585435160) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 116557896908878) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530389) (lf 792711607997562894) (lf 119311307530389) (lf 119311307530389)) (node (lf 1990771) (lf 9003074066341757288518) (lf 1990771) (lf 1990771))) (node (node (lf 253979) (lf 109962102112286) (lf 253979) (lf 253979)) (node (lf 516147) (lf 112161460944926) (lf 516147) (lf 516147)) (node (lf 1008925627905638552) (lf 8560181039900245147660) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 1153060609204256988))) (node (node (node (lf 1188989884648439812) (lf 3375413) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15772000427) (lf 1008911880586788928) (lf 15772000427) (lf 15772000427)) (node (lf 1035937878814244998) (lf 1008916278968844360) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8929278100447367282850) (lf 9002947946860493013028) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 783705509597364358) (lf 3490139) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 106114751783081) (lf 117659019640918) (lf 106114751783081) (lf 106114751783081)) (node (lf 44535523106831) (lf 7822284278442500816950) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429720636300764741676) (lf 8781587028970692018232) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 100615582834835) (lf 107215269789760) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407757334) (lf 900803493189894168) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 140751448006736) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 1153049062452035672) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 158333969612824) (lf 94569275613228) (lf 158333969612824) (lf 158333969612824)) (node (lf 8389140541) (lf 864786790262095902) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 1098956382189158414) (lf 1810635) (lf 1810635)) (lf 2105569))))))
set_option maxRecDepth 524288 in
private def p30469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x445615e822ca227015422681bd0f6a1eec0418e831d0239fc41488270d761d944518903118e218c8868e59221e0e54718857908e61abc888c7e91cf9443e22687a90fd215d473e86af08e5443622682030d6e08bc239836d0aea1ea2885ce6f1cee01547409103117a251c40f90dca2132314873822ca20f39f4882c7e91d05440e22686b30aee11ca880c2d3204902b60e98261015943fe4a3891b0da143f6101885b045a0ae408050fb86da0f5287cc6ab035643de0408829114643d649186d0a1e73f9c45f50f19146231a877c56521db0d6c0af50af840606941b78175215e08ba875c43f1d0543a63d486c109d1439e4818862a1cb06640e981cd1cee385c2bc8125218d438e24586d0a1c343343f48e808b13162c2c48606a09b413448d50df871a3a0286ec1b90105436e15f822c8b4319d43c3454b88961a3c2a584628b3f167c30085a0a1b301d480450d78a9a118a027c04f1bd94356225805f091615fc869d0c5215a05e2868c051219f05e40028080a19b0dd485e50cb8d0e399a864c7bd0f6e39841ad8e7ea18f11342398177215b42b44614bc1835615e45e050c58d6615fc23950c39206209a860c1c900ca02a21cfc6c700d212021cec39d07e20e7a85fc6970dbd00ee100803aa17b080c85850bb84060af411680ef10be42e649d8834a16f004c007818ca16b003c0c750b3840608b483b8080a1631aac02e822e88f7114c23d50af90c242b64978840a157099c25b80ac86d701bc23f436786d60fb41b348ed80ea23b22b6c1550c4615b2854c58d08f5325e1ff83fb07fa325a3c8c5fb032b10bc3f94191832a006c0c8478b8f22199c3c550a7900a1952852c95310d724d443550a38eee1de4699486f916221ba163c277058d42863b28788a13f2df45bc83a516f542762168396a13704ac0c750998ffe195a10ac201006e0a4c10a50978256057a84ac0b501f5424e3b2878ca1232004222508f864241661f49059129542360a79086a117081c844c6c90491196621584448caf19642fd865691430fa445888a0911f250c44750878c4607b2842c5350edd420e05a80fca103082413e802aa0d70154835437186e208ba7c3c42908813c5e22684709e173c5c3dc87b71e153c5e78b87bd1f0d41fe19483f68f5b1ebc3d68f02a0fb081c362867ea0f7080c0d1837500f641e611790778206207a83ac2550d8a019c1225073a0e62ccc3ba8b2ca0e71ddc3bc8b6a90a7214c838c949104121e649d8878a0df1b44116906d8206246a43ac94710e9237e82688dea0d71134238807f20d322f44a3881ea0cf09ec16f50658aa6418e4a888e79286239a830c1f315c9417e33f905d8ed6181a82dc44d0406216c45e822f0f3611ca82cc959112d415e20e8438a0ab25444a0c7c1102f205c4a0505387fe1f42828c60f0f9d413e2258460a09b251c45e504b840208523e8c7c90fa11f3e3e487cea0932b4c5638173157d411e3e484030fa141163b3860680770cec344803b042d410e05d80fa8f0b1e143f15041898e183427047818c7a1e9c3f9477d8f021df433f503f880a1bf43ea503b885618ec40187f30d82103430d87e50dca1122274c63b2075138e27185eb09d140f630585b90c8940ee401903988561fd281bcfe1109140d631287e488931f8c3f287650d3619fa223c44907d6111a056c0ad001e02aa819c021003603f2407c00d101e2032818c6eb09993f4605c84eb01c90be617c8fd09087250c421502f88621fda816c2070712095c123502b8d120852814c42f0fe1409e2b285dea04b081c35f82530489408e05d82d701f540863638765071a1ea280fc33107ed40761948398a03700840c750198256064a80bc903117140564a4885290b31d943d448158d7a4042167c81510b10b2e16782cb07ed3fb67f68462a027114c23e501188a611fa807c6c30d960b82804c4532011086e10d802aa01b1414805c81910954026365847ea00f081c124413182620632802c12b03193e6630e8f98a00710547cb500182b6053c0154fff84f60b927cbc6231f2d3ff630f856a9ff7114c2414ff988a63fde36584829feb081c36582489fe7102c2224ff18ff2200469c4831927620c27f7c40d0889050e41d814291af256446b4fed82863fae45b8fe9925e20ea493c93b124d22263b287869037206c4444fe7929222d2476c6cb048d23764ac88ec9033206446e4867929e219a7f2c94d120d3f8e36e84c291eb243c47a4fe1902e23c27efc8f5121e22427eec6271fb7102c0f740e38c4e038a7ecc6291faf10640f74fcf8eee100c3e942ff85fe3f3a7eac883128625427e9c27b05c13f4620484409f9f0f2c2204fcd878e3e7a7e5c20904160fda7e4c27b0565207640e888b06f53f1e20d8fa69f8b3ec421c4fc38432103c1564881929e22027e0c45508ae181a7dfc32106853ef63b2878a9f7716ac29585569f7314ac2c24fb786523ed613d840f07ed3ece3e483b10eee10e43e88fb1929a229a7d7cb7f181e3eb62088fab82a607b27d4c1ef03d610440af4fa786420dea7d2c3c303b53e8e4288103928e216a080c1010032040a457c81b115d21ce49a887290e325644384fa1825600aa4a6c94f129921164ac88449f3f101c2204f9d881e0aba489c6631236251c4894f9b87c20a62071c0e31f3310540f74f9782aa07b27cac0a103b9) (ReplayFast.packedGroup 6 0x396c21b8bb1204b102c22042f39cc239bc226816100be45441798e590d6e0dbc63184b71cee15e489c847298df2ca459f8329080e0d82631c6ef1cc2396c21b8c6f229a31ca179ce6f22a2017c43e8dd11cc2113410386bf048e0914733836d05e612dc73b85792296385c25b8e771cce37443dd87b51cfe3a0474186970eca44943a887431cb639ec27c829109ba318c13d82b085e7399c01c86bf040e091415c844d0dbe1a5473d84dd08c222e44598903128e21ec45e90251cb60a4421b82f2a2a3017c0b08e61089a09641328e591cb6080c35b836f045e219445188c708e615e473b84b722a22cdc8a68437167d454672d8e6101362eb48a68437176121f67378e6110fa396410180610d6e3a0c3a887371cb639f421b82bf05eb08b417a887590ea216a860d0c122a239dc74087bb0d7642fc73f51539002111a8a6c427072e0fb4220487d8082081c12c86bf048e21f471883951d02454425b914ca2a343048a6c7b51ced21f635f8259040e091415c805f229a12dc73b85791d061d4472d8437089a0bd443e88a3118e11cc8a7c6af2231453657c81071bda07cc5ee514b807a1534092846302f222cc4a3883ca2930dbc11751478a021c8286ec56521ba399a8a2c35307ad450e2c8838d0321450616683f6a2030d4c1a583f6a04b440481240858406021289fc6e30dfd44f60928178a27711341ba90c52273447c873d0e71189164e2c98606a26f02040178e16a25f16440c9512b8d6e11341b6838d223e38c443285791146231c23951278aa239fa880d101226e39f43578f16a1d718f43fa40059cf2424c002400b801639ea86ec68f1cfd41a68348000a19f1da41fb5093801639ec3458e66a0e306ac35986aca0d7252448a8662926f081c123471d8e3a01f23ecce5b0ddf1d4474146ad80aa11342bc8473117a230c4a3892f103e2104867465fa1d60f522a4c73b1cf90dc61ad8253835a385a042c6b506e1020e21883f68003020c000808484930e2c12341bd8aea15e4718816d83864062002ce7900160012093c7650fb21e1a005c7431d05001673c8e7b02da41ac73b80051cb2014c0058e61222620844a488b5037a399c225803308c611842a5854d024e14fc26e8e7f1c2e3a046e8835b06ea011c71881c3212d049e2258126837b014c1018821104e252448188b510c608bc32f86b51d02399c093c03308c6152c2a685491cfe0d6c70b400ba0d639dc02981bd010620844a488b5104e240c43180530f6a3a0c740800b06da0dbc37785971c61002e101822f0d624442002ce7b20d639dc35e8207024e398481682571c62091c122805103560db41c582b901063a044108829104e207c2bd89491146240c4a388b5126621ec41e81790016001474187511cb61cdc73382f11cfa118437c86ad0e3d049e73d8207024e23b41298e5b20d639dc0de8e6700660214413890310f60922377c6bd0f521d9473386ef1cfd1c7683888b48ddf00cc2a545498066118c2a5853f1cfe1a5c849412786da41ac73b81bd040e1af422987b50f763a0c7408e7f072a0e3c1c986970eca38c433f805101062084414881f1292228c4a38915116a24cc41e81270cbe15240bc910b21b915263b281251c2e44947fd85930b2a181c37783f706ba1f743c441278dc23a0473f87650d2e3a0c35e8ffb0aea164c2ca817b02f2002400281250252049c70b91250c0e1bac73e800b1ad2198c3b18937128623ec2a4871ca24b159c3ed87868a9335a46b386371cce118c230854909aa17e286ec5ab225541ae35e8453096211fa0b6ce7b1cf239bc226805521ba442c03f8829104e228c48188c710c605b41b6911f1cb241ac730838b07123a048628e30a0d739e402a910b00fe20a445188c7089a449c71890c51d0241ac3579106a0d7015473c910b00fe209c481886302da0db488f8e5910f641ac73c86bf040e449412282b9226e44bc72d5137a2020b4473e85011bd944be21b82f4a24b39e412982331cb63a0c21b9124a24f0154885807f104e240c431816d06da447c72c887b1052228c49991271d021acc835912f1d05448e8918662a25f1d4472d84372262449639b8e7d0a020bdc6f68291020a02d46e851238dc61cdc73e511f84061adc117416d80aa442c03f88271206218c41488a31266231c4108949101a11348918e31218a3a048928e5904061adc88f822f08e608b472d816d05720af40068ded015e0412891c827120621ec41488a3126620844a48915103e251c8978e610396448c72c91358d7e40b2899c82b016544be8978e810d66416c72c82070d7e091c1298e5b049310dc35f8207048e094c72d824922630ae417a512f889a1aec89385911cb21ea410186b70ebe198c3719106a25b14fc895c4631ccd44a60ba800d015e03ac0828deca24b1afc1039124a24f1afc1038395224b092415c8e830fd239f437186af0e3d448e35b844d1052228c463912188e644762ba8190a22701fc885c0331ccd41e610181a906de41e404150dd9cde015473d8e772226398486e8e59040e1afc12b902d048e38c41c581ab1d02020c8349102a1bb39dc737910b00aa447472d90dd223f1aec35b8203089a208441488271292228c481873b122a231c4318e7d221a1b8c3af8662a23b1adc10180550372020c413890310c608b488dc2bf223339f488bc7371d05)) (q (ReplayFast.packedGroup 6 0x231c862846f1d0239f41c583d307aa090c203842905b20fdc1a5832d1c2e1ea42ba80ea8adf39bc7188d8f1bda15bc73b819904ae1afc356811f0ae60db412182b9229e001a2b9ce311bda07cc8388e8107162b82075c02f024a03ac03e456f8332095c35f910b03a2385c092807d105203ac451857f118e3a04237838b1cfa1cac12141a99cde06a40338e590d6e39840328e31089a01342b7806700ca38c473084b7034a39647308e3106de4544631456f9cee15e42b741a99cde363c730804d035201c40358e591bda442c0db86b7174506a68858e61009a38c40d48fa91cb106a60d485729f53398471881a922161134026806d1bda01f441488a3118e4314637c46f18d7441c7404661a1ba44b2237c6af0a023c5a075c81f128e20f441488a3118e20844a4880d089a11cc0bb846f0cc203ac0064ba3a1660af416185491cb524c62bf837321a51ab62bc86bf089a1d1c39d8e7b1cfa1abc28086e30d5a11cc1b688c50486240c15c89310e4121f67188ded03e6047c56c47618d1e154423146db9c2e398473f8367067e15446354573810241dc25a456f90fa12d61b7911e8013073c02180a4800b00146c78e790012114c35e84b508fd159e10388ec85e715bc2fe8572828b07cc6f640ab9c2e398473f8367067e2e8a004ce6f000a363c73c82f304ce00240cc80ab1c6244d472c8567096e39dc73381450146010c0d88e16828b1adc0308199089a02540d88e170256051423988bf129222d436d8dd10072152c73f835b07ae057c3118fda8db7018408881071cb637b415e87610319159e0558e31033244d472c82670152004c35b8061089a159c23988c51206218c36d836d216d1b6e030911e837b1adc0de45678aea063a055c0ab096e069c73b40ab8332099c0548043005b066c70b40099cf200146c782f304ce39bc00484b71cee399c055802d038e028c00980430082385c6e8854d15a2051456985330ad6187c56684dd001505162ba857721be064a016ce771cf200146c782671cde1134718805f0af2051435b8473117e252441c8567014600b40218fa91c2d159e2bc844d00be11cc45f89491072073470b8125007a31ba0a2ce6f1cee38c42bc805f1cf200146c78267089a396436d82070d7e091c0e6836d0716385c740812521a502ae73c80051b1e39bc17980091cce12dc73b8267013a02ac2b391351cb21adc0a28e5b037b03cc2a44145a26a396435b80611ba200e4226902d07a60cd40a2835b037a39fc23990f30a95051635b80611ba200e42268e170a9a051441d892f11864482816c06122361d82802c00d08e643c440945679cf200146c78e6f05e6002473380ab1ba200e404a809d096e39dc133844d1c62017c2bc86db0d6e11cc45f88c3129224bc45a88391082152c73f90051c2e0d6c1e983d706da05e4091815f0ace3f6a802c0391f530494637c54d02811b6e7378e771c6215e473c80051b1e099c72c82070d7e091c1c5859f172102ae73782f30012027473384b71cee099c08881071cb637b402d80ab1cb21adc15e80071c621b6c3b083d3066a31bc8028e1698df016c226803d0a9a152c73f8c6f08e622fc4a48839028931be2ba85771d021aec42c47618d6e080c1b6838d04623a0443290f122051b6e35b82031bda016c22688b91166240c4a38863117a08c4239836d2239001e02d844d0af207cc23990c71182001c49d883501dd02ae6f68e771cde081c35f902d048e38c41c5857903e6167c5c3400984ce002405380ab008601040e98e671c2e39dc2a6914d16a1002613380091c62071c0548043008231ba004c2670012396435b80610db637443b080a9008631be7338e17135639dc2a681eb0c462efa4d5c1eb0c4618742f24761889a074c0e68e771c2e15e4092803508e622fc4a488390282153473346db8082041c0548ded0d6707cc8724009889a081c35f902d048e1b7c85f8e3106da0e2c34086951cfe017c7408e7b0ec21acc2bf90c5117e230c4a4892f122a21040bc800922463a0a179ce6f1cc20bcc36d89ab033202a402181af1c2d1b6e730825904ca396472d86db135712dc0dd8e7690fb439c23946db833239844d58093034a21f471886db035e06ec70b8e7721ba04ac2f2861d1f5126ae0cc80a5075e0ed41d9804318de2cda43ec0610332069471886db1ba206bc0dd8e171cee04ac43e911f010a0db48978e8090fb1adc030844d10ba21944a488a3116a231c23985750bc244b401c8e668db71adc0308203033211340838ded035e0af470b822d10ca228c46384730aea426a179d09305e503ce0308111021a37446f680b10a020b0c78b80f321722302179ce611cde113443e82f31c621b6c86084b71cee399c89289ab0fb1453631181ea935737444d581c1086e44e457b51259cde430473384b71cee3744226809d0fb226ae4d589a90f761ed47418e7f1d021a5c3b286bb229a19fc45c87430dc2240c73d89290522137437f50c1a1822be40488b8ea21b1ebc73f46db9ba23984226825904ca396403091250dae12dc36d8e771cce1eec3da8e7f1d063a043b2914d117222cc481894710c622f4886514d8072118423184dd0a7e049e0938e7aa24b396c73091251596070421b914b967e44e620581e8a24b396c730809b086e2ec489283f107d6109c5d6900507520d845d151259cc2) (ReplayFast.packedGroup 6 0xdbc04083c9078620844148cd91292228c41c88c7218a11cc74085750d9221640a087791cfd11fe0e8836f08eb4364737436f80a2000c2268499175a0e2c74090692189068609281a102f10d4e0e6856e852341dc03d40f58b2a164a005c4852021001e2af8606800b114c0054003800a39e435e8003090a114c003800b80d211fa003c0071cb2363c0298005001601cc7188e67006603d474086b520f503d60018e791cce128c73b80050d7a114c24290a8801700140018485102a39e2003ce79000a1af42298003090a01d423f4005800e0134737844d1cf200146c7806500ce018c7188e591bda080c35b80f50d721aec73e8e81058614042bf8375001503d60018e79000a363c14882671cde399c2448e7703a642ac07a8e5b06a60c6c87d40f5800a363c1488e79000639bc13384850dbe1a5473d800700c637b40338e5900ca38c40269119057a1adc101844d0a021a3c49689331276228c460885f106e11d4118817301e90a467378007000a363c0338e590d6e018c6f680651c6201342268e791cc212d443288a3118e0a4435c86bb1cfa3a04280857f08e90a4600380051b1e019471880671cb239841b783531cb60a4473343539cde001c0028d8f00ce396435b820300c637b40268e790e761d1c73e8e7b05861b8c1188353228d0a4600380051b1e019c72c80651c62398473786b700c637b4026844d096a219445188c705223a042bf84750a0239f488b8e788523001c0268e6f000a363c0328e3100ce396425a8865114624cc0318ded057a1adc73c82910d2a39ec883868f8a020b6637187208523001c0028d8f009a39bc0328e3100ce396425a8865114624cc42e8949122a018c6f682bd0d6e080c00e801f089a39e4148875f0eca39fc34786631d061cdc3a18c62852319fc3709147223100160028e6e82f72524492400b8462439c23a40079cde000c003800b02f639da005c00b0dde39e203ec93b1259002e2268003090a39e472d807d04ce074c32f80a91c2e004c0208e671ba20b6435186bf0d721aec72c8e7d1d02080c15f86ff00c238c4494823110ba2524492800b05221a2c26e913e92530db40c646ff8406017c09283750afe08c4430892f1082066c0bc42d98006121473c86df0d021a5473d829109ba0b6445c890312521bfc3719118912f21d417847d98396450a330c0210209001e7378e790dde39e40038e590d6e01847308e5b086e446c17ac20305e9197e0e7856f808602a22a4c72106a72194451893285b3399c34082d9007a119219fc7ff035318ec32a419f8ff23a0a003c19f000e39da0cfc00302f7122473340079cf21bbc7308e79000e38c40bd8e790d7e39840018485000a363c12c86df217e399c34a8e7f1cf60d4c05480430082385c1b38dd105b20cfc26e819f174e06a45d243539cfe38c46f68e5b1cc2073c70b836703e610dc19f9153181905ee73c8e6102f6001e1a98e81000e1a5c88640079cf21afc0018485000e1b7a25bc959112e0fa21a9ce790d7e081c0018395048e001e12c800682f739e435f8e61000612140bd8e81000a363c12c90bf22190016002800284c705e403d81bd908224bc412417b9cb639e435f82071cc2000c242807d04b21b7c1228247217e399c34a82d7071e39fc73d817b0086010470b83671ba20ac416c833f09ba0a446488c930353187c27c417b9cf21a5473d8e7f0cd2396c7308003090a029c054810701ee073c6e882b10056385c1b3829102660b6419f8537192501f600180079b1e00162468e66800739e4002800300de37b40348d8f00e638c403a8e59009a007c3ec80071cee06ac00088271206218c5d186b12231001e3ec84b10d7a444c413890310c62e8c35a90a91d01000e002804d1cf239bc22681a900fa0194033806304ce38c472c8ded0d6e1acc00180071cee15e423988c3125e21040f981a702f60db432f4007837a42aa001c0671cb2018c6f68e5b057a1adc0328e31009a000c73b81a7000d000e72d8ded1c6207cc15e86b70d66080c13384b716fe066c70b800304620db41e983d506a603ae21590908007113442e886510be2524451893b116a231c41a847301de15d400186610bc101f673c80050352363c0758e591cde1adc2b7807d205a396c131806b009a197c1b68ded0d6e080c2a4823110ca228c4638c6e8a9337b41618548a05b01ac6f6804d1746216c7d4c947103e444a637c46f0a91318e73e86e31cf52e8e101911480fb363c71881a300f91ab60008d8e80fb1ab46c7910b01d638c42b78e6f1cb21adc226804d00fa20a441388a31206231c4318ba308e51ab66c7910b009a020441488271146240c46388630d592e8e026911f0ec305cc5b946ad809a38c4737844d01d6396435b84730ade447c0b986dd16fd15be0cc8e6f1b1e06a4026856f00d6072c0e18ded1cee385c017807d1052228c463910318dd15be73780eb1cb2363c0d4804d1c6215bc6c78e6f0d6e113473b857908e622f44a3881f033200022b7c199221615bc040457390ca228c499871e8adf074470b910b1c621adc22688211052209c4a488a3120622d44638863218a11cc74085750d76447c1b688591cfe1d8473342d98d2e449c73340eb9b1e06a4026801d00e201b42b780711c62068c0d4910b00da37b40388e3104ae1afc737804d003a113403e88291146))) (q (q (ReplayFast.packedGroup 6 0x37b42378e7c88ff000c3dc807f8f521d9473f404f9b1e013c03f86a3096a1a3c71880030aea11fc73785970ddd1a3e001857508fe39bc38e8e590ac212b40d5800100061aac10188271206218c11690cd0d030afc63544b58d46363c027807f0aea11fc737800305d21b3413684b51c62165c2bbc6ef000512d600184ad0356000400186ef0aea11fc7378075000612b441488a3096a3fd415c855f9266248c0018e830fd239f4352871f0cb61b4225ac6ff0005120e2af800288ff000c2568263889a1aa402a8473037212d203fc0031b1e013c25685770d461a042b082631c6201cc23f8e5900fe216c4a3881f036a385c0b6838d0ddd11fe103868e84c7158400184ad03561c7472c807f08fe216a03fc0030d56114c03f826309051c76001820711da1bfe1c586ef8f623a02340c57708a6000c17486cd04da01d47fb41b5805e06d404045778006363c02784ad0b4a0ba43668e6f09821aa402a86a30d023964136820318fa15e42bb8e311d020e343778e17005e06d40408829104e228c481892310c608b415f8e7d0d821652377c003095a31f42bb8e810af238c41c686ef03211a0602a80030d5212b437f8e17005e06d404084b51052440c4518e8112461a0237fc003095a1bbc5e08e3100e20e2480c46ef80aa000c354844d095a06640e184b51c621b862bc84728d47000c027855f8f7a3982131c6cb0d86396473e80b38406436a027cd8f0006013c042c4a51ccd01fe001807500de39641b78dec809f021473b82631b1e000c03f8e17005e013c7308561016615d42c6858f1d0238c40ce81250102209c40f855f1206251c5068863107a43340bc8e5906da23b2059cd8f1cee098c042807f1c2e013c730802f035a02ca2b0c0530d46081c72c455f8abe20a2059c0851cee098c6c7856113522e3c3518081016620a4740855f9146248c2af40b3816602022b0c0851cee098c6c7800305d2072c7188051000220a441388a31206248c43180b31d02157c8668af91cb2047c365812681671b1c0598e59040e0e2c476404f9cee000c2b081b30dc238c400086ff1d021b1c3778127009d1bfe3d980028ddf1b1c0598e59040e0e5447646e18006164c0d9802f00a2020422986c70166396403a84828d0b17e40e2c8f1128623ea03fc0851cee363c0e2858f1c620144001858d1d021a9c733868700fe1b420e2ce77038a39840e880851b1e000c34281a31c6201cc095819306da0e241c68e591d02080c3558053045e219445189230abe17842b286b98f5639fa059c0030d56209c4818863024e02ca342ce77038a39840e8808504c6363c4d486850d47014c0288e591c621a3e1c488ec8d0b363c0428e77038a39840e88263171e399c174807f0abe3a043638127023e2b021b7c6ab174507160428e77000615840e2808506de01cc84d436f810a39dc131800305d21ecc74086c7024e21f20e2c0851cee098c6c7800305d20714718887d06de049c2b0c58d0b250dbe02886a30d9641e472c412780de3fea042c0851ced02ce5d18dec810b049c71880851cc202cc72c8e6f1b1e015400184992226015400184990d52207c4a3905b0fb23a02042cd8f1cde021413180030d9a12f40018499036e2e3a059ce6f010a363c02a800309321aa42268263040e02cc730836f0aea11cc462890310f61584718807107120f541208433226115860018e6f0d5211346c7849900aa0dbc2ba8473034612d2124c6c904910dbe0598e611cde363c093836f1c61049e6c781a31cde02146c780030932098c36684bd171d02ce7378d8f00aa000c24c86a9089a02cc2ba8473036e12d2059ce6f0006363c24c82630d9a12f42ae40859b1e015400184990d52113413182e91ace066425a847308e218cc2b088211052209c40f89491146240c4a3880d1246218c0938e59040608b45d182bf057637b40428e6103a2072c70b8e3121fa00bc0928121001a03042648507016623644a7882a810b080c11682bf1cfa02148828e80824f000c354844d08e615d40938e61039638c42bf8e810d031b241c5859590b21652093c0030d52113423985750aba176409385938f663a022b0c19900061264000412780061b443dc86810d0639fc0938e828abb081c17480030d9a283c3dc87b31cfe3a0474187650d921fac3f4875b0ffe1a6c2ee867f0aba158437386068adf385c01781ad0101098e17480030d9a09b41318e3100e215bc22986cb0b1e120a2b7c2e900061b3413982631c6209b46c785931cdd0dbe1b78389039601c42b745959cfe1a14368459380aa000c24c86a9089a0e24038836f0b2615d42398fa91179164e0e5856f832604ac129436f80aa000c24c86a9089a0e240e584b52241098e6c781a304c501fe01989211206209c03f42639b1e014417480030d9a09b4131848506de114c03a86cb1cce00cc04088291146248c2af8e810b1a120a2afc0031cce1a1c24284758d4e1b421b7c26300061b3425e42639b1e0ba400186cd04e609b4131836d08ea0144001844d0d52126425a90c508e63a042ba86c910b239fc342836f1c2e00bc87b436f83a20dbc2f044b580061264834447f928e207c000436f80061264226853f21ba399c019871d08c5098e028847f1c2e00bc092836f1cde114c03a86cb090215d4131436f88fe385c092802f00a2000c22686a90932) (ReplayFast.packedGroup 6 0x11341b6838d1c6215e40d090ad08e5093e01980030fd239f40a18e5b04c210fc1ea414384061aa415f8175045a196c2b940e99cde000c057807f1cee021472c8e171cde050c71880331cce00f41b8812503a6000c354824f1cb603a43b090c703e62b040868dec81d3000c73386870d5203a43684371806609841278e5a85a7000c35490f4849f44ec74080030d52399c34381c5a20e05d6101824e828700cc73b81d31c2e11340018065038a399c343803d02ea39fc3d585511d02118c1c68591116e0f4c0c9892f066a048c0a141759c2e000c354844d02ea11cc168c8c5120624843474175806639dc0e28e67007a000c343806503a611342ba817506da1e6c1e983d503263a0419a81230eca43a42ef853f1fd905d610180030d5205d4117424f857e41ba124d06d0da1071600186a9089a399c34381c505ba11ca0e2c03304c2396c10180030d5205d488f822d0f361a020bace6700061aa443288a312461bfa074c20300061aa42268033123a246c4a48947101a20f442d88bd001a05d4118847101d20ae489480631bd9021603f80030066019c12a80551d0202147378003015e00cc03f81d304aa019c02a8e81040e385c0018e6f0d521eac73f8e67036a38c4092857f218e43541b6824107a60f54203834d08520fdc16b8144836b00cc12a806700aa074c10383890482091c36281910b1640ba03fc07f0595067e3de8e7680ff000c737807f015f122c733407f8b4a398470b80031cde1aa46b48d6700fe399c34387b3015e1b42055c03d089a21744328949114622d446380aa815f00f4226891d123625244a388b5117a02ae230846308e611c42a785470c66131c2fc81c50b0901fe7308e171cde00cc092819f1d02092472c806700fe02ac73786c9015d067e2268930815f081c123824506da0b441698ded118607cc497884102e902ae70b81251cc2000c72d82491cb2081c0558e67049e3a043648247072610dc8128b8c815739840018e5b0492396410384370f663a0436480ab048e17641b68e670d0e1b6c0da892f112a0edc19a819f0f1502ae0018e611cb610dc63982070d92091c2ae83930b9a1ee42208fcd1cfe10343c5407f9cde00cc057807f1bda07cc5bf809f157d01fe0198e171cc2092472c8251024a000c354844d0156027c03f42dda09a1b42055c0330156041c4d5424980061aa423f88651146248c733868721c501fe7338687007a09241278e810d921b4448e891b1292251c45a88bd08c611cc2a8857500fd093e1b990d4849308cc08041b580061aa448f86d08157000c366826b040e398401980a5015600440da8bad06e63a04364876521121ea416e82db075a18f43fa8801176106d611980fa815f385c0928e61000639bc354844d0066026c0da82511cb2080c23f90af10ba07cc4a48ded101a399c01e800d015e03f20dac0330142026c7308e5b086e452c0da90611bd906d6019809b210506ae1c48190810b1ec473b4055840e0922019cd8f00060214019404f929e2392019cd8f009e3964029804f1cb206d40d580551cee363c00187b11d02165c7188e670d0e00cc87c404f836a0dc402a8e77009e396c127871c84c7112c34390d6836b06ac2ba80551cee363c00182631cdd06ae1b880551cee013c72d8d8f00061ec43db8e811cfe3a0c1c08e590d56014c0d58e31071a21643f486c71cfa39bc39d8ded00d605b470b81b51052228c49186d10d061d2c73d41ab80061ec474087b71cfe0e0472c8053035612d400183811cb21aac41488271146240c4638863217a0db442c86c71cde113437043818d920e2c42c42cb890639da129c0751ff101560018d8f04a615d402a858d1d02163c71887b31cc2013c72d87ab1d0639fc1658e59219a0dd442d8861128e24bc40f884103464342165c43f040e01d4365824f11da09141c082cb06aa1f741eb85cd0f15094e02a804f1cb6363c1b8825300a615841278e5884a711d42ca8e3106e2363c00182531d021eac7418e7f0ade072c095856506b6177c0af878b0c96011c7eb425388ea01542ca8e3100e60dc46c7838d04a61ab223ac003105211d44518e5912461aac34746ff8102000a351c44b08c516566c7859503461ab22cac055000620a441388a31206248c43184751cb21aac86690bd1d020db4363859488eb20a4451892306e201540278e5b0006081c12788ed0716399c740868708e90dc673083710dfd11fe10186ab22910dc641488a31246000c3d98e81220a39f4352847e81031a1c36840559b1e39bc02a871f00061aa422680810aea11cc45e8947103e1a8c462890310c6013c72d87eb0b221ab474087ab1cfe3a0c21f875f1cb2080c117836d06e20f423f5ce311b1e39bc04085750346000c354844d1b1e015483484728d4706640e89136810339bc38f80811c62072c3518e811b1e015400186a9009e396c36687ab1d0639fc21f875f1cb2416c4a3881f0d5a06b470b8565097a17823afc24f07120f52040c6a31d0239bc38f8d8f00aa11340278e5b227643142bf8e59117a093c4a3881f034602045c8802f03a2385a351ce6f0d461f6438f425382da094a39dc20308de0b0c88446a39cde38c46c781a30d461ab238fc6a31cc21bfe6c781b70d591a8e00186a91052228c491868f800611fe86586d0872b0e5423f44b5a2160202169c2d105a6)) (q (ReplayFast.packedGroup 6 0x90416d82d702620fdc1e9840707a9021600480031cde00b403080ef1cb1002e0018e6f005a018472c8033001209540054055800639bc01680611cb2002401981c7001703bc7304003806600240328453000639dc259858f08f9000e00480030f7a1ec43db8e611d0239fc2cb9020801300cc00480671c62002c02f8e6f0d96404400180551cc200cc718800b00be39bc259819e80170154019800900ce00b404286cb001501fe15883ef056d0156055803300aa39dc00480671c62017c03f8e6e815700cc02a8e770012019c016807f8d9612cc80840558066002402a8576801338c472c80ad001239dc0d38e311cb202b400186ab040601fc2428e670d0e02ac12490b0815738c472c80ad026e37b4001805d00fe1214355820306ea3a040558e5b057a08b443288a30abd02ae7188e59015a02ac70b8123001203c473b413780ba00b4001803300fe399c34384850d5601a409180ab1c2e002473b82030da2247448d8949128e22d442d822d05720414019804300061a1c2258021016a374401c84630a9614fc8768e7e815701fc73380091cee000c24280ab1172240c49086870d561b42091c003006601fc7338485001239dc0e68e17024a1534055803d116e24bc41d814081e701a47fd407f80ba00b40048e77006601a480880030d8e1bba004c03300ba00b40348003096601fc0e98e81026e1eac73f80f31bda066c70b800906b6159408385e50f1618747eb40f38066000c02e802d00fe3a041ba8137217a03cc3d58e7f10c224bc42081d30336385c02190ef024607cc0be413780660174016807f1d020dd40e98003217a2184497884101e605e409181251c2e010c87786b881e700cc259806908a615d423e40ad800639840cf8e311cb23984001805d005a00cc03f8592810b021416540ab807a098a042c033005a01a40018085096601fc74086a70156074c09b8e7d01e639640ba8e5b04c202b432f8111135504de259806902571b0c80840f3896602be03490088157000c019802d00fe3a043d98e6080ff12cc229858d073d00b60018e6f015e00b403f81991cde00cc00180ab1cc203cc73b87b11d023a0c02a838d049e3962079c0ab1cc200b40018e6f0d5200cc0a18e5b0fb23a040a28e831cb20b4c0558e61000601fc0cc802d0286396c3ec8e810f5639fc01982611d0610fc1eb835507aa0e0c1c381451cb2080c0958e171cce02140328e6f089a028c07980410e7e37b46e88e7d08de02c445f8949026d050e04280031cde1aa40a18e81028a396487f905a828b00b40558e610256385c01980030f5639fc733803d1d060214032807f033239bc2268207034209541c488bf07aa0f4c1208247129210ec21e834d0cde19c4332866d116a0fdc23184610502064429f84cf0f0e13343ed8588828702140558e61000639bc354803300aa071472c40ab805a058403f80031cde1aa46b48d670f7a1ecc1d78e77010a399c0778e590286447c0558e1681df000c3de81931ced00b603f8e3101de00b2079c03300c60fdc166904281df01fc0cc8e6f0006051472d80f11cee02bc07740f18066000c3de90c91cc205b474140ef828a396c01980431c6201fc0cc80031cde1aa40778e5902863984130913b1d023a0c07880f3222103c67188e6f0066028c031873f1bda39f40f9850115d103be0a28e5b0066010c718807f033239bc1038067036a094446080a31276044408688351ba237b40d280b103e6398407780f10572140483a8e7c828b39bc00180af1c62000c0a28e59219639bc1178e82828b00cc0218e3100fe0664737800300ce0b44730825500aa06840518e8111861eac3d8857f125e3a0c73f8e77108208c42b290ef06b6048c1e9878b06da18a40f7817d020e0512168c0031cde1aa43de8e7705a206d673781b50342398209bc03d116a2034231813700190ad62168fb6846310f48a241ab850e031a0d0c03300aa3a0403f8199000639bc354844d08e643142ba81ab1c6101fe7378033000601fc0d08e77092a1ef43d88e611d023a0c0e680551cb244ac12741a19cde000c05781a080ab019c12a8054834301fc0428033039e010c0018e6f0d52068472c8203028639840958e3122763a04741822f1cb6098421f83d506da0b5405180631bda0b74462890310c608c416182b485bb11bc88842d580061aa401982d381e60ad639f8e7c845f000c35481751cfa438416988a310c905b6130843f07ad04ae01981cf0086000c032812b21de39fc3d58e81071a16440b64143810a000c35481431c62092423f4143810a00cc0e780030d52019409590ff02850686019807f039e010c737800300ce0684718822f1cc2095402a8e810f56399c73f856506b60f4c0af836d02464352117c07f010a000c73786a905ba06d600187b31d021b243dc8e7f0eca1594741803300ce081c0e786a9089a11cc887857507260e3c2ef85e10fd21fec73e8fbd08de0d746f683f720460b5c04f82448343000c0da8e6103271ecc74086c90b220e520a1c203089a216c45e822f08e60db42ba819281d3132c27b4085a196000a03fc0031cde1aa40198e1700fe021472c80e9092a1ec43db8e811cfe3a0c0d087e9049e39f40e381431c62396c3598261087e37b41e78063021a0d541a682b505aa450215ac0fb063a425405d874b0569068600184950d52) (ReplayFast.packedGroup 6 0xc843bd88389027209440988530fd5204e4268813064222d2376c6130f821bb416e48b5882a214c30e81ed02a62ca2409c813081e18747d548b188723ec416d481390a6204a451c61b1129204e1d18b29082a400c5a887791146204c5ab48a39652105407190030c3a07b45a68b51026a184441c489f8db6137a445c4c709bd209640a829f1762222c449887b2006209468d489da00607b468a81530ef23372445c815053e2ec44458cdd079231ca43dc40f02a621ea44dc61d111922662d285d10bae345c68a863502e61e6c7dc48958c761fec329488b902a0a7c5d8888b20063452445c84d064220544458d1b1127105c31486b9167d22367cc81ed008e033c0a3802a911721f41d186131071220e0e8865290fb04d420a887b83d2036459f4865864220e2431c22b06f120e6201883890c3108c31a81730f3607d41bd888f1091204e30d8812826f1b1409b484f8e5610c4170806d05c9213640a884f053e21345d8484f909e1fac59b83c315f1214e20a885290bb1b04224484f882a0a7c40a8853109d216e29b813290272014409482d900a20b242cc5252131214e30e86b8909f213c5d881fb1785213e4278d05078631fa427c1fb109b33e41e18c72908329940fd8a929077036441d42c586ee07cc162483b83d20acc1568151107520f631b80ed03e920ee34e80ee90730d0c142895105b90a9e7ec8629054e1f9241bc5330b3520d606c8fd890671de43e0483181b207a2417c0d916a920b62928656905718e42e886529053131c283482780da00aa412c7750eee33aa40fc06302092056204831301d5204e38887e4902325541698644870b2534828429f833207dc0fc8415053e0e1418880ea9017184c17c43d386b61e2a1c2c80b0c3a346214fc199082a07e40fb8b55167e18747cc863b03da2044185829f0856200c3f983f708860e141a583d2902307e45aa841503ee1ee459f480da016141a405c4150d722cfc3f5cae503ee2b2a3eec6c708f51f6e822878c8fb3083415647d78c6e05cc234900d03e91f567ea83428fa7253417c47b98856200c22247b78c261dd416e47ad82ba07b23c0c18500551d8e21584428ec3239c2a9475f88b216a479c473b88d2161a38fc61d08dd1c7619084b68ddf18e437746ff900610ac30e840b03de045422246ef8b92194a376c81712a11b8636380048db70b444aa46cb92a2205c3e346c392a60adc27246b981b207ba359c42707723e7a358c61d1fb51ab630e81ee80e701cc80946a3884e0f0422146918d261622347c1c121351a365678ac501da2afa0d9c1b30676214c000468980d63e822cbc59707ed19860358661032d1a0631d87f2825701bc0954663809202b2176c2bd05d9197e7ef85848cbb1da4042465b91de1602325c6890b1117e605c817485e321e417845978dda05122afcfe9104908a6308852b09ca0adc114424d849a157a059c6b10165165619e8691042d164e194839a8b231b2c0a1455d8aba413a17ac43705e9162e21b82f68b1300dc146904a867700f419d82168aff155c2bbc8e7045915ce2fd859c85970604099420180ca071c05440c78d3202b202bc0b1051a00dc02b8201024a031c41682cb001a215c32e904a8adf1804328456390aa20c4063455d9fce157217ac059057a1aac17a45618a1a2b3a2afc6bf0d320ad649b814301de0ad40564033808a00ca2aec91d0da115467f586a28a9f054c208862703d913e6446837a89eb13d42ff84f88a971b1480340078ac6001a29ec3c108810a9615286e9096914c619483608a270cc484244f7850619fa266c6ed096b02dc0a244b389a2089a241c42f07ed12063618ffa88ff185c2b5447d8b8a16c4569447583fa3102239c3eb074111c635d86de88df102c0f64465840e1b1449b802b08c70cbc0994461900e111221fc62703d510f62b5860509e510ee034901287d3132c05f43b78d5213fc1db436f80b20dba1dbcf1711be144a1c7c42d0731000e1c78002873f032401543959006111a1c9c61d03d50e3e1c78e71090e39a21c7c49b091e39921c6c05120f50e2602c90ba870f1eac3d64383840240aa1c0c7c9207d0dce81d84e886e31434820436d8ffe3fc21b5c7c90fad084e1008212842f080410b435d889611921aac3a51f8d07d60ef81f48667113423942f98f923f3a16ec7c90fa50b6e3e487d485af22c444942d591622132112c90f04490b4e487890c85a3243c469419f9146067a166c8a31051068648181a08597240c41942b7926a2342158c94311910a164a188828447253c11141a7929e069a131c94f2265093e4a788cc844f2564113424992b2222a123c93b109d09164a4882e801b251c006424392721d8a120c9190cc508c648b8662845f24042fc422d91f617e2114c8fd0bf1089e47b85f8844b23fc2fc422391f217e210ac8e10a61080e44f83e8838b226c1f441b5913a0fa20d3c89907d10036405800c83432044006419f902600320c9c6c308f505f6229836a82f31a3410a417588aa40c20b6c42905f1051610482848287081c1224137840e090a091c455099903c6102822881df081411340ad840a0892055c45309010216105833280ab115c29e4033840a088a016c42f0f01002e03a8ff480130fd41f98398800701540018e6f005a018472c820700b637b4019800900ca002c0428e610712)))) (q (q (q (ReplayFast.packedGroup 6 0x1ea24a3c3211285194631c85d10ca1250e3bb86fd119a3ecc4a58951096e0a14464494181da37da49dc32110c10b16162892f12720c6c57c4939881603aa49ac0c103d124ce30782f888c3103421584608f03026c06481dd03aa17740c087809263051c29d8132925f0f2c18b915285ff10a417f48838c3a102c0f6842b100618ec4418442925b101c1e3844292531ddc3e048c191822542492c1870735248e31d8652923f0a141a0491d88561ff4221491b82a607a2182c42906092466097876b00a91bfe30e86ff0351245e27284c71a790b160a082c5122b187420584e901d61d0419f41a9900606a2487c0ed10c10b16162840b12062d52162c1f9121a2b2a0dac42303be07140da888f10e60b120a0c141185a2b94486c40b12070c6c07546198a36186419f46ef8c2e1bba480c40b210d23fe27285f10c8923f61f1834091f704d40f448f984660b8247bc32107520d02478c807062e111a476c60b0b761912472c69f0d3a1f9a470c70f2069237e06d8fdc860b0c147e648d392822422468c5bb0aad05060a08ae4919b1bf430a836a918f10643f248698c2a0e023edcfd10fb511d614289510f6d0d1e20c8f96853b0ff44344141853e2fb41fe89e113be11d40cc83971882050430585bb053a310c31484191fb23ebc0f680c101b6032406983b10ef204d40a38c3b0056021c1a386a710d31c1c453843907c20f7c14c8343050a21a2383c86711021c1a353c6f3071f1fe43f2434787fa0ba41758c0101f2047c2848c3d0c5e131c32289071102093c1a3828f09c90a761cb8c41028216ec29f847503320a7c5f683fd13c2277c3db877512a2254c4ab881710d622bc1c78c0f1f5e054c208862703d230ec06080c901a61bf414e82e905d610dc60087c717ba1b3404d83c903aa09c40ee82350bba0604015429d87fa0a7414c820d07c210e41d183ad06c20ca460f438f853e2fb41fe81410f6e255c45787750f9a14fc23a833507621e2c1c7843920ae106c6008bdd183e0c041e18eb4871f05043ba8397188216ec14f8bed07fa1edc4a8881707621f043c987c70d4e14fc3e683350f160a144a587c908ea0ba41758435119230045ee809b118e0d0418f8321183e08cc1e1838e918f2f743668199041a084413986d10786248460f90c3064200046ad84b682830e5c620847503320a7c5f683fd187e188c0aa8f971f5e07ac20c83b10182036c6218c3b0c1e0be43bb86fd129625444a9828510d60adc46382e905d610d46008bdd0136232414d820d041e08440a08321183e08cc2a8c3c304d105063e484b7107217dc0f084e70aa20502464c3e305120d02463c3fd1f363eca462c43907be0d0a461c1350aa921f626384e48e0f0a641f1834288eb2dfc0fe8c41072f187444c429f853e21f41cb87eb16fe214c23a4397853e2b94383887d053e214c620841501c6400c35c80d9106a30ec61f860903d2310c3ba85bb026a054c0e883ff05ba1e2c79b895112aa379c26c83969183239c2ab48b984764272383c29f11721c1c62148b9853e20d45724707853e2b9414f887d062a1c1a44ec79f0f4a226e38687050cfd2266292833e8e0f0ffc3e689e113be105480188530d72036461f8c410c1207a43ba85bb026a054c16e8c0f10761e2c1d881211e121424383453d884e14f2449c77710c921f614f887b902a30b242ec4030ef60b72189c313102710ac22047078b4a25444aa839791ce0b4c2ab85ef0c890a7e14f881510260e5c5d8841501c6400c68887071a32224c43d8631167e21f406c885d03d120ee20a80d903d2051c0a886b90bfe021c04d802b210220ec08680be90bb337468a8d1b0ef6100c308878b0b760b744a8895511ce0b4c2ad86450a1213646f38315039e0482383d0031a2a038c20a8a6514c2187444d81ed026a054c66e87071a36217468b85d1030a076c0468c7290bb34440ef863510b922562bc850490bb14ac3bd87c90c2216ac2ab88b911c51c1e30e8895082a18740f6813501c634448018d150c2216942e887071a2e238c295889d0aad1c1e5328a6111ba226467c861b082e18ec3fd842f0fca1fcc3fa870710b922f62eb8d150ba2345c295863503be22e611380d5898e344a065c0d5019600aa45ac30d043209a2446c4c509e5213611388e7104b13442a947d9844a25521cbc813102a0a7c20a80e3072e214c30e87eb130226145a681ed200622d4446813516a20fec3088779104a2cdc19083a50fb20d0c0b0818510fe2d4c124879b06a9209614f881510260e5c42987eb116a105430e81ed20062d443bc80e3169a18444c08985111a0fec09a8183104a16942e881cf16a614ac1d8855711d6013c40d893f068e083457c8239073a09bc3c987c38d9a1f0a412c7eb03062092417cfc505b91f663ec882583b6023457c47d987f616942e88b530a561de41d885570686206c4754397882a07ec20f81df108220bc5e18b5503de3f640f490030c12350c09a815302a2051c69f87c907fe33b43bd82dd129625441428825074a31fc682830d072e12dc1a282750fb10e5e20a831f09060fcc840818304720e5a412c3ff05ba255c4578951050a20e41a38439063e0c8410682e91a0a0ab41f9908103060e5c11c8c7e90270a7c1d1884d104a07ec409882f1786105480181ef1fb207a469f86091a8604d40a98ced116f) (ReplayFast.packedGroup 6 0x303e05280a703a609aa600c03f0d26412a0d9c69303650cee349833a97db1a1c82742ab80920aaa5eec18703b10aae34e82ab01592f060fc81f715051ad624480d4871b1ad41c64bad894a03525d3c48d01a92e960898041014d2e4600781048b2301b4082407580ea164259bc86b11550ede24883b68523122c06a405380a60a4405949478096251a410c82100f52a3e10f82ac917719b438a419d80a2067403d42cd91760b340004a8da02a21da178c2f110a9162e43c858a94c301440ce913c93c3027c4c2c6dd09791e1631084130f091c2e11983c304e11c0e381870b0cfd26067ec804703cd25662cf85a30a6617924a4c5330b9615aa4a3c35f11a1246e14082e490fb183443e49178e121c0433f49138efe1e0c33f48f38f2a1dcc3e046a78df61be435348d58cde19943c648c7898612ec35e8ffa9083206447944778da611dc25c47eb8c0a180c2ce4141860605023c0c5cd171d1b467938dbd091a3d12162c49f093a3722114cf2f1b5e12ac79e414184660b8a06ac141058a03540f2812904520e5c3f546c38cca19b438a875a8d4f244c368455181121476180811e88cb10643f1445f8a5616b42ab4229858a050406a81e502521874114833e853f185436188cc8453050416280d503ca04a42928b3e83cb07e40fd8bb0825334640fb8bc281ab0b140a0829f0452210406a81fb16aa079409443e38c52231a0f2c1e507c63f642be878a87c732ac0ef841f03ca33b43b88a8f0182036c06480d31a76234422f8d430c5210640f38f97026a051c69f802b0c2231fc04381df083e117c6a183b107fa0c642a18d0506420d0c442886b056e1a9c2a383e3199603e408f445f87620ff43e489430dfa0c847d98d0505d20bac6658c7f0466026c2a841e78c5226120f2ca8f18fe217406984111f2e054c1e487808253035442081fb19560ff45aa841f03be04a406080db0192034c69d845f11aa350c3e486150dfa23344a5895310d60adc2a38ccb0612079431181e71a7e34f428e8e1b086e387c63f83c9078633b44a38d0487c7142448b41e583f62d5406080c901a6117c46a8d4301b634ec0f281ed07c6054c67641e583f62d5406080db1a760324069845f11aa350c37e83fd119a254c435854719960c2415b894b108a18543e48a8f083e077c1f683eb07de079469e8637098e139411385090a5215c469f851d0a56252448d8d41023e0b9416f802b0302026c232494981ce03e40fa802b02c204ca2a3c3fd05d6151a48dce2d1c360bac7178ccb18fe1cc411a82e087c70ff4466895310d6254414286fd151e07b409a814707c600ac63f820d010e0c642a18d05074a3efa46aca8f0c5210644c289e10fc61f9c09a814719da1bcc3a587490056021c1d8811f053a03e41758cca88bf07ec22f8d430c5210644f08f9719da1de469f445f83f61dd469f8f9708221ddc676412999560ff45aa8a91151a107c7ec857d1a8634fc3e4861311aa34ec37e8c7f01360c6443781190a12039c69e8129119a1dec42e8cec8253131c31b81df1296254c42288d7044e0adc26f84e508be030c09448d596aa147c4378c7e81ab2cfc06a8d1101b6147c639886f81360c6409040d5993a21bc06a86f30dfa346c1c7c62908320e3a468c69f01e121be20284011a3633741c0c62913c1035668c860d167e298464e884101aa346c31484191fb226144f08f97018203240698135028e337468a802b1a26143426384e5119e235412782d1050a239c437890707021fe43f1877111a10e06043863103be17d41c083e3041a31cc18c854319f2108c1908203068609dc1d18cbd046a09a22a1c3c3047209a21f1c29b07c60d121c0c5430c89035668c8c9d01aa0e04173c50d1a250b8e17383f305c50e0631881df07021f24306894b12a6089c15b84df09ca03042be8d150a821f6a2bec155229904a60fa85050a0e04a42be805f0d5e40121c0c60d07012176208891a8fb7183440883808a8f09dc14c451d83be18dc26382270a8e139a262c70f09e108a64a482c50282077c14f861d141a08a464e8cdd08021f6c4c08d1b0f9225645c88d150ef62e9c68b86350a5614745d28d11166e1314112895510b92e9668d8cdd1a2a1dec20088cd174a255228ec7c90a3a344468988cd098e1f625d3c5250ca12e9668d8d150f92077c31a852b01aa08925c8c1550bae077404d8c7292b3184c30a8d1512b234425a9c52b044d22f6119839c8fb7283430e863b117a10647ec89850ff626ac7cb87e50fc6054434d87da917b283430e88bd16512d463ff8b4f8e562b2a45ec63b117a2d363ff8652917b337468d87770f92327420085d71a2a184c28d8d11117a252c466422984522ca630e833e845314941144679805619e409149258f4e2492114c141169e18dc2848a0d0c3a25240ef8b29076218ec28d87ff169a194c26385d70ba22d4c5948b510ef235c478c82290f152d3e2928b4e971f05542b5422988323f647cb87e501822d443798228801308cc00482e0966f187457cc0db09e502be1ce80af0b3d20ce1d88832959710c43fa4a0f8e561e4c8174a0d8c3a3eb24f0c1531309277e06d8fd89357186c31d90a6930b10640f649818c3622624a4c9490786187444c8af892b305544a7c0db03d5252630c861d0c761ffc32985d103a207ac0f683eb0fe61fd436085f920ba)) (q (ReplayFast.packedGroup 6 0x43367a18f67093236ea865c3f107d60da25eccbdb075a2f62864cbd317b50e66217879f07312f2e2e285b10b762f2a241c3290905431e3338888a18b427457150c187ea0fbc1b450bd8b6216ec69750b9865642e285dc7751ed942e60a48132a16f183c3068c4a95ef14443ed4af395e62bda859c60f0c1a34926c7cfcb1b1e0fda858c069023d42be3188226a15b19bc33287869f3f08141058f9ea15717142dd8b84a15316ec62c4c3d81b630f27cfc67d0cd63e7a4dcc1f91371429613b87750dfa0daa84ecadb05d62b7284acaf703f62b621bcc41b06f12f562e28bd4a12721a45784d158b8616ec68a4d498c1e18343058d48a12316ec6224ac9959207e40fe8ae297ab16ec5db4ac9957e07ec5644bd397aa0bac5e94e6186ca1d9457ac69f1cc12bce5798af4a11718b42c0429f8dfa101414f4af385d62bca844c6230d71421e31a817303e941e633d86690f19147604d851c8fa31f4417c50338c421df43f14de78f1637b47704085a06602124a2c9451bcd19662058658a06b05542b84ded9bda40d467b4ded8eee41e23c0c6230f011d8e2058762928b25146f6459780420cbc2cb502da05a33da842c6230ad5420e06f907b82a207a282fcfc120bd2b2e31e8aca810b1db404250718c4e0544838502182fe40827d8cfb120ad41e63ba8cf2a0ef03047ec4e9185863a4283ac3fb068541c607081eaa0df32e41d28cbaa0db0ffc16d42bb85760dda834c8dd0b05418629584590aa523c61e588f0a0bb09dc20081a6a0b7185417c504d802200840af504383ce26040af4339884e0efc221429790ce069c19c8296a083008c00e80faa07f1e6c2d587c0a0770e9c1bd50358ef2355a818c4210e39336e8188cdb19cd40c61d883a91a010e66198839886830c841a0502f8ef6184c09d8838a05b0e94687502b840a081c135491f8e560b820e2c91f0389408e1f78ff09e2f10bc78b4cdb875a336a635c31718d50cde14281c4852b0cdc14a5021865e32f234cc69900fd406622b8568a01b104c7d98442a0171fe44705009878e2332802c6dd04e53ffe1fe82989ff7170471e4ff185ca0b8403690828033006400780e48db71b6c7f84ff9882234fa7fbcfeb008a0d8269fc1530cc621725e1cbc30b8e170469f4bc3979a16fc5e14f9b860e03aa36dce591f35138e27186db10d13fd618384409fe3396468047d18bd21612145c28b0fa125160b5816718b519d633a866d0f510b5e16b894480e301c41714fef8d9209c27f6c209040e0b8245cc23b117201ac1714feb86c21a7c0564fe9846e0b8a362c6c500e20b7a362c2e505be1b1449b4fe7880e03aa7d9cfb308c939fe2e08d5482b310440ac8e7e88bf04d422f4a9995322a740154fdf9f82189c54e46638d3e198c1b04fd7929a1eda7eac94b0f6d1a7e1b0869f06c93f4e208815906ce01240f44fd18be6154a1b5c405053242941b54fcf86c60fdc1068275052d37461b1869d1ba13f3620287b69f8f09ac1398067200d1c3e312870f0fcd0636035818c9f7f10ac496c80112593ef63cd852b0b5605cc2c24fb986521f2a7dbc31710253ed62fd856a9f670d6c0f343ab875631e27d7c183117138be7178c789f5709241bb4fa9891636c27d0c40f02b2037c0f440a38082028a7cfc78706c5015602a86069f370ebc5dd4ceb80ce24da2a5c0670a9531c63118cea87572e4c1d58c709e730ffc16e4f178f4e1fda785c219061e01fa396c72d205d3a0e37982989d031c4c03f4e7f843a0d8273ec16103a939ee0c284790b3d39e61058d8e847b08f47e94e7784fe0fda2b6c5cd0a6615b2737c32b1f691bb63ba85c10dd9218e170824910c5399e03881429cc31e1c1b24e5b829a05640154e59876a0eb45d74e31875a31c25d1c6dd06062e8a717c3b51725386e01280fc9c2f107420f8c08869f103c1fa834f055913de1fa83ef09ed37b65e781731711379e5d78d0d02d230a2196c32d0edd37461b18365009602b26c7c32b005535a6155836899b31e9466c4d6788621e943cf84f69a7b07b469e81ee89ef3f2c27b83f69a83107c20d8c28818f01240634d3d808e039269dc4311ffd344e19683f68ccf199c33287a88443088403f40f3898603cc25c4d058176051267cc5d905e533ae0ae81f099b31e7c33f4c938c4633625d1c233014209c23adc72b0eb52e3e2ec8b8e8eb71b74181875a924b21ac2a347ad88221eb248ec41103d91c9639287290cfd1f5e21187d69077324441d48c98606324a094c1e5025119e622a867890fb100446447cb885e24922a1c08d0a851e0629987808aa303e42a842a78a1a21f20cec02f0339098e20b82a680b301645d1421588a20852121c7cb0485078e0f18262919b103448e468f80ca1a3a3d9c40511991ae620a86b88f5b188c3d647b187fe3eca16cc5010d5e0b0416c47ab9e161eac3d987b11e110d462058f96825b0d4409644658c52119247ec8fd052933760f7898101c933660f681ef016a400265ec2332139065631d8194992708d413582690e5e018c1714c9181b2217263fc801207131f606d857c98e710447cb4c6f81b221ba635c8071fdd318e4048654904f0b8417280b5104d31061ff87b6987f01b48454c3d8c4e07ba32ec4310e561fc21bfc06704a2029a1bec37f07be0df2096c12d0cb930ee2e385c50b6e350260fc06b0209) (ReplayFast.packedGroup 6 0xec1788f3b1f060164428810301661ce47c2417980ce36a401b803b04b23aa203ec067006e36a401d82651db1019e3a7803a80b30a3c600403b85e2017401b8da90a4e00ec7988e0b1eee1a2c02c873d0eaa3de476a86af0dc6140416082d909de05ec4958ea708b640541258f6f1d0901667bf803b8a4e0bc402e80371b521aa42458dfb1e66158c02c8e9904a23af403e805d091600dc6d486a90a4e37ec1788f330d061524734856300b23a6412a8ee708a6121400f801710aa05e4109803b00ce0cd419e8e231e6e41e40aa81130149016601b82c31d7a0af444b805885871d0418783031e6a0b0c50e456380ba122c6d480370a4e37ec1788f330a9239a42428017051e3b3c75e837f0e820c0c74c8f350a0228f22a4c6a904b6092c75e8e9900b2217c03ec07d05b23cd439e8f3a8a4f009400f8da9021e03f20bdcf770dc613bc3908ea71256092c0bd9109227d13be357854885e31d143a48f7f00ba122c79d405d88a63c746d4803700ba3a8412c8f4f093a3d0c1258e710d2600fc1288ec904aa3bcc00b802505e2149c32583831ede377414384ee8a4f114c7ab84531b523c7401b805d1d42095477982511d92092c73882591e9e121424e8f4305e2215449386930e7a1d243248f531ea20a3c29342f18226377421b80ff851a0bdc325405d88a63c7401b8da9090a007c00b80ff1ce20bc4779826104ce3b247a7849d0d563d0c02e80a5021e044c7018ddd05eb0bd402c405d88a609847648f1d038e392c02e8f570e7a1d247a98ecd1ea10bc62298f1d01fe00dc6d482f11d9209947a7849d1e861d547ab42f18746114c738822b05d209ac2298f1d0d2600fc7ab87370e863d4c7a882bf051e0bc47b744ef81ca13bc7a842f59f46192a07fc4531e3a00dc6d4825f1e9e12747a1825b1d92097477984850ac6114c7a78ec91de619a400b82f51c0621dc07884531de63b2421b801f004a03fc7c3897e90ef114c7798ec91e9e10dc78e8687050e3d5c39e87490c923d4c7a882bf05de21dc0bd8527a27e133c2934563821e0bd47014037802e00dc00f86691b52121405480a7015a32440774037890a19c43348453006e158c36f8f4e8ac7114c01b8e711e3a00fc00b801f1b521214053849d1e862e9408b810f1bba3b242b18e02806f005c00f84851b52029c01b904b1d9f438408b8ed509163af26f1cecf090e3af201bc4850ce219a436f80368007114c0014037802e007c6d48485014e114c8708ba5021e378c24580671cd237ec01b856381620a342b1864a9bc73cc47428de31c1600fc0589115851a158c34851099d0a0a3c7bb50e1a1c23c942458f66a1c312442438f30a097121433886690dbd3dae7b584871e693b36147904b0165123675e848d1d9136a622990e11b52437c3a78ecca1bf437c24b84ad09463c7a870cda922121d3c88a90e0a23318f4303511588a6445488bc489092a36aa7dac46914e1204e20388129b533ed46d450e188a64382165c2cb156e16a455751159b4a444e2508db4a213114c7664da988a644246d48db3090e36ea884c4532212124c24f8f1ca213114c792848d1e85193630e91088c93115422b86490c9a181a2a4c061057e1524059511188a63c6c2508f450b4a1cdc74e4fb59f6a114c8884fa9894a3ea2888d1111b4a123c6d35111893612246d84fb589463ed2887c09d0975278622989e0a21b131c44f510b880e1112884c63b1f813ed622984a9092e3c6a51ec2c31479028e08980a2906f14cc7da8836a20f0cec78f510589de3d6286bcac915aa2d240fb8aeea0973e8c6004a8d951a0bba7b7c28f2095019e033848b092a3762033cdd709423772022c067008a092c05342f7951a0bda7b0c09b21ad3d3684a8b009d9b3d847b78db89d3b3a747a68f2309363d5a762ced91d9a12247624f6f9e46128c7ab4f619ec2371c2468f3a9ec3122424b8dae90eb018415f80b310ea0bba74ece9d1e76121c7b74e9d88ce123c74e4f3f81b613d277dcefb09123bba752cef109123b9274ecf2f09123d3273acf3f09123d826c9cea509123a726c8cd910912364a736ce75091239b23e7d0551e7113562dd87750c2a1f24295862d11da2414483804f129a154c16e87cf07b6135411351038616102429e50ff881a201c47050fd874a10e287dc4310fe1421e35e847a9183202c3bd88c09f7b18d47de4b8f8c462e3a5d1c3c317450ede02d83b6a043108c8434fed878640824a1c4051285209e7f6882691fb100447e470788021c1a87cc06b213543de2088e5b1cf20da287acda9093a370a555c40505b9268e0fe89a2937307ec4dc42cb8b5e16e4555414982920b2a879c869161143c6730839aa1df437c870cda921c2370a876c15303b943a6010801301c9438e10290e2a1cf18a43f34f87880e3e1a638c41118e143962528f24a1bf437c798848d1e9d438e10482aea1c3122c6d950df8932129478e453b8c1a182c68f42cb8a760b2a86ec1bd02ed2d66306860b16b1424e8498ada8b431a6c2d087148b7b16f45db85b31a5d16f62de85a71771436e3cd8e5098ab16c42dd8c5495832b040fc8ad886cb104473c836506c6081472d50d78632047a134c20504d143564b782eb12d5434e33a86670e29345e2e18d16a1a32fd462e86fd188d035e06b802a85970cac16548bb8cca22ea134c20704d1))) (q (q (ReplayFast.packedGroup 6 0x2a402e8e6501de0ad474a82bd141628141e38f8680bb114c75c8671003e192c1468a0b10a22804081840906de14f449b8e94807f114c0898dd7022e3ae478f803f01fe399201fc4531e3e097401dc7bd00c100e60018035006e36a4242866908a6007c00b84a1007202940548117021e044c7658e051bbe00ec75182bd007e39cc12e8ef5037626f44d8816d1f0e03c201fc28d151a1a4201dc4531bbe3b2c12a824b1dea39cc0dd828d137a26bc204844107e60ab201cc453006e128400180351b5219c4334801f002e00e4739803b022e043c04d8ecb1c0a282c07782b5060a3a8c15e8a04807700dc25080351b521214334801f002e029c022825b007603c44bf84531d963a8c00b801f014e101c17f8453003e009407d8e05057a25c201dc453006e12847658ea3007600fc70282bd12e210a4833403f803e386a01dc03512fd00e62298037094200ec77a8003006a36a401c8ea300ba25fc2298037094236a4242803b1dea00e47518017006a000c02e837f1d961a4c0128067007e0a1c147910501c900fe242801706fe007c053803f0d2600946008857202e111c324807d146e03942dc84cf06b901f6338801f02da440c803406788a636a4242801706fe3b2c01a8ddf051a0bdc2c4405d8ce2114c00f81170226026c7658ddf1416050c146816d140100ee01b84a1000636a42428453003e005c0e68e290a9a0174053811700763b2a02ecda9039a00d401b83cb14ea02cc02dc5c3150500ee229810f0226026c1618e04807308ac01f8693041a00dc2508003006a36a42428453003e005c1d1803910aa215c43c90170b7e0d7401d8ecb04d6029c5d2810f1bbe381414682ec8077133c22980370942000c6d48485003e005c0128117014e00ec7ac84dd1bbe0c3c072403b8e9a000a01cc03f0d26114c01b84a1220e165410b8e2900ce3d6a001c03708a6000c01d84890942126c7a24003806a00dc6d4848508a6007c00b80390912126c825825f04ce000c7528693007e016c052805d0676165410b8e271e96019e19a815520f101766d48037006a00e4244849b2096097c001845304ca3b1c12c8e9f10aa21e474e91110e863d247a382bf051e0bba02dc26504ce026c2298ea5037626f422388090b86272a01cc4850ce219a436f845300723c6c01a80371b52099c132805b0c8625fc1ca899a80b736a404d8453007236a41338ee304ca3c6c01a80370c8606ec4e58395137900e622980391d39015e18d84468073121433886690dbe00dc24787431e521cdc7958da90ea23aec01a825f04b2000c74b828f10e900d602e803700fa123c01c80350076114c2428da902f23a943a884371d7500d601b807d092a00e402e803500b6192403380610eaa015a02dc74f00b900d601b807d092a00e402e8da9022e00d43a78057886e3afa01acda9022e044c087803700fa125401c805d006a026c02b817b04aa3afc6fe8ddb1d36192405886b7071207dc0fd89ca806b017401b803500af1d3c0304035802e007c6d4848501520664089810f022e00dc03e8495007219a40bd820106a63afc6fe8ddb1c8e389402d80b10af207cc0928057006a05dc735883f015a09140d5407d807236a4242866908a6007c00b82d900fa029c0548ba5022e043c1798dd71d7237e4771820106a6390c710805704a2399203ec03908a60b2c78f805d05b219246d482f11dc6098412e82551d72399474a86ab00ce043c0898df905ea375a033c0371b52121400f8017014a071c0e6807d0b8616fc03342f18072114c16c805d0eaa0bc2179c453022e0bc621b8eb885970b6401c84530ea605ec1658eb885b300e422984851b52017401b803b0ea23ae40bc82cb886e3b8a0bcc6710cd205e201cc039006e126c250848900ba114c3a887551e8900e601b84890942126c6d4848508a6007c00b8039014e0b2c16c8f4504ce3bc216cc017090a007c6d480a5006e1284244805d08a61d3c03081c7039a1924714807d0a9a170c03342cb80ba00dc24484a10936114c165403980ba00dc24484a10936114c01c82cb859610dc3a78eca859710dc7634039806e126c25084891b521214338866908a600e47a28ef102f3099c36f4039807200dc250848908a63ac40bd8eca807336a4089810f006e1284244805d090a114c0bc817b1bbe381401c80b10586097488a8e728587114c6ef8669003e005c054820106a6393471480571ce6094642e80ee82f736a413382c282f3128424484530e9e3bd202ec05d04a200dc6d48017003e12140538213058605ec0bc42c3890a36a400f8353002e080405380370ce219a422990bf08e21494179859f0595094601b8da904a2099c1094251806e36a42298179086e3b1413282138426122424a8f3c8427114c79184a11eb905ee02e8da908a6045c21b8ec482f3114c77d40b388ae11fa03ec5b5006d019e2298aaf106e2ada030c06109121254774406188a63bd42508ee280bb114c74e403b88a600ec78f84a71e3500ee24a848f1e4d00de6d48453006e017401d90e104ca09646f180611d323a7479290e10e6e1d0c7b58f3309fa1b8c277406180ba121c01d80611ed2438422987431d39018602e803b1b5200dc870826700c2097c00182651bc60a3c02c858b10a9018677384871df900ee03380371b5200ec12f8e8700ba05e4030807d00ce) (ReplayFast.packedGroup 6 0x34c1cf425f8b7a097a132c0132169098613082651bc2135c6ec426589b6137479242619ed2379426c8f3284bf34c469a85ad1775000e326800284bb230c0f3425991ce233a122c63b0fdd085e3c285de842710bc3fa4177884e05da100cdf31d223b7a0e7c0d9055906ae3fe903882ef0ee42c9416d85f216c440841038e9602c207ec4291fe902c6205853c80fb12442558da4802f184c295813b1181000e001801680b7074c090405988ca15940f3403f858a08a201ac3291fd5009624c8da6803f0adc48540038006007c3fc841908ca18a401281fb03fa269a012cfad1f2e41e200fc01f042e000c0fd8964803f007c4f281fb0005007e001801f0c46115c0fd81fd006a40d44d3401f803e3f0431e8003004a14340fd89fd13da13544f8401f803e009201bc4310401009600181fb13d1007e311850d0c5e000c0fd89fd13da23b47f28c40800700fc01280370a46007c31f8a7114ca000c2e189dd00b205b454487f901621e1431e85dc80b3009401b852314ca147c536807d148a016453a907908b21de47a0405993ba040c334867b08ae0554311857103ce1e2201bc037007f10ac40080a9004900de4ee8025007e007c22b80fd00b205dc01b805b02ba15aa0bbc0591512009401f80fd14e2007c2d2816d8c5e085c53687db145232440814059804a00fc07e863f0ff21e1402c80b10bf618f47d685de80b3000c5328059020707e44de403f8c1e1834544803f14d903f601280fd0006040c53240fd804a03f4058863d020618fc2f183470bb903f6538801f1512291431780fd00bb017432240fd8cd219ec2d2803700b61e2480c407d948a29c4317801f0cd219ec22b87f90f122a243bb860f08060b744aa82d30c8a23b42d28a75006e15a202ec7d3120d009600f897f085600944d08c6b12d100964c7862f12d2183c18b9153078a0f2c4bb895f05f21714408401f80ba01f40b6897f21fe268440083350cd2114c00f867b004a1e2407e87771eca385427f898e82db085c02e407d80ba085c03e81f912c901f602e807d137a153c522407d88562004205807d12be25dc092c3c70ec5040e0928a0a80bb01742158801020602a44c5410380ba2004215850d131e02a618d8ff280bb017453640a388560fda01ac6690cf61e243d68786802f005c5418103002e24e45414017802e293c21989f713362f044e5815302da0912014c0d90239005e0e78abd066a028c33b86690052007c00b867b004a266c0d58aaf0f1e1dec01a815f0426050c38a8a99015238b201ac1cf157a06ac557877b0c26266c19a84330146114c1d88c411072254419088e7102e29747dd803502ee2adc3c981870b3d06ae4cd843304b2272c0aa816d0355073e4cd8335002e19a441a80f103ce10643148a19024a0c64549800304ba3e5c0e781d120f209cc23287430fcd09764e5825983ee27da128c4650e961f9a01ac3b10f821efc2d286cd006a2862125c7791f750186314841907c62384030403f8a3e189401f42458006016454940618e22337201ac453006a018454942138052005c20a8212842f1154313851f15f1084e06c908902be07a2100c72b05c903fe1e3840701f710ac18d8440814704d40f380fb139619a433d84570146293c3c4813b01fd028e4cd8135123a17ec7ef81e7157a1eb455787750c4e19ec3348787082207a407d89cb036206b433b80d901521c547c08dcb0bca027c09a80fb13962abc09d8a4f0822070454e86770cd2007c0f381e901460364083871501522a9455e8aaf0cd2114c33d87870eea383c7b984ff1ebd070631380db03e106ae22b908482f710640f84179880e240a07fcaaf0c4615c207dc0ff026a03ec4cd816d9506169433484530cf6115c0f38143157a2a7430a817914ba0eb40bd8a4f0f121ddc17c87cf12a21e4c3cd8817156e1f1c31e816d0396168a0bdcabd153a19dc334867b19221eb40548715155e1e1c3ba8f13079228620bcc1e7157a050c54e86150cf605dc1de832908221eb457a417795062af42d286690cf6293c3c483b10eee0be44a888170f8e05b41e18a1882db1b342298ef91dda122c5498523013a12f20a1c627129d049629189e0822f1dd407740ff81fe040e18b8a1881ff454c1e58a1881f7000c5498059133503be1ff882e8167100c7e2880a816318a47e040a9957a1bf451b40a58a1a1f6a03ec31b0889019e1b481d106c5018604f84be806f00dc541800314ca188c314862714da25fc291805b00bb1434538405b951229d401b8a830cd219ec3c385bb217501662298523221d00fe22a84c48073148484c40378ffe195c29080d5000700fc01c8003006e1d4c0bd8394806f00dc001803f0c92084a01fc037007e170c2e389ca807f00e401b85c30b7e0d44557403b8c7a166a01cc035006e016c01c8035007600d401c803f006e000c6d4848508a6007c00b84570b36149405281c1016616fc53a403f8c7200ee7da8a7a807336a401c84850cd219c436f825904be000c39c87450e9e00ec3a98035006e114c7368ec51cea3d8c6c9828f00b20afc546403b800600e4229874f1e4500e601a800308a600e401d803f15061924791403f8b8600da01dc03908a6005c242801f1b5200dc01a8003007e02940538f1f079600ea01fc4531e3e12143388669003e005c08b810f02263ae46fc8dd7007e)) (q (ReplayFast.packedGroup 6 0x36647688ec30062135c023401d840e0814100801d1d563a246e58f8f0062014a00ec83f05d6204200ac4170aba04343358015003a19f401181570f12009c7cb857d0ada400c1f5868b020a015407286190d2101560868673040e19f4102826901363d841e1826d0f521ce43f8402782ae192c335867d0f1206642ae810d040e08140138691013619341364027802a0074013867d0046187431d8619059a19e42e880548c9b043410382051d5e3a2c7708dcd040200c4029864d1f261cbc7c8470f92f6256c0fb89608d5b20bc4134417883218a408684170cd6081c33e820500460d1c1c0878d0e42119438787431a7a026c136467181ce21820d8c1b10c3a22644b341b18aba20da086c1b106320c6c41b81b10eae044408683190612280c509831b141219ac33e89cf0d5a03b40fb8fd90726281c3c489a9039a19c41d88df68eaf06c418c831b106e1d5c3a68b288eaf1d5c3a08b2903620c6418d88368eaf06c418c831b106e06c418c83091406284c4e780ed003a008c082831513fe14943ff811b0eae20b450d80db0fde3842356c1b10636217420886ad105d20b60d883190ce619ac33e882d0c361b7c3f287df0baa104c3c6482f905e20ec4f9483f950a1bf4534483b904e26e40fb89c68453104461e403f845200fc7b884a51b8120de50489cf03f62852417c9b91345209e4ec89b914fd20464ea81fb147d1fbe37e8a108c9f185c29085d50c9d1f56307881110151e3e060914c8efb103c241476d8bae1d4e3ff82cc893b3bb4787849d1e011aa621886a889d725444ab8285115e23121efc3b107fe1ec482383df0fa906c60d8831712cd06c60d8896f0d061a420d8c4eb12f610744ce82e912c21a440fb861d12b63eb40d886150c32261a0abc41102ad06c64ce897303621d461d880ee89d7008c3fc8060845f1854263822e89c71bf42714175817213ac0ba456583ce0afc2b288a28e8b0bf47e447258c1e1ddc82a82f88e43106487347118d2e1a543ef46f19fae241a1c7c711071d1b8e28f8f3e89e3187c27844558b4e115233bc497222d17fe24e8fa88b2b0c5433b420b8ff217fa04cc20b013113be218859489db004c277437387e60dca224c4ed08910a5e20082968ca31f244a1447f8c7a136c3f941ab8c7a103421581aa88b70cc43b741ab8ffa116c0d542098ff611fa100c2010ca210541748209040a0ab406c86e312dd08061748651040a080410481ce882f105c378467781ba3a02100c6770e420ae410382e90d22410410084150c3a438c399833e8e4319dc3908691040e081417484150c3a438c0f6874312f625844b381f7205609b40e6895a8e43082410282e9039d1a2639b87f684030ba41008e13057a3ab233bc4090412082c05141578792055a0e7c415039d19464ff855d144a194486a8689135a07f41cb86768d130ba42ae8a250ca243543908207040a09a404d83c3079209b450f86cd0dba28ac39289d103f61a2433b4725944228bc3cd85b50f8a24f4124856913a1194639082e90aba28943928a2113a207ec0fb896b146626b430e8a0d143e0c84292851d0ca2039c4308a2e8e4b27442ae8a2503ee25ac4d683c304d11c862ae843714491c0e1d2832120e91bc638890e28dcb106480546e385d21a2e10382090d15094620c862904a11ade3a3875107c51aae1ad83d08d5318ec3fa46938e661d34171469192c2265c0fd897a8d1710c448f46898ba221622c5c3bb0b15055e105820502ad1a0e31d8b5086c3184c3ba85ab0f9d055e1b081571f3d19fe190902e8cf7183c79c467794660bac51f42bf8ff611920bdc62902f5080638b820105820afc6f7455d88561572278c51709e11936770828f1d15192e32687770c9515762058fca837712742ae41b1933a1ddc4b941af835e06c40dc81bb1b0d06be33b8d9d035e362233bc1b7035a38721f0c95312ae21ac4578fff07c210e2134c09b04d119c65038777143519a620e87b08c9b29443bc8ab08c971dd45244603864240ea2ffc7010bfe1fd42fd86030fca0fbc37845ff87d60fcc3f285ff0de119261b790288c4b1e8c24c45958e561fda2c5c23320391626574850d15cd15e688b8da48ad305cc1d4879b08463e9a2b1c7c90c26088a2a6c4e10be615522a4c5bf08b218442ad453d85d6415a293c61108b2139a27fc825044d116e22d87f289ef04d43bc855689df008400d836489b71e8c3ce82c4898b18ec401842b0fe5126631e87ee89131fec20987e288ff18ec30d87f308b61fd2238c77707621f3a166c61d12450aa6473884885470a8c15483f681331aec3b682c4811f0264047802a808f1a2c24f82cd209d000e05a80470005116e36087e50dca0b2a22bc06f20251156295862d0b05114e24187a888931b9c223c0b90245000e001868886cb000c1b24441800643da214c0031cf10e7e0018d8e872b000c81943898006396a1b9c00309ed0dbe0018cd886c7000c44e435d8006359a1a9c00319250cf600188268677000c44d430580061c9217fc003122d0bde001870285eb000c48942f380064002065c00301950bc6001883a85df000c84042ed800641f2172c0030ef90b6600183728597000c22442c5800619fa015c00300550b0e18482e2856b14ac157c6131181086e00182b3055e02d410d426b87ea0fbc1b040d78006033406b42678006) (ReplayFast.packedGroup 6 0x276c4b186230c1e237c8448fdb13c6274c06085778dfa139a28ac60d0c1e186a20bc19500a62ab44fa81df03ee18d40b48417150223bc4cc862308de04d47ed80c1081610ac02987ad149a422461e8a351536145455d87fd119a11943f2844507461dc437982e90e0d14563e4857689b704348a64195832a014c225844f13ea18b40fe860b12c6276c46f89e309b6185c27084df01823f644fd86fd0a29185e02989f50bc314344f344db8896114422688cb119e237447384da8b5304d40a144db8b06066c2aa444780a60e5454041ad80a627d20cac1f70c6a105c26d88ef009e014c22581f915022aec0f387fd026a11943b8838881eb112c228844f0c91014e2f080f514de03d44ed8647150e26ac28487fb0c2e06b453c805314c616a40ca80ed147610c435486810e2e1e4c30f4195835a03d453c89db0c6a191c54389ab0a121fec30b805314c616a4228844d089e14143eb88db14aa3f8422381948c8f03d432381df13b5191e07a89db0c2e06b407a8a7900a6298c2d486350881185e07a85e114e6185c44c897c8c3f1144226844f0c66140c4208580811f1144226808e8bc306b4029861f1006220c2f082cc8c3f200c166861d03521726323861d08de1ac42748175000d15de30a82f08a2b20544e941ad8a2a14240d686390c3a318a28ac515035a15dc2e485a508961144227861d0d6211bc06081350c3e2644324c61104b3138412c85548c3f1bfc0d64515835a18e430e8515131214946314515835a187428a461b953e237c4cf45158c72202428d86548913112c2288488835b03d44be80f50aee172453981ad150e184c2d2845108961dd42a988e712a2145453587b310a6289a28ac0f50aee172453981ad150e184c2d2845108961dd42a988e712a230f41fc87b6835b06b428486390c36429a0d6c0f514de03d44ed85770ba203d44dd85c914e61694029844b089e077c31b8441150e186c28a86111fb206b406088cf09c1181654a8351137d1756225844f0c2a227c43445778c7218745a642f188a211342ea42b18ef20e2207ac2b10c320bc454f89ab0a1203d2178c6190aee0ac43028a950ffe0b3437782f08c0b16fc1ca45e98a9e1eb44e1457780a60ac430c8a8a85630ac43a942458ffe11ec3ee8244899f112c228880b095f1dec83244478f261602047c08f0cb509163938244856312bc26782b105e31ffc02982f10e4e11ec225844d1e450bc630e863b048a1fd41f5842f03da07bc33a8447000d0ac625785a500a61784506839705620afe3ff861d067e18ec15f83e31fb2235434d87010e6611241788244895f16942e48397099e174410482b193220e544cf42098c3a1ffc31c82bf07c61a6c38082f5048a1c9c1008157208a1124091904d02f506b62258451089a0ac44738555026a04ec0d6891d095e291a0d5c5770aa903d620c861d0896113415f87fb04120f8c7918f2f0e66091436387650f5206ac07a4053872e014c4b145d5811e23bc2c145cf90d21bf42aec953056e139a2acc6f30e4113c64dd834714e5136e31a81df08a2113c2d6856311de105a029c053007111fe1138fd4872b112c22887750c26419462040538b4a173c2ea85db00a60e52220c6130881014e2d284db009e11fc278805303ee112c22882bf0ee2154c308851594d6277c4be44f188fe17540fb805314e511fe2e785d509b6013c23f85a50c6a07dc27886090ab22acc53986150a2a2a522acc60903be114422785630c222a1c54f85158a2a06a2278c63503ee013c0ef844b08a2023c3e48ab3150e155409a871e88ff16942258451155211fc55c84898eea184c2a9447f891211fa26dc5d50b9e169447784db0bce105c55484898c222a5c24488df1325136e2ea85cf09b618dc31a8aa089b723bc2d281df082e2aa42208ab900a612260fb8a78841310bc104447f8b4a112c228825c8883112c228844f0f921dd421ec7610459105e228844d02d2160a1cac1df08a2113422789c5138618d41ca88ef0b023ef43c989b5032a13143fd89bb139a1f2462086130fb10e560ef8451089e158c4e683950c2226fc4ef895c872b113c2288563139a186c027844b0aa61dc43bc848913650e262ac85e90ab5023e22784510445002621680088047176430f8155171e008c21e85370a6a06c4068808f0da6130a1b7c41501b21d121b1c3ad075e0ea45d04353828e099a182d02906090cee0dc8da0860b12640c841ab8d361b9c0184015802a06aa17fc01508fd000e00a800285ef0054324408f802a023a17ac01509b5082600a82088437005410d4267802a099a06bc01501ad0bce00a844085e3005482f42e5802a0e5216cc01507110b2e00a836e858b00541b14269802a0d4a103c0150675081600a83048403005417f41b1802a0bda0abc01505e9043600a82f281970054065405d802a0bc202ac01505c9014e00a82d8808f00541654031802a0b12015c0150055009e86787e2804713c43028ffc803b183c2e1862f0a1e017200ac0150aba1ab41cb855d0e1d00560d8855d021a19cc33582070cfa081400a87f90ffe055c3c4801d0c463e5c0aa856d07d61a44134809b078609b43d487370fee18042b8401d836200543ff855d0d2206c400a87f902ae192c335867d0f121ffc086868b033215741038205013609b439b874f0e863cfc00e8e5d1dba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x296c18f8a17072b0f0c3e5422380a60e8c1d683b1076a296c5268fb9139105de00f80a902ee088c20c83952016192a1cac39502ee007c054822307cb1fe41f184650e0201541eec7270c49088e28a83dc82ef007c054817704460f7654381fb13f5088e486899e82ef0e54314801502ee07ec0fe89630832277c4d289e31f2e27ac2f0822282ef0e540bb81f913b505de0f381351fb2112c228844f137613c40a3855513b6238c0ef8631044e25f4133818502ee358a1cac01f07ba0e5453c43dd803e0f92054c0a907ba29e41f2c90d13250f760298ab5072b07ec4f740a58c5e0292054c0a90c1e1f24228844f072a077c31881fb044a25541ee844105f2243453987ad14850f760fd863103be25f4220840b03f226447cb895c872b02a44b183dd13b60e544f583e513c6279c307862f0a1a19143ed890713a6253406c82f918e2275a1f2cc7d03fa26921eec90d12c502a602980a913e906563d384ee8153014c05483dd03562a044cc819503ee27221eec0530152111c55689f51332014c0548a81083e18f431180530f5a1ae45268a350eee11c41d880ef0f260bac2778a408153014c215880101522662188c2f905e3252c1138637154506560298c7d0a9e0652014c3150051097643482eb1f61088e306844b089e088c83b84e08447112c22888cf11ce0972047c62f0a09007e029808f003e266207ac0530896114409a81550aaa2ab200fc01f0446023c17889890622079c09a8155132241dc07a42f1933e06ac178843d0c5a2624188844b089e19143ed890712da093c20a893509c10d16225844f0aba41b2188c50d13190bc64cf815302aa187c4c8419585e22ab2047c223003e014c0478351068e400c2be819503562a7c3068aba8357014c307861515350656060805308961144227819515762a6c4fa8a350f92077c31a86fd044e232c273419581821144227862d032a077c32487c903f6089c46584ce830705fc0c18266832b06544fd408f803e088c04781ab055206b44f581e71fb204d4060844b08a2155447482b713c60dc44f342a980a6192c5568611153506ae02982a90c12179c2f68d491f5a06ac55d42f1882e2932154c9eb13f6065442e861a832b030406c844b089e274c2e789e2811f007c111844b08a211340ef8635011e0bc43258503055218141888a9f032a44e406083450b0623bc1278371154d0d1689c816102e6297c05883c1022207520cac44b08a2113c09a81530aaa065452988e911d60f741f282b7103612243bc80f509be0a4c1a2431185e2192c22584511fb2079c09a83530aaa0c4447146058a06088c00f82f10c96023c0cc844b089e2acc3028fd903ce03041a983111196139c379880707c50c4631a81df08a2113422788dd044e05dc2c142a9811e0aa4559883514590aa6178864b011e18d40ef844b08a211341548fd903ce04d41a98555032a05dc83488e28553112c2288a3900ba0c4406c80b1023244e452f80e7026a408415485548a07088c00f82f10a06192e305860d1529140e00f822305e2023c0cc850311c61924225845103ce04d42aa81fb09e1140e178808f0c6a077c228844d089e237411385830a063f6432445038a06079c324450382ee0d4a244c50d154d05de225844d02ed0bc6047863503be014c2258451089a113c55d8aad15363f640f3861106a604d42aa88e311ba089c2c181779ae607cc0378d60811f18d40ef80530896114422787c909123eb442e8c910c120304113808f05e2232c4a5879302c205cc0bb84cf03f628d42bb8a9a899f112c2278a270aee29aa0bbc17714ae21a451144898f9a1f2431a81df08a2113c0d58d49099e089c17888e302e6122452c831b016106ae0298aad03562932111c01f00a6189c2818c7d11be036c7d68fd90286192c4fa8abb04462ab452681df0355192e09a864b13f611444f582af13ad192e31684cf0c9307ec54344cf83be07ec2674503803e1b9421e85030c8f0d444b181fb12f9187e20b89748a07140c4f5850313f6153c30dc41713ad140e21e899f03be18b42a78991035625d2267ca730356290a21ec0531331105e30984ce8447014c3198aa283571f242258451089e184c3bd843c832b112c228844f0c1606aa00fc01f00a627240ca860d137e183c37289cc832b014c4e4862d08a2113411187932116105c4e6844f08a20654477441780a62724226845104461e4c8458fe1121218b420c8645082e27020cac7c90329088e02989c90446273428187fd0c2f26ec0fd89a48a07014c4e4862d134a140c21581fb1375140e1f186f3083218a4225844d089e1fc438b89c1082e140c46c824f03de257426f80db137d105e02989c90a1a402c4df4223882e26d43e48053139218b4228844d0446160c0b989a4882f1f2402989c90c5a1144227841702c226940ef81fb044a26ec4aa817705f226ca111c451089e23bc0cac1950445105e02989c90c5a0bc40cac1df1349007e30d8169082e065400f81fd13b5007e0b4862d0896113c30f88df13d6278c311860d1fb6030430b801f0c89187e0b48962803f007c270461b832a105c0fc844d08a218b42c188ef049e07f430d89db0c3e237c4b1461f93c63f6406081e7083218a422684510c5a160c477824f0aea014c225844f0c1a139c37987e7204e35dc6ba82f08c37112c22789eb13f6) (ReplayFast.packedGroup 6 0xd8c310418983160624015430f84320c3c7ce4621876a0ec45cf461f97560ecc66b461ba14633a43ba8ce28c2f171455f45618ac22b32302cb451696202c59345738bfa15ca301caeb15c6310457845e98b762baa2f3c329074117863ba8556804b1b442ff80251e35175620182dc8b3300440af817a842306142cc40cf819e08422cdc1850b3601a40eb45cf9a4a347c4058cde8b93182c3068c448b8f174c73d444b8ef631121b8c41508960dc22d7c5112079112e17e827b0c7a10c439584ef0f3a1e8c2254599830200aa2bbcadd03f22b122aecacd03f22b9a281c47909750dc640a841515923e5c0718b59088e140c1c0814910ba0304067802b06e207ec5758ae715e21dd479c895505a6117657483bf8c5e14344764371809a2d642ba8b1712f22d045a28ae316961f245a183338c62077c076850d098e23b4482890711ae089c12785070a0a14b41b8871b0e32117422c83bf117e0cca281c38f082a2b247cb850303f62bac56f85bb01c62b9c5788ae90aab18bc28687d48a0710545648f9701c62d142dd838f15c618c45938b4516822d2c3ea84f18a1a2d0a274c5ef055d0e9e1d3867e859f16ec6994241859e0902051c12d0145133e165865c898b2f2c73f8bce897f283421344898b7e1de43e34409826a1c0a14ac86707f6107413b829520b9084606f802a841f083c108840888a710b447c44518be223b2227c2fd1fe1113622c84e08897081c7f8874485531b6418182a90e15111e20a908286170f2c1859024860f0c1c49c444190022d3a131c63104c510260d0823086271024189443d826600aa00fc01f0d4d067e00f819e801b007c0064231803e08c21dfc01f20d5090600f82408343007c0d04311803e203a14bc94d0f9241b482985ed052d0bc6689845284c718bc627420b8eee1d420d4c20b15da0bc41888b4703f62db40d487fb04c506a658882f103522bb41888b47068e2d9c1c08b2f0ef20ec47ec80c103ce04d40fd8b6d04160ba440283e30de60a72188c20b062e2bfa178c1a915da0c445a381fb05e22db2188cb6f03520d445b387751f7e1e2c576820b10020c1c58f8b6102020aee0768e1483532bb456981f703f22d1c5b6871f0d62187431d84e9098a200c0d482cd02ea172448c860684170aec188820b077e109e1a382be877f0aec506820a86230aec10582f195da18ec5068b2f0c3a2dbc3ff86830ca62c7c08085d716c22d9c3c580ed0ef63852105c20b168e2b4c0fb8aec8417082c15dcb6d12722d1c0fd8aec8447109c1df90248417102c3dc41ab908e21240d3888f057505761eb839c8263099c83d40f58c4201543ef40a98a720cb2029c7230415007e1118053003e02a455685ab156a18f42df8a910b8227242d280f51576079c1c0814713320274220818508f210f42cd876b0b3d03d6111805301ea2a041118053085602a4556801f0b822724098892d149904c6029822301522ab430987c913ea077c228844f062103d6029822301522ab430987c913ea077c228844f05e23102054c22300a6007c07a8ab50b6e27241a88a8102622aec0ae8a9b035615f480180c1015105760298223003e03d455a85b7139216d40118a908263014c111801f01ea2ad42db844681eb014c111813102ba2aec4fa8aa30c6e03d20aec3470263088c02989c913ea112c0988801005904c6029822313ea077c00f89c90b8e2a4431e86230a66181c2d28a5b0846059c1d7844d081600542158abb0f92240409a815d149a0c843bb8403068621fc12484b70c0609d43c983f70fd6166423c8130889b088c02989c913ea112e0fb8a80888f0d1c4e4443d80a6088c5568a4d0ef2007c2df8a910b4a112c22684bf1e4210f43c643f9882a03640f842a9812e3fb4046802a81eb014c11181df0afa266406087c900a6088c2258451089e036c06c8a9b035603d2111c01f04460aa41fc8489088e140c31480151fb2079c00f81fb03f226ec278897d06a616e423c80d48913112c22687f91e45038606880e1005511061338fd8887b1a5c34a872087f316ec5594345818215f2154c223003e0aa41a283470b622ae21a2c7810553171431189cd0b62271400a86168447007c15485c504461eb430787c908a2113c4d982f9129626940ef90ae8447171411142a98c1e1f2400f8451089e19041a2894b044e077c281860f089e11443e4801f0c820d144a5822703be0aa40cc89e30f0231f422043458c1e0d141a88f9702aa0fe416e87710ada10f453c8cf90b5e298a21ec34502aa183c7cb83f905ba1dc42b682a903f6278c63e8cf9099d0d1621e82a98c86190430787c90896114422782a90912089c46584e101820d12244c6430552077c2448502868b16ec2be8a2d102a0d145394515882a23ea21ec43d0c62140e2dd89ea887b066430787c908a2113c2dd8a950bd2292c4f5843d05f1111e2d88446899f264c2d789828913400c4e940238a2e008a220c4410c8e2572223c5bb155111064c985a7132110f60ef87d8882f054c0a4885d04ce061404381d6868b07ec4f542a98dfa1752111c5bb138506b620a8830815302a41a241778632150a07ac227146a232c2bb40a98dfa28d200fc01f00a602a40bb8abb156a06b40298629002a2a0411181f71fb2079c4cc89c9026a036c1a38fad155a0aa452680f50ef223ac40d870320ea)) (q (ReplayFast.packedGroup 6 0x29462e401983fa006210fc7710ab20a9a00cc21f003208f47ec80c1002a07e461a85b30c5a1fe41f186f30d3a18343d08644847b00540fc821f003230d42d9862d0d3a1b2a112c825044900660fc823d121a006211ec015047a18b42d981f9121a1baa11ec90d035105ae0b5816915c1087e0fc881505f62b8c00a883503f2036461c8c350f5a087c151819102d630cc61a85bd0c7e177c26a8dcf09b2391210fc0cb002a07e461a862d106a1eb42de860d043e241c11e42fb902a07e45718015211220d46068c351866005c61c40cb85f610c4737827b081e00dc42780f701962a3c1cf42a383f2307211fc04b09a9087e306833901b231c4216852b129a16cc31680150c7e0c5410f807f0de60b6c1ed81f90ac6131c618421f885e103c1948e7701b20c5411082cb18e209ac1fb827d043e0a8c1ab8593203a399c11f866f0f0e0d921abcc71085e0d5c2ef81f104c217ec3c8873d0fed10b60fc8c32867307e461c42f18d820bc2186c281085909ae06c830d077608647e1826b04fa0b6404482391169063e2638b4280333f64874801903ce00540d4863f100e119481388070b66063c19c8e5302d62b8230bc6930e7a0f8a1b7cd2d10d2328200ac0150c2e0dbc3588bb28d230a041f7862303e21d1407c810c8b8b14cc88c436f83fa185c00a817a86c70ff41fd8b06802b185c00a8ac883cb1c5c2d14015802a18f42e281e50c2e2df418486e70cb613bc3fc879d0f462e2c1b78b750dfa21a41b180c116e6110434886c7814a0cb2220c523013e04821b1c953056e255415386c70e65079600a844103f618c42e2860d002a18f42b0819509de196c3ce87a30ff20dbc5de8b9510d22554169823d03f62ef45d58bd50b86188c3d681e512922e841b187008ecb056c3b287448e530c0c3948fe88b8b171400a84418c7a110456447a1920e093c3d04789a1e62d2a216c42d20fd17160fe85c48cfb029461145c5802a185c0fc87890b8a183434e867c8f13241c4a6863d09de196c3ce87a30ff20dbc3c48c388cfb1a5c322423d8d3a1912102c309085a105413d80d91f9219f480f8207040a08f23d0c2a718611e264348bea8ed7056c3b2c14f0ec303dc07c802a8eaf1164445436f840e0dba3a2c42d06120b0c48d823b02191d063fc865a8d9730e43ed8bea842b0294609419f833e0c9410a4617802a158631e8440802b00543a2855c80bf1b2c17c401580be1d1400a840b06e218f430b8ac315ae1bf463f80eb0202158439a87410d1a382230bc1f915b6185c57880a515d11d463bb829e8e8b243402f47338c1a0b4c16888fe8e330a9c602470f814a3012383c5b90fa90ce6403840d06722b02380c13511251bfe2868c528dd72bc456d85890fb51b9e2868b828db3103448140158c520052369c4cd22011b4636c826c8d8f17145c142218e1a0882348c5c30b8a2dfa343c5c50b8616ec5df4131802604c2117c7c9045d19ce28686908b5b1fe433940178b5a005a2c5c42d0b1519461d8865087c30ff41f041bb8d0e06ea356c41d083e300a02fc6ad00be07f4358c1fb1701055e3fc805302ad017e356805f0a1a0cb60fe81fb1705055e20986a702ae17f43f0870904020bd419642e785ce34742878d1085cf144417346ad8d3a017a354c86917291a7634e81f9185e143461846a78826055c3f1469d97661a662868bb48d2f18bc3188c308cf318343058bc48a7b104c3c187e089e30ff429e405f80be07ec0fe8ac917022e0c5bb84f1171618845c290890f5a2dd45bc83b104b913c641a8b7716ea0bac1fe8b830c5e2e0430684f116f60eb482b88ad05a619141f290aa84bb0ffc12e462198823f941df405f8c4242cc02f8ac90c7a00b478b87170e7e1cf433c81f9186230bc61c862f0b8a1f6c3228beb120a036446b811d01ce1a4233cd0b317662e6c5da8bbd16fa131c31780ed0a0e236440c894d12160be432286791741188602f8ac9106a13c67ec84190c5210bc31e8f170b2e17e42668607090614cc821405f9592017c0fc84f1216630bc0fc8c1d187230c41d785c50c5e1f6c3228beb120e105406c9089062a013c4a681e91866188409a87750712414426e84590de630b403f852306ae374a278c7f900be07e45648697185e42cc0fc8c1d187230c41d785c50c5e19143ed890717d6013c4a6841501b2422431081e9186604d43ba838920a213743798f0b07aa375202fcac90aea2ecc5cd89b717562ed43068421098e18bc278805f0d2f18f43148fd907c6119434d8449208a19ca278cbb50c5e2ecc2638bab084218344db85750ff2017e5de87c916fa077c07684f117aa2edc32287db0eea24144838b95108a235c027894d01b210540fa850520a207a402f8135066613741c444f18f92108484487ad172a2e8413b8869080a423a0bdc1f9185d012e2788b40809303c4025804902f51a563d58f7a8d2318bc414468b8db200c2340c6950d31168e31e8f168a7317f42d1445b8a721e8422d421b85de086a33fc06d00c609c233ec2b30d3a0ab233cc7ad17a919ce02982f500621c9c24c466b895a12846d3465b8c7a2d3a32ac7a707391936572850f15d1192e31e84ee832b18f40ca46498c6218bc574408384f6020a323c41503d9187e37580bd0245062e0c5836386c6187a320c73d005918962dd8cc28c43303417c8c388317) (ReplayFast.packedGroup 6 0x1561cf80478db20154023819913be329c1ee8cac80ab011c1a38054822b03dc48d4111865e052c42d4055921a011c4ef805519ce33bc2e3812c80ab0444023819913be015408a83210802336c7ec80c90182079c09a86290ff2014c23283e302461dc446a86f30686080443f88850ece0924435911903720f742a38ccc83731a9c3734111808e277c0cc85130221045668083dd1a0d015602a8046822331e41ee8c8080ab0b0c21640478db2106461e8541028a0444023805508323f641e887f90a4e1a4c0838728808f044420c8c3d0a82011c02acbe503ee31e2023cfd9019226040f3814507a21b6c02484190c521fe4029846507c6011c02a810d0daa022434e404780a61fe446a90971f8e011c36e872f09322f0c2f289451c7904467ec81150222094420c8c3d0a8205141e886db0ff2014c1f186b70e6a0c141f28059128a064471e81b91b150c1620c862911aa011c18284990bbe25140798bc31c7903d63fc805306ca03d2392c2eb18d106de06b84f4834b02742ec81dc8347068c0db81a51b19068e6d081a31c7d1c4604d8fa48e0316d439d43d987b22072375c5b709891b9e4868c368d9718d431b8d508d830ec4636469d87a209cc024c4190c52239402446179f7a40dc81043dd8c2e0f72349c7f90cba149c35d8fee8c2f088c2e3c3810ff20d1c20c846511aa149e029865d169e17ec02345138c5210640f68fd906a603e42cc8551046a1a4c1f142c3861218a420c81ed1fb20d4c04380f90476047c30b82c287bb04b4111429d8e0609a644088a709e103d602987f901ea01543848513040104b60968c09025a10b43fc8629070210641f181ed08ca3f645fb8c2918321bcc09a877101820e941ee412d885a09a46468cbb00a61fe43148347070210644c083e303da11940f78cd120de32e446886f3026a0d4c6678771025a03041528321010e131c83a83f7053a21fc44282e904920adc63485270d3a03542e3856919a509a6216826882af1fe40ab426980a61fe47ec81e7068e0e041f18465018204d41a986f30e121dc466d86c104d23252360c3dd193632c46578703098e03b443f8885108a0adc8108527196632ac17a85c687bb0bac14e415787ba055a216c42f0ff21b021cfc0530ff210b43c887a5073d1b067ec8347070210641f18465054a407c358c7090f1917861de85e08d57060c0ea46a78ad234d234ec7ed008e1b2435d826c8d1b0f247ca467f874a0d0210dc67f043519be0f4813510c913b642e84ed21da3f4c064864f810e00aa2f0c3291ff116ce060885c86230c4441045138596144a2bdc7c70af61efa285c50b01a9161629585e088ff14ac23f456188b216fc7e885268447088c2a08acd0ac22b3c3ff863b0d061bbc32781010352035412284690d1a381a2b0cad10c3a1ffc341833f0202148406a84590d1a38022a0c3970445118637e846110d1110618c844088c324944a9444d883a082a21bc63316a508960ef86350b5614ac112437d8c22131c285844c85130ec427842698a8e2cdc278422395aa2e241348289102a2f1c134831b172e3f9c1118ba8866f21f44504223880a1f240ef87770f66252c4ab824904462ebc21183210ad222845e782770ac22e72111c22317250a26134831b08c22f42134cad517262eec19b843704d2036420a81e921122f345c48315178e0a24220812908b22f345e885e517861dd479b83d31dcd0cde1349089179a2eec5c4841f05122f445e386151776161408b42db88d238d2134cbbb17120a245e88bc7172e1bf41ff861505b6252c42282490a820cdc174843705d62e745c98269175e2e243958acb0cba2f3c4a2879320420df4073822b058509a630a82db1296077c395826901f205022a0c28917a22f1c5cb86fd0c2a2eec1ff82db12a60adc4a58b8903be1f2419b82e9086e0bac5ce8b930b3209a45d7833917521eb42ae8bcd0bf61dd42778bc90f26131c31b87cf044e2f0c2a084410b2f03042734339883e077c190865084d310c439586150f9206541198141179e2f241708633098e0fbc11382690a562f3219bc28917a22f1c5cb86fd0c2a2eec1ff82db12ae22bc4a9886b1712107c3d8843917520e8c36d8e2f0822120c19487ad085e0c6413a8bcd1f9e3ffc2d080c11d82110422c812885130e3c56a85970ff20ce45dd8baf083639641848b9707fa2e241f1862903ce11940ef81350ee2251c3558eb71ae2398c1448b93119215745d48321066e1c0a2ccc30901f2154411a873d05c5165e5cb8b9d0ff22eec1758277028a396427888a710ce0f8c7ec86f301823ffa0a2c7f9028916165dd8e591c5e082c1358ba88ac7185444942d58e2e084a117c2d5045d0b962b182e48af30fbc1408d3c8abb104448e814d0ab3099c0f7420987ca082219cc7f9067114f67938f67094636f20bed01102fa42c2266d0ef21be15e21c8c87d096d0d761c8835c828b0f8c384838f0c52014c20c842f085a0a8c0a243db8f361c92072c0b701c905ee00c83db03fa05ea216c7f900a61a9c1b2c66506c90f6e00c890d0ab90e7e3cf82cb040214f21b2c72705ed0d5e132909685cb23bc2c241f185b207c20a2c2f70e4e165c1728201203e13342cc81448673014c3958b4f0612133c2fd87090e221d6217dc94b109a2542084c1091fb10a8e02987f9099e1c243f2423d989e))) (q (q (ReplayFast.packedGroup 6 0x135447784d307091aa63d686991f5a17ec19a84e3194a13bc3698ca10f260e8c46983be8c57101437886448b7b1eb41898b4516822c242dd804b0fb515de203836103f62d2c07f8d0303f60c4c6928b4b0f5a34cc2bb8fbd1fc224241df8d2c8aef0c4c69287ad1a6621740608d37082e34b42e983bf01aa094612889068a3b41545554407866a101c7df8f9b00310fc62de86c88773217406480d301fe054c2088d3f07e210a407c8087077207521b0c1fb03f2147418983810f5a00545d983610295147621587fd20190c363158433075a15da0acc3c908220ca47f6830d1f5e0564015423782a60c241e4809b0da607742ee86dd0a4608dc354851c8d8b105c85e40ff877a03fa10bc72b0ff2085c87d46bf8e9a1d541f145778c5e15dc2778c4d0d2e314c3c986c48acf159c49b86bf09811ca62dd8be28daf22ec3ac407180d601c2362c7750f9d1aa62e9812709790ee636283ef0d8a0ee408c46998b76328a07ec3c701f919de3548bb28c4b00542d886248a072e142d38b8681ef022c28140cd97022e2c4348b74817f0a0407b84cb019a02fa131c62d04c5198e67582e2846b022411a807688fb43bc26690df0cee444a221c4931e9d0ee61fa8662846f08dc36b827080330064228422f845e171a196c17321b5006600c832d080e10ac40080eb08860c6c1dc900d0aea064431f847d20922b1c56b87ad0f36177c5688e51078b1dd433388891c9d0cb619681fb00322b2411487ad17660d862ba863f0bbe2edc2d88361177a1a6426a43618aea1fe41cf8191175605cc729432d80320cb41e28b72865b16c42ba863f15922df411487ad1702177c5c2836116f60e7c5c5862106590d863d68b850f360eb41b08b8b0ff23ecc78640198032101c0fc83c501d60c6c56c401983fa07e45648229003230ba389c79b1cad11461b78451080e240c0d446d38292054c42e80c901a6099c108808703a911461b78fbf08a10246048864e8007000c0ed445186de05e400a840706e23f7431381ed080e10ac400863d20721b4c22143c5880e0f121b7c157062603ec22884e30e2607ec0d48c91070221745fa836f18b91c4e00c81fb170d138e189815708a2138c0d483811a6e32446398ca5217a029469444e380322ee2228c1570626311c0fd8d2086df0304230415782ae07ec3d681570c620c4c00a841102a607a41b784510e6a104400a815303d20e040a484e3082e099c2d285d3010e061406a81d50a220f243ed8c6089c703045848b450f121bf42dd895500961cca228c411002a054c0f481491682099c043818503aa0f2463a436f882200540a981e901820e045a58d251a66105c64885d301aa144481e8907049e25341be836e82af138c18980fb0f5a11440ab90b7002a10440a981e90e261ca439ac0d906e11ca6208815303d2030420e81490e52099c043818503aa0e8c1e4825d2192045c5f94729a18a2bac8528ada8e2710440a981e9029231145738c411922099c4ab8bef010e061445781d5074613c2228c157216e107400a814918962bc4208815303d21eb420b8c910182099c62c85d317f2021c0c28c4307fa0bac0ea851108b20e8c21c88a7115a093c169845109c1138e1898c2f002a055c61c8ae3082e31cc648885d0ba630cc5f580c1185a144422c84e28dd7170c68d46e784fa1a1608e881f024118960bd8b86862708a418945778c1e182c62c4327a07a0352189c54f1591090e3b9852d0f2a0c9c121414b82f62ee207dc0fb17f607ec65b890d162903fe194841102a621740c1814a81f715dc07d862501fe0f1c2a78351163a0c4c2dd8b190d0a2c1202bc80100ad189607d85770c4a07ec639854f180e300c3108c048c4b2c5c20887ad187a32443128cbf1916029466040fb8aee1b9c1e38407201203ec59146e78aee1b9c0fd838119911b9e1c08c0a8aef15dc5cc81f917f515de373890d0aed0f161e28fb68dcf2b24373822902f607ec5bb46e797fe07e45cd46d98b62345a364c0a517691a761d6869c8d57024c09046a78a1a191234ec79b06c11a4e2d881a88d0b029458d40dd8a3e037438984f489f30c84210905d09f119ae28f80db023919a63bb87c1127a24fc46e894d0fa106c63d2879f036213d22e3c42510790a2e1908401114e0a2c440834085af15a416b903e8b5b15f40aa86aa8a83147c06d886e85171f2445288a7096e253414545138afa3e5c069818307de044419e443d8122073421e40958636025418c8c6c88e7184c23f409586320c24634809505d22f9463c841d008e32241d881f701662e4c63e8c84852f0a5c453432f89320cba0cbc3ed08e5004e009800f032d025618d809489331264335853c8933126c25384a91b55104e035901b183d0f766de90cd092a36c2197d0f51b7502561848319062a0ba40238c651902322437e832e802300445c8408b812a022c015432f991231e4636866918d10bfe6f68f1884ff0fcc13f82fe860b066437542c38a561a147de4251849e0df202ac0870a46174c2814047906a011c209900b0db20152096c2a51a0a047202ac12d00aa340461b804708261fe40ab87851a6a34c430b80e71a5603b466383090cba1cac10bc5270d920b8a0dcc523023d052e0ea809b1fed04b6023838100aa150436d80470ff21e1423287830efe16b410b8945032207dc7d98ffb18ad) (ReplayFast.packedGroup 6 0x79c7ec8c45026a03041d8877901a2300c13483b920ea30845ef8133863e0e52068c741007b00fc01e8155027e0344099914d018207ec62e90d110d2254c15b82a7189d04ce0fd862d01a204fc306803f003e04cc5788adf0b1205b2099c03d02aa453406080d1027e007c0dd81330b620ec40f084610e1d07863068c0b09e222b4169840718a504ce00f813f01a200f47cb83eb07de05548a681bb01a60fb439583090a260cf41708537026608ac0b085b107620784121867c83c318346298c2b080e106c1908fab120906ee60d85b1042904fe01f813f03f6311a09fc0d1007e007c09f81fb03671ab485b8c111896055c601413f803e00fc01e80d103f6055485b8c11189616c4121847115ce30843c98f97229a04440c182670476065a068c347007b07ec00f803f037631542e4803d182e08f40f38fd9026a030402987f904c6313c1f1821f0de61c2461384cf0a1a0c9a01ec03f0b9208b41b0822d007e007c01e813f0a1a313428880d5013a143400f878b0c5a17241fe852b03c208c43e480d10eea1bf411b894b12a2254c473881710d6154c27f84d907ce356c2308299053606cc5e9903f1ada0f0c5fe423187fa302c1d8877905d609dc27888a710ce013c2a984d709b20a620f0c17f0486308c5d18be0827f007c01f803d0c5a17243ed864518b2241c48489110a561de41d8804f102e22bc81f84f10aa630ac605845901aa2e8c5f3403d8f1618b42e48199183630543e480d10eea1f6c295894b12a2144447380d50b0a13fc2a9809d007a07846ad813f0abe0002116c03f0b92007c0f38135045a2b7c575824b009e241c22e422d83ce04d4316843f0a22143406a8c130ff208c462681d1076214ac1258d711ade3bbc47384d1045910fe7ec80c1083218b43fc83e308ca1bcc46a8527064d06ee60883b1188a1de4623852b0c5a31542e48ae7087e312c06882370faa11c44a8813d0f2e239c40b855303761f1a21fc3b10c5a079c7ec8135028e099c12588eb009e22bc48384f10c8a300c5ef85090aa10fa620d90fc864f1914399890710da093c2a3871884633f640f38353010e148c25d84c300de1adc0dc417f8dfe312a068c8690cf6112c608403f807e034458480e183f62b6a068c17f007e007c34b83e9164e2d0c20086e5169608c421f832701a241c422680d50a2e1b7422a8135028e08dc07081a908f2174c25c4455889a03540508455035208442e981d688ab202c4aa82d311da113406a80a112962374124860f0f92077c2b4847f166a13ec1e18e7d08a911362878706887f2d2c593857d087e18145a2813512aa0b4c11b81a9003a23b406a850901421b742e984c2864f0c9c5a243e982fe00fc57143278046007406a417f807e007c0fd8adf0dca2bc4307823102fe42742268adc82ff07ec181832702fe2bac7cb872b07d105fe19383030c9207ec313853f0ef6202c4a882850e560fa40f681350e0605fc2f487d487d30fac81143278c9207ec2be843f15d604d43bd880b12a2255414282d30e062b840bf8ba3064d08c601f909482371dec40590630ab500fe06d90710286051c61e83ef0a3e046c31386e309e6132c015808700de04843a3874b097a00fc06a411b87d2193c08d41a1898e1de422c837d0a9211ac26f8553018a030c09c81a10df21bec296823087b7077c0b983da82ff2b8456c8ba30c9904460bf8110899b0c841d4886088db026c0194217806e0fbc10b44078c5e1a9a1f8c3b120ad06e604e81b8874310bc1d043db88420c8431683a90b621e6c27c837b0bea197a161c2c31945087e2868645120e2204127821f0e050ee613b82eb07f60e9413484f10e06229c3b888671d061c821b7c7a7061b0f0c45e42b5920e09460258644848716c41d483da846f169c15a415785d6082a00fc01f0c1618340ab82370f5a08a456881f915d508de0bd87ad1789055e00f86091f59007e203801f15920cd400f8019080e08dc114817b002a0c245be8b75170210443d685030d8e2e2c314855d01f2085a00fc23707721eb41f88fad0bf603fc2a78381080e0cd400f8c2f1896308462283ad0eea1f3c3c9879b09de0dba00fc237080e0e043d6854f077203fc42e83f109aa030400f80a510d21bf44aa87330a2203542718c23189a30c434e8c4e803f08dc20383810f5a153c1dc80ff10ba0fc426a80c10c7e30ac61c8c59003e035422c851102ae31742ee879b1e763c943af874f02261f74266415798b230e419a8157061a314c12885ae803f03fc1c08c2b075a1eb462c89f910ba0fc4060848509c63174316852b0f36314c1df8905120e242416988dd049e205c1218581054e1f14236801e89c7174c20b44d597d62fe45f98bef09a718845f843f18b4a105c62a43b987021eb42a78407046e0d862f485890c920c4e3228907129a180a11bc1f903f60d842038237172a2ef418987ad002a0fc45d942378aee1eb4203831303f618c42de84d3046e328c68f82c3814a349a11bc1fb080e1eb431885770b7a134c07f83130586101431582370f921dd43db894b12a2255446e88e71f7a089467d4385a1a61d7211bc2c303f6101c3d686311f5a15dc2de84d30bf60cd431f84e3046e0c2427783b90f260e8c1c244d38b4a1b121c2c7750a390b0e31881fb080e15dc2de80ff0f920c4c0ef8c9f19321dd43548fbd0586)) (q (ReplayFast.packedGroup 6 0x3601e801f009a1f3400686fd00a201dc04e85d30f021e2c30d805b0c86148c7b98f750e86130a02dc7810c361e2c2e9809d1f023e24291805b0e961d0c0a381b902421304037826680ef035403b87811a2901de4348953056e255416986fd045a14443ed87330c6203042be8c3280a30034026803d003e014404790bd00ed023e291809d02aa45342ec81a503ae060c7f183ce80ef007c01e804d0f9a183c006886912962544473807b00a21f6c052809d090a06643c5861b00ee0b0c434895111ce25543e482251a5101de03d860f0f9207fc61a8c33048e14ac41184ff0002356a028c07b01aa1b6457b400d809a183c01e803f003e30bc318805101aa02740068d210ba61e0468f85bb0c5614247f18c7480b7174c04e81dd03ae06040c38185079e099c220400d813a007c01f803d185e014466f8405048633ec0068d1f02aa45342ec818303ad0036307863102da16c44998951102e239c4a588dd0eee077c53387c908fe08dc2958135027a04e42a98d1d099213ec2c1816102e2075400683a311662fb42bd405199be007468e404d807a007c026807700a2016c2e987810f16186c16785231eda1434696405b807a014461c863100ee1834026801f01aa1bac2888645120e2204127804f00b61e04699405b99d2100429f84590ef21e2c2a985490be604d427084df01820a4c0f581e907da23dc68181871e82168c3d387cb0e7e1cf402d857280a301dc306804d007a007c024834703ce3f6410a8d15026a03041a980d500a20784288863119c6191420089071102023c67f817718ed023e1d4832101a20d0a03bc04d007a00fc00f8c2f19be3494318840100920d1c0f38fd9042a14ec68f8d15026a0d4c3bc8c7502ee33ec1d483210686221c16982e70c89013601e803f003e01dc047809d0a46013461c8ce91a6e03846998155229a17640d281d70746060c68183cf064219c47b040e183be33a4291853f0ef21e2c0708d2c82131de41d482d681c3183428684c7077e35f421b8904809b148c01e801f08320d1c0f38fd9217a04d40608353009a1fe402983e308ca1c2446a878d0a4e1da425a83f7085e03846618cff1a5e30cc1ed8ce281c311943b883e30de618340708109186a29dc6948cc50a1a35fc19941098c1a14ac2ab88e311d2092415b82a7186215a467e40e18c1a339467083bf120e013c7dd80d18ee21fe4232408f803e00fc01e80770c1a01ec06a86d90a22191448289070492013c0478c3919d234dc2b48d0301a234cc0aa914d0222099c0c1808703aa0f0c63d40d18ef24182047c07b0c1a1b642888645120a09243148419068e079c7ec8135018207840288d2f19c615a467f82a3085901de31f8c2f19be34946908049068e079c7ec853b1a3e04d41a9824b010e238c124856919f631d40c18543078608e4388810904de01dc25885dc80f718b43188c3480a330cc0f08c2c807b07ec01e80e1007a01445fa803f17de01ec5fc878109a62fca03dc03f17de0d1c0f38fd9042a2fcc09a80c103c20352028c03d007e2fbc306801f17d218b40288bf902da14345f840518c1a007c5f4834703ce2fcc09a824b009e241c1df8bf0807b07ec02880d1007a007c31f8adf076201ec578909304ba252c4a8895715ba092414288af1e9a023c09f836f15c104fe1d8825d15ba1ddc30683fd08360c841f4867f0ca20a342fb863d09de0a7c3c9864308e1023e0b0818715c206ec1aa407b80a2007c56f80d10c1a00f41a381e71fb22bac2f481350182078406a85d315b202845748649043e2b840c38fa480a307ec09f80d1007a007c12c805110d22544142807b0136023c0ec817f0eee068406a85d30e22075c2048c2483430074626417f827e007c01e808f01a20964028807b013621a44aa82d312a60adc37e860d045a08f406a80c10ba60a9c38881db03ae0e8c09a88b71845023e00f803d01a204fc12c805100f621a44ab88af12aa0b4c4a982b712a20a1437e83fd0302061c0c282670afa1e2c11e8c250eee106c19083e90cfe19441468d5c80f701ec0ec8be30c422f8203dc181030e06145ec83cf04ce15f43c58be310d225541698953056e1bf43ba822d0e5203542e98f0880a3096409f80d1007a15d401f801f0342076462c878b21521de45f380510ba6148c0bf8f6c80a3026c62c87790332035422c808f018207846d68e49027204f402890dd00f5023e2888319013627e4306808f023107660aa85cd0a663e5c8a681d903ae0fb406480870879068609f89f904b20344306803d03020614133857d18b242a45f3809b08820c6443780d502321424047c0e718a6131c1df8905120e235c127804f011e19cc35781a084b304fc068803d003e306c43486fd12a6255415b825917ae026c13180d50ba6075c0aa8c150c42304a131c2d30a2208b42e18c15068a1cca12cc0d1027e007c60d886912aa0b4c4a982b70dfa00f40c0818504ce15f460a8bd7047b08b411dc44101a908c62578868845b144430684590b5e17c426f421583ce3f6402ac05506a50786306851108b216e40d989070c8a17c42f782588367093c027854c81a300f401f801f01a207ec3c08c4b182242dc0d9909108e206ee3c9864a81a307ec068413f803e18a401e803f068e3f64064863d00a61fe409183e308ca411435840d1807e007c608803d068e) (ReplayFast.packedGroup 6 0x5405281e115920e3c006401d825e057a00ac03f002a07e40fe80610332078456480db18622f6c00e823a807f00540f080fe802b078401f805901c60054564405983c201dc01f837100b206a419a840303d607ec0718589034107ae07184151f2e01dc1b881a90c5a183c85e861b05ba2554169825081eb09ec218872b089d016607a805900ee07ec578405983c201dc5a5403f801a03d40f5805903e607ec5c1801d01b6050c3bb89330762035409a8519007e0ba4090809f16e507ce0f0800d01ea07ac02c80db171a2ed400e8441176107ae00681e1159103d60f080f48343183c0d041e183c2102c48688010856111418b8ac083c3205400641d983be08ba0ddc211126200aa0bbc66103a905b61d281e7026a0a720abc7c90ef615fa0a5c4c7086e232c3ab40cd819a052c02c81f903fa237c1148c0c8297016448680cd03fa07e406d814b0c1e18b40b68c3117b6143c11d414b819a029448680fe82531cc43fb40ff83f207f461c40cd80b2033446f805900ee08a45bc81fb1741034606d851f0cd6018c09040cd80b2237c02c8077014a050c071813501a203d4307823701fe2e14066876b061219aa07fc05900ee029407a860f01b618b431f81fb02da2e3422081290a1e2ed2066cb77019a2df207acbbd03f62e2a068cb7503f62e52052c9df00b3243400ac07700c201640fd8bb3029600540528bbd01a219dc4aa82d30b6205dc5da40d180ee02945de80cb01a22e82052c309071e079c20c86290ff2085c00f80ff0fc61dac46a401580ee01640fd814b00c22ecc00c8b9b174203d45ca8015177a19dc4a5884511ae2ed4318850d01da131c05288950b8d005603b805903f601845cd814b00322e8407a8b9504ee10042128bb303be00547ec84190c5205143fc80c10fca06445d58bb50de605cc19082a71aca0b4410140f580ee0e3c5de80d180ee036420a908903d22edc09a823680b301dc00a806100b203445c2850302ae01dc03081bb002a2e1c5c2852b0a062e0406880f482af01dc030815716f2032c00f415780ee018400a8b870a562e0407acb830aaa05dc5c5890703ce013c27b40cd883a055a02cc90d00ee01845c090890f5a0164066895505a618940bb8b8280b3018403b80f50ff218941e8909f00b23c320ddc01916f10686316816c80ef003406c831500ba048429180d5034218c403b800d062a017406c81210a46142420a81e9026a1ae43048c3d200620d464888150c3634543228907009e25342e781bb0a92338a0ddc5d51a6616e422c82b0834301dc006831500ba0364090852310f601dc006831500ba03640908509082a07a409a8c3d200620d464881d9102a1a5c6068707034101de006831500ba036409085090d7218240fd8415187a400c0f48523026a20d464880d503b2170c0dd862f00ee304a0eccc1b1896314c8548c5902ee1de4483804f0a9106ee2e18645120e25346208933182901de03b8c4c8237184c08d414b802a052a0d5c6330e01061630985848303184c45b417f8dca08220bdc77707bd05de3068406827f0fec33f413981f208d2081c5a5093103fe3fc852681f71a1c5e140e1992203fa068c679044502e631886ca816f19b41b240a381f632e200cc335003101ee19a845080c306640bd405b884206aa02ac2eb052901362b282be807f0fec275400d801a0d4401f404b8b9a077201fc03f00960154587404b807e007c025805500c21e2c0268779001a102c4008f9b161a040415d8b04809b007c583404b807e00344868ada807f0034205803f00aa007c575804b0f1641cc4008f9b16be040415d8b1c809723c457e403f803e003402a806100b600fc2e9878b0b7641cc4008f88807f0034205806100aa06a42d3862d003e1e2c305807b014608dc3ea813508de189c02581df007e042459c88010d45012e11b813508de189c405895111ce252c2d3862d0faa1dec295860b15ce090c37e804d15c2012c0818d8281472b7c7e6894b11ba20047de86a3164901ee5788b33021201ea030c055001a103440381e71fb2018423286a3016e028a05ac3e308ca1a8c15280a280ef13a43ea405b81aa01542dd800d0816007c03b878b00b641cc4008f9b02023e243b18e150163072c0f98e54811f205c244407b96060c5c0588b3c80ef003402a81e71fb204d406081e111e243fc57d405b95be2bc400e8ae880ab24340064003813621bc7b0800303b9014604e85d30a4606e409080b501a6084402a81d6807f14ac01f404b8f921dd42958d8109fd00fe434894b0f9212cc118403d8746015a006c03d001a2c24025803d001a00fc2d88781194900fe01e801f001a323c0258347195224cc4aa82d317d618c401f8c9f0c1a1914288808f01a9012e01e800d161200f400f800d191e328c34c803f193e012c6548555194101363bc860d0f9224cc17d87d4809700f40068699194600fc64f860d0096013c48384071941012e01e803f001a327c306801f191e079c7ec81350182092c0f08ca5042a3272006c03d001a012c02687810d2501362dd8b44809700f4006804b169600fc5a080a51685012e006803d068e2d142dd803f007a00347ec8629083234f405c834703ce04d45a0801f009a012c34b8b45026a18343228907009e2c9c3bc85570a524462026cb45168218340d4807b217a2c9c125804f0569)))) (q (q (q (ReplayFast.packedGroup 6 0xce000802387863d32000c01503521e0400680490066000403d8027002a06a43c58ded01023e3466d80f5030e008c02587bd1f11012e2c68f6509163d02011c00d0102056404b8cdb073a0c341bf80ff0045012601980a1000201ec0c74033800201ec00a81a90066173407e808080670034000807b002a06a40ed81dd030e055466d8080800300540d48781001a01ec00a81a9000201243c58ded0066012c66d81a11e1e3c243d584950dc23be2025c1870f4e02ba019c07b002a06a40008049004e00340e48ded0f1618f40198f4d012e02340258cdb03423c3c776849d09161d5477c8c0f0b1a13bc005404b8f96168c32a83310e621c8c35082ec806700346f6878b0c7a00cc12d80450caa336c0d08f0f1dda3ad424580ff1df21634277404981423d32000c015035200040aa804a800300340008015035201ec013878b1bda012466d81a11b463c3c2528eec809300346f6878b032a168c0b7873f009209ca000c00d002a06a403d8199090a174c0ed81dd030e055466d878b1bda368c0008f0e80f73f6400a81a90ff201ea0f0c63d086213bc170828305e906860068b5482070cbc08181a10a7a127c79841a189564392040c00d0101063e0068027002a06a432d80830ada37b40b740818f160bfa000c001218624843d587e91e2a1a940408eec80f718f41f2807a800b00142cf4185801a2f920b8c00d18f105be0ac8af3063a3ad20acc00d0d8231e2024c00d00921e2c6f680ff1d6a36647618cdb01ea127c2d1873d1da103fe0068b4916260bac59040fd801a2cc41d88b4881eb003468c83b119d9039620a82ef019e0ab2013c815004d02d6006902c814b003459880a516e1009e0138085802a06a42e8875281071e043c54027804e105400a81a9010618f40ca82fd0e5613bc0428d3a804f003420a8f97071e1e2c6f680e303322cc44ca8b2116922da45ad8b7107f6009c1d886130f92252c4228b0116c6131c577810103be03b431b85c71bee089c1e1852f16762194818816f027a151413c83111c1a074c6c24023801a379a00ac023016a005420880fc816b008c50680b5029603d400a80e502b2178207ac023002a03d442e40e5801a2d2407f80cc816b0e04011c0150d06008a058c41b01c9014e31a81df0f9211ca011c0b1002a0c1c0068053016a336c011817081cb100c21c818501dd008e00680e516762bbc011879b0c6a05cc5aa85b50cd105c60068053003e02d466d8170830b17b41454171801a100c00a8b5b01ca2cec3bb86150c460c8420d879b05ba03bc4a582e9200615e4218872b10c502d60068015160200263958431060608cc1e1800907320b843d2828105520dca03dc62908ca0f8c46a844900f5014e0068aef16e2014c20c862905460052029cb3b0212014a00ac015016a05c45068b1482e302d448a817082af16ac0ab8c4082e302d45068427002a2c9c0b88619165505c605a8a0d002a2ccc1ff8171160e18542308869018225441c9857d11ce04d48398fbb165905c605a8a0d002a2ccc30e841501c6400c0f68b2b20e62cb409a861505ba05b62d58157a0c606120a5c00d16e103960068b4901fe2da205ac015016a02c4066c00d0f5a2da205ac015016a02c406680ff1f7e007a05ac0b5002a02c420881530652120c1de85310a9e3fe442e821d01c902d60068015019a02d407f801f08560c2c580412f801a31b207fc00d0d3a2cea066c00d002a02c41c08b70816b1054058815310ba1df41de82a10a6102c60068b30814b202c5b4407ba08a080200ac0a50c3a005420187c90aea01ec3ff8619067e1d4c57385210bae2ba430a84c7048a2b94575863308d235ec23f407b814a01ec00a87cd066a1ffc3a985d702021e2c3bb83b11c2a02c478c40a5801a2bbc006801500f6385c05281df08061f2459089950eee0ec45b180ed200615f458980c104ee0bac278820b0f62229445385eb0dee211443884b710ce22040f185c7058e0c9419188fd02e21c6c10740a5801a0cd43e6878b1bda2c845b483b102122cec580810116c60f0c4a0407b814a245403d40a595c6005403d80a5161202d43b68b44816b077c30e87c90c26186419f8b410a1214845a186fd02962cfa052c07b0c3a005420a80e3200607b409a863503be2d145a0852b0c2616ac0c7815680f7007c0068aef06a2102c0068b2116d220045b186a301da185c59d4077898e04d40ab40618a5616ac1574027801a0be440586151a8d00560068015066a2c840268b22802b009c00a83350c3a15d430c87ff067e0b345ae85210bae2d941228b5716d641cc3c5846908b23c82013c015066a013200ac00d16e2009c00a4053868e2da2013c38f00a61fe4006846507c61a6c3b88b13083218a419a83471fb205b43c684b5167610bc0134059801a2c0200ac33500b201840068351081624544008d570d460052030c40b1fb2079c40380b480b32d2c026801f801a2d2200cc00d1a5500560068d0f0212317a006c1e1001a007c00a80cb01ea21745644015801a00640f0807b019a0e0400f80e3081e00546a4862d0b6201642c4831280b3003400c81e100f603341c0801f081e005407181fb16822d2c11f8b44807f06242ce400d807e01dc006805903f607f45bc4059807e01dc00681e1181a07e45d0403f801a078459381fb15bd00567cb8ac8801b) (ReplayFast.packedGroup 6 0x4fc14980510f02012c059878b064a1cac39b873d05ae31bc01982eb043904fe07a879b063206aa025c2b1046e0c841fd831901360eb420d863d00a21e0405982a10f160c942df81610872012c10e82eb05ae13bc3c98833127a24fc124888106f204fc115820d0da20782025c3190136105406c844718de07a408c874f0e92012c0a381d1043505862df863d06420eb420d88a5114e22a41248881102e1c0c09f84890f8204d410686cd0f2609b427787f70456002c1f5837703da058429c40b585620f2418c809b0169020e1b9814b06de08b40d38082816b31cc36990ed016a03d20d3c2b118e603d40fc809b06320f2436990ed016b0a4c15085dd06aa185a041c37300ae052c1b7822d06fe0a4c12d80b50562196c16b81f90f0202040d3822b012a1e04192878b01ea08dc19083fb0106087413b82eb1ad606d20d3c09500a2026c07a81df046e0fec20d83870106087413b82eb046e0c84059878105421e2c19285bf1ad63a3c76b81a7038a072c49f820d1c7209b41ba87c28107025420a80dd2112036404182d300a20a8419281e9016616fc0e88360870f1e04040437f86e60ac402b825b016a052c1b7822d046e025407a879b035724ec0b9856901ce22440dc88f5035602ca02bc37306de08b40a58057079607e21b9c36f06e6011c0d0804711e201621b9c04706de0684023837e86df0dbc1b9804704dd0dce1b780f4835706ac0f3436f86de0dc648680ea86df0b24023836e85930664164436f83ee023a1a3c38704d101161de80448597021c1a340d785960dc41b783731b6500ae05f855101ae1aac015439f849e21a4125439d8d7a1b0a1c5cddd1ea2137478e427384da09cc1c58c3e87331b543454387847a096c15283a705690e062f280fb1e110dfe1c0807a852f107413b829709e10dce1b884911b850dc6165836f094e123c6da436f895612a422142cb87ba433425684971e8905762fe856e80fb10bc16585e702b900961b780250bfe01f21b7c02506de127c2438db486df36ac2498f1e86db1a741404365861a040c212827886c703b440685c686c3116479b435d86ba36446cb435d891a128c24b8eb8863b08740238224862f149458443118eea184c3e7430f8dda0f6449e40398bb600e2164c01f03ee0682042c4c3010903ae20580eb062e016213ac5ab0551094607e827b01da028a0c3c23904d20ec412381870452088a0c3c2390342061c1d180450001061e00f83ad05e90116194801502a610443d68381035214c4730818717ba0e740ea85d3008908e61b1819906220c6418e842f076a0ecc11e83a30472040c395835c84730ed413c8199063a10bc1d9823d06220e8c2128239005a168c3d380190e2e1cc42c9901d0c6e03b40b0822b03ea212c43982c904ea09dc187820884730ed413c8199063a0c441d9823d073e096c21782950b6e05a400c8279052a18d42e38847109225347f082390356161c1288467013e1b7429184bc84730e8c3c987af0b26407411c909b04d60d8410487b304b10d7647c83ef04670c64194872b046632f42c5819506ba0b8c87c869e84e31b7418c827086c70ed400f4361882207020dec19d037a29821aac0e703710d4e85690be868f071c21e4345801a0ffc45843378eee091a199c1f705cd00360068e16865f00343924095801a0252023c00d008d088e0068222864f00344a24325801a37b2191c00d19b50c7600686da862700341d54311801a38ba186c00d1a810c2e0068e30860f00341db4303801a0db217fc00d1a190bf60068a3085f700345cb42f5801a2cea177c00d16410bb60068c8c85cf003460442dd801a2e7216bc00d19a90b4e0068d4c85a300346a242cf801a2d6a161c00d1aa90afe0068cba8577003468342b5801a3402158c00d1a1d0abe0068d46855b003462b42a9801a2f32153c00d1a150a960068d308547003466842a1801a355a14fc00d19650a760068c5a853300346a54295801a34d2149c00d1ab10a360068c4885030034614427b801a306213cc00d186d09be0068aee84d300345dd4263801a29f212dc00d1a7109660068d2284a3003468c424f801a3252125c00d19dd091e0068ba884870034679423f801a33d211ec00d19cd08de0068cf6846b00345e7422f801a2eba116c00d17a108960068b12843f003464d421d801a32d210bc00d17ed08560068cae841f00346564209801a329a101c00d196108060068b9283ff003464341fd801a31a20fdc00d18c907e60068c8883e7003464241eb801a32020f3c00d1aa5078e0068d4e83bb003468441db801a320a0e4c00d16c506860068ad4831f0034666416f801a334a0acc00d199d040e0068cc681ff003462840fd801a33c207ac00d18bd02ce0068d42815f003466540a58ffe00b2050c61d1f5a01ea01fc7a7007d025e3d1872c811f003404788991a71023e006861d1a7102360378480810b040c06a407b810a0002025cdc51ef6129479b404980921a543d58f0f0f6a3e2a024c771070e1eac7be87bb1e2100060008015035201ec0248781001a1b3406a8b3101fa02945b4808f12a1012600086dd1e9900162d187a70e4e0012019cd991db612ac7684001802a06a43c0800d004e01ec00083a31bda00cc0068b3116920d8c5898aef16e202945b48b3b1a82077c3e4895112ae02cc1908285066d)) (q (ReplayFast.packedGroup 6 0x27c220826708f2009202cc5e502560722024c7a7003e025431e811f023a012404f8089012603240c4805880931e9c3c5832507ae3c3c7808df7060e3be403a86550b1e0122051c0a305d6093a097c12f03d6076c0f981f903f607fc31986110ef6052a1aec3fb0806096a1aac623211a156219dcee51de22e9c6cd433586760cd215fc355057e035479143559b721ad46d7433b867636b435a8db686a32e9c7ab433b857e035479043359e6e3d545d38dc480bf1ddc02f42cf812a027c80240ab812a047c137806f011a0e7405540e981b603a2137c26f1e9636fc5d38f2c8563367c1678eea812b0e5c04a426f84de3c841588dac84df0b3c137418b87a2062c19d8f068667368477f82b11ded074e0e987f2865f19042d1431f854a011412c431b834205c218cc1b305ad063e0c782eb02650c5e4378170862b033c1c540b18eee02c2140c3a705010c3e400910a82f71bcc0bd40bf817e050c068810c81d303a4342413382660962185c5230a42007a041c6670cea020a184c6150fa6236216ecdc905ba36ba180c015035109be6db826f1b7d00061e4800085df011c00f42998866028411181f715cd04ce17482ef02660aec14c801f19220bd611181f705190a661258777075a009c11183a7003e42241574027882a009c35c80d90c1219ba099c2e905de007c099826b03d504ce00f828d082a036412583b10eee07dc11186b91f2e07a430482af026a018441c81eb02660a62178c41f05190bbe17482d3106a007a174cb0b072e083a08dc0450235095621783a1073609541eb425784aa095c06b42cb8636099648a801e83b305a40ec40358322099484d8034855b187400a882b0351080657581fd872e0ab204ac2cb040207f404a82df808e03d40fb80e1045908060fe809501c2080430982cb08660ba41848187001a045a138c28d042e097417341fd85be07f418d8271012a0c640b8803305de0c4c0f585b308c10bbe01982e584ba07aa0fec319061207f216fc315063207ea165c319063605c20b6c16d0f6d09c6114809484030c6410081f2809f03bc104810304ee013a100c7ad012907961858170839b05c40578200809f082412c86fd0b660daa011c20902060a9413c8019052a09a43ba861303be109405c80ed02d214ac0fa80b5108e0964027845f038100060118001039a1c7a0e9c2f10fe907260e481d31e5a1ad47b641d384e209bc79b41c99eaa3c840e48f4a82bb42e423183ce8047000405081cd0c3a07b41f6839303a6044c064815d0595000616f83bd0782008c04e800080470b7c1e08023000b0b7c1de81c703a60734023812f03f200140ff82e5059207cc02e81430a5607ec0f5804503c90b9616f8087039a0444171c26722990b7e0e382e302e20f3c16f80871f5a217413385fd21710b8e00f83c7025e074c04e804703f21ddc46f835103d61e2c0f9804505b63cda16fc4331e99035625180d485bb128406a42db8b7e0352167c49f01a90b262da80d4857f125c06a42b189260352138c48f01a909be24380d4847712b406a42318d9e0352092d00f024908ae18c8050844b18dc1b1421b862e082201fc63d007d076631b81d883e330f486b417f813e09c2098c4bf02fd003e0078130839f0c540e7408f811e2d2a04bc63d012d0796308823083c30d7406a41c9893603520d9c0570145068619781fa82b307dc111414b8a5602d20a4c611036500863b082e28037008400d8104824b094c09382de81d70b6c06a40cf88d20352012c4bd004a0352066c47d01a901668088958808b116406a401f803e078402280eb21ad007e0f080cd03e2052c092801f05ea184c34e8775188206a44a8895311ce0adc06790d703c2054c2a7885d059e03042b080d50ba61a3402c40cf824a007c0f8814b1882254c15b82f50d3a06a431e81e102b206840a481531f5a153c42e85fd059e030437e8225019e166c2e980d506fa07220acc1e5024b20040f08159024a06820acc21b0f260bd4137842303e2052c0f08167019a17040ac421b88560bd40f087f30bf618f47d681a9064e064438941f181d6078431481e51f5a06820f2c2c904dd078607581d180f6435a0e2c41103e106d664880148357103c13c804701ea1eb411480d9055a0a340f48775188204d44a888e7030a152411d41a78b5614ac263863305c9058638287230eb905661d78775061e1f02015c3010055035e06b84c101a904fe4a5888d086d02d63e484c70fb21eca059c171015f07dc0c240838e2a1d6202bc0830206015c19982dc80af0bbc19a808302060ec43bb80571e72252c12480af01361f3417380b302de15a415f83c30b5a0a8c3c580610b5604d478481d50bba060c22040b38106040c1778057001a082c17381df0eee3ce44a88285129602bc1d884030f9202cc176887d096e0c7c1908395057d02ce17783350106040c1d8877700ae3ce44a588d7015e026c04a841501b2038c0ac81e9023204840c78637026a039c28484c710ca141c0f282be815f0bbc05982ed0106040c3bb8335012a015c79c895111ce03740c7805d082a036484481e902420a8c09a85230a9202ba059c08302060cbc041810305de003402b820a8107243417740578c2618541518c7d031d012e1ff8405041100ce1b981f906e6015c12d82b1075a020c0a5836f045a026c18c80b5046e) (ReplayFast.packedGroup 6 0x7dc0fe4051805210cc06c809500a2037400585df050e04cc111830502c202dc07982610d021cbc17b4051812a00a40b0800b0bbe10bc05b843301b20a1c06e80fb08f604cc130870d058a081c17b87f30f220cc4397860107f2035c3b7868f04aa0d6c1cd4029801610cc02885df01b210541438095035a00440f88029023204cc111830b0e9210ec18281f7071603fc067829c8023081420982050036004406c8415085e02540af834f0efa09ac1108e7704fa164403e405181b2025402e812102320c2c3a78457006317740664015801600c400a8095008e014407a82a10526036402c85ab00be017406e81210232079c169830b0e92115c2ee831480bf011c01f4059802a011c01981e7016e00c4005805101b20a4c15080f5012a16ac0fb822d036a0174192878b0242046418581270bba033c7aa401580620e3c00a8031102a096a018c031003d005600584330352005486b403180620146023890d04b500c602380f5063a00cc018803305d60b5c0fc8009007f07dc1164031808e02540fb822d01c20c943c5823707623ad4016c3c303f1002e0058033065e00b42d181950ff20c0c38b873f0e62003416b80f503ce03b400f8031063a0ff417582c705be21cc11b88ab07e100c620a80d90dce0aca005c00b0062007c03f8051007e036402c80790bc9016600584110062007c01f80d903d205347d08c3d012a01fc152805104d2170403a830b005211dc090807b00c6081c072879d06be02a201fc0310016007c03f82a500a209a42e08775082230f412c861504121bf43d9895112a6239c15b805f00b20c7c18580790192034c044891d0bfa00fc045832b0176027c1ea8ff6817706bc04286dd07a9022e06480f704cd02260a680f705b101e6220817080b3002c018801f00fe104461e8259054a1dd410487b312a2210c02882690b8209e402c80950bca0c2c04481e90242047409a814d00f2022c0df80bb02ce120c15a40898062007c03f80c902e2002c018801f00fe01442f2830b012a18f436e809f004a047c23c858d09de041202fc3890aa604d42f9859703d101461528775082230f412c8615012a105c42e8c9100a21694060804b0412011402f86fd12a2254c47382b70aa617cc273407f81c6002c03f80cb0111038e00681950619032e2088c3d019632440ac82e68113002c2088c3d006201641ff863d0112088c0fb820104e2283c3764089801600c402c863d082e3eb436985a50c120f240f981170622283c0d0407f801600c402c807f082230f46488159035501fe20e82b9082230f413881f704463eb436986090792068408b834504061bf4157407b84c2096203ac095001603641108031054a1dd402c87cd0c7a037418f8f371dce0d64444807f039e0fcc094827e80bf1edc152405987461b4c0c340498b8e0062018c00b08560b2c187402b8eea0802005c00b004f2004165865880171f343c583250016009c0ca832f005a168c22d873f0e4e1c8c39b8731006200ac0e8862701d100ae111807b00a205f4350826f00ba11b2013c00b0f9a0c9431e8323009201641e7807b0456009c11e8243061a310416d8613022e254418880e311ce1e4c12584ef008a028c1c480d90a29009e005804900b20f3c03d83230f9a0c9403a830d00be080415381df004e080c19c828b09e20abc15181430a3e051c015405f80ea0c343e6835d0016012402c83cf00f608ac19183250f92184c044886f0a12147c620894b12a2254c1428817056e046c09a81e9082a017c095828d0576077c1908391041504ae30980450dfa222c07f833903b9017e08d813d0c261f341ae82fd043e0ba410a82db0622017c47b8045111623cc3cc823107061bd4120408980ea3104005804900b20f3c03d80d30192084406d822b01b2184c03a87cd06ba026c191878b064a2544142811b026a04f404481d7043e0ba42d2805f068201141c18dad1c92215c861819c82371c0c15d82db02350226005804900b20f3c03d80d30192084406d822b0c2601d418687cd06ba026c04a83230f160c943e4863d0aea04d40eb85a5011201141058311141e063a044c951050a252c6bc8dad1d86392443e871d037901d63e6835d0016012402c83cf00f608ac04a83230f160c943e48279054a0ad40ef861308460c8403a8343026a050c12c831f011203641048ec30f6621f482c40898286096443781e90a12105400c82090dfa44343d940758f9a0d7423a4059801601243e6832506461e2c03d80951d6a02241ff80750486038c02880590495038e04a9071028619ac07181470ec2028a044c0890127147c06d831681130254028831f1dd901d63e683250f16025475a830d00ea0a9c044805100b20aea044c09520e2050c33580e30a3e036c0a3821f10de1d841758c6680eb1f34192802700ea08041018339055e15040f9407586421f343c58325012a3ad40138d6d0f92202c0c0894b12a204d425b8285028621f402882e900b3011477640498646088c1548247045e184c44985a921ad002e3e68199001606541a381f704020a0413d400b8f9a0c943c5801f012a08e40cc804907a20e0475a830b00b237dc1288057057a0b047498f150a9604dc005898480b30664008801b02be063470f819b1c8101263e683250f16007c11c8199065e00b42d187370e4e012400d80590166))) (q (q (ReplayFast.packedGroup 6 0x4a007c51f012a10c439581150506048c1f78f9b0a4a0024185802904460c4c01887ad0c4607b40ad814f0ed60d541e6800f00e2068c86c85c5064e37ac71d850103b500c604a810f0cc500a6292802387de00867cb8008802f0254218872b022a14940048037109e042c26d40158a4a422400440138bc630ec71e401182ce09e2007c0950041002e10e82eb05ad0026001801e800b11ec0c990870dad000e000851f0006088c0078009012a001435983bb01650016001890d0051000e007800b00020c2c2ee851f0012004404a8015077a0f241e3800500a2008c00981e103421cac21880030199004e00780050012002c000830b0bba01cc0a981d6801f002c004800f00020c2c2ee885d022643b2007c00900020c2c04a8813001617740c380591dce3c343a78f0305222eb4779843b1b39000e185874f210e1fc433386bb0dbe026c15f8f3b06a2371a000c0090822025400480131026005c008800b005221740a9800f019200047f583f5065610a4048884f02ee047a000c017012a00240098813005200040058f610006026c2ee81d50eb61982014c1870061008e0ef82a5052a006415a82590f3605cc0d340138746005c0048095121a10440118031079200140a98fad001e004c08f85fd02ba1d82011c90d0746005c004801100620f240b881a100120e8c48680311f5a18242a783c9002a0d94008805f009d005e00480950d660384029800b0012025435980e100b2177c0c38411065210bc00880150f9a3acc00b80230e56045445c803505b243c2011c1a10045005e00480950d6603840c3800b00b2177c77e84110002004400a823300463c1404a8eb30dc63b9c26b818e800300240088095000200a400b83ef0dd2038401e8233025900f600580150052002404a86b30022012c070806b002e0fbc194842f00021f346e880af0b42008c06d86270e56045445c81c4805300a40008009002200543e6800b00ae177401e885d0a9e054c15585a106cd015e01480010012004400a87cd0a9e1684276403d8052026c00580010dba05fc12980248053000400583270322177c02c8e3d007a061a000c3a3012a002400880150f9a002c02b802907da0d2c1948349069a00c4002854f1f5a047c00988bb0bf6049c00080630049015e0bc80088053002401480e100a70eec0e640298746002400880150f9a104401883c90a9e168442e81531ad1005e2088482801300543e68325002e0044486804b0f92002c0378029053a0a7c161823f03be107c3098c410762082c4a8895705d60a140b781ff10fa0024450832105fd00a60378017005200543e6878b064a0044005805301fe078c10a80fd083e16ac34e86130762082c78481dd05d6177402b8ba303b5014e0378017005200543e6878b064a004431980530402085c13d86130a5601841d881351ada050c05a828c80a701bc0088015121a012c033820302ae014c09a84c7028604ca033c1df00de005c01480150f9a1e2c192890d012a019c2a0809b00ea090c15783b10dfa0ce412e80811e260a9c02b87430e1501d620f81df0c66184c29580b50496042410582bb0012063a033c0150f9a0044486804b0f92002c0f980670f6e184c28f80db0c4e04fa037c0150f9a0c9400b890d0022002c13c82a5052a082400c81df0172184c29580b50126096200bc011002a2434025800b0f9a0c943c585df00b201ac00b8279054a0a5411e81690276393c1ab8e2a802f07dc100829d002e09ea035c2350552088c2d4816c805301bc00a87cd064a0044005878b000a00a404a812101b602ac08f86dd00d60092037c005005200543e680110016025409080db00cd01ae046839d024d001604e8004805300543e6878b064a004404a800b0a3e0c2c2ee802900d6001604d800480d7075c0a8833508f6421c86c866501e209b4033c18503be04ba014c30b002a1f3400581c700e600a2009c1cb0386071c00880150f9a002c42e8fad079217ec009830b00e603343a7873906a6031c86587f480273eb42fd885d019210440e181cb038e002c0098095023e01ac214826700ce199c277801a80cf0f2400880150f9a002c0568369010a42b446386de80c74304865868903a5017e3ba81f28003004400a87cd001619d433390c700020f3c2a0809b002a1f34192801100161c5402f85dd0fba0cd202fc09b012a0c2c0dc84410dba1d6c06980f104e5000604a885d02a6104400083c90192034c0eb80ad05e61774033830b037202640378024806300543e6800b064e06442ef805900a238f41e88229044607dc15a82a5052a0f141964011902a002c01880590bbe00440c88327002a061c0288e3d07a20f5410c8595044603640fb8441063e391202cc30504ea1312028c20104f20db414e4031812a00543e6800b01b2324402e812102320c2c22b8029864a1e2c2ee833480230a1c00a800b0052004440a8279054a0a5400c841501b203840ef86350c2614ac2d580dd03d208f403b8132802300440148287002a002c4868415040a070413c82a5052a09a400c8103026614ac0ec40118016177c01480150f9a2434102801104f20a9412f81870032040c07687751c1a0f4c6fa40298052036404a800b00a21ae402e85fb02420464109830b08ae1ce40184051805210cc143800b0bbe014428f830b0266088c07d8f3b008a) (ReplayFast.packedGroup 6 0x18ec00040078c0e001c00e40158d060002008cf99000100365788ae10ac62b7a000c01f000600043d6801f121a0054006801704d2004413c81df030e0ad400180010c4600cc3e4809505de08f41e8835d0642008430a82590032006c08180ed121e171c14a805b0b8a38cc6f884cb183d00860068015003e243415a832105de0d7400b8269002209e421181df030e000c000862300661f2417c8893129604d412484b707f215a41bd8209052a1e4c13b863d09de040a00bc01f0006000400a80330f9200344868c7d0afa1eb48448279056a012c12c8f970192034c11e820903be108c43483ed0642252c4ab88a102e2092413b8f610ad2040c07c81bb05290056006801f000600041b8801502aa3e5c8a6817107da03240c183c3005100561b8801f00060004311800d012a0054081872b0eca07b41f7845302e100560068371003e000c00087ad047a09a431182ef011e025415c801504b2416c4a58845002e0a542d185c50bf2187c08e401784f205a40244015803e000c00083710f5a188c04a81f101b6050c33583ed03621a1409080bd04aa171487c400d803e000c00a8023002e003400a801f00060254177872b004a008432d83850cb9009600f8003000202540888f9702aa0b8c1f7884e804300b4006872b0862007c0018001002e00540158433012a31cc2be8f9702aa188c19180d307da0fbc4278125006e0b8419e810710b614dc017856b004a072c3a1824d06660cec15880210a1613f40998031051e397a017c1a50bb2095c2b3402d803e000c00087810029005e00a801f000631f4000400d803e000c00a802b00020034177857d1f2e055463e8c730192034c1f68319002e3d84073802d05d6028c10b821f099a0a7c31e85330b9a166c0dd402d802a007c0158003000200342be815518fa31cc00b809b1ec20bbc18c8f9707da034c06480c10c46025460f81d710b617342ec82e300da00b401880350a163b4c6ca8e371d1a3864017838c806b118410a403188660c8c09982bb0162092a016c01f012a0bbc3338675214203c413985710a6a0e6200bc2ef063210cc1918016801b00341ff8433003e025407081110afa3e5c0aa8c7d05c603240c183ed010e00a40eb811f07460f0c2d285910636065c3c98439114e22a44a6881712520e7a015c01f00060bbc01980010afa3e5c0aa80c903060fb401680288037007c00180350001005601e801f000610cc0009089030e006c0fb8217007e0054395803505e210d418688690dfa0f843b2878e803700f400f8003000242243d680950446091c335814301a200d400d8135005605ec0db4015807a00c438b8433030e005400f800300021eb41779089192e025413d821701fe00fc2188035022a0a3430a88690dfa131c077895112a60a14435818510fa15441aa84db07de0304229875105360f44285820d059d00fe00f80030866000484482170f5a09ec0c3803d05de0c640158271052e036c37984f4807b0bbc01f80f48063007c001843300021eb41779089192e061c04a8015006210e407788a70c2a253482986f305ea19ac0688035003606da018c031003e000c219800121121eb404a802b0862045401a822303ee09ec10b80ff051a131c0c2855106aa136c08683ed07de0304133803708a61d4442d81070316142c2e58190806b025405f402b85de00aa018c01f000600043d682ef21121cac015c31905d6085c0fb82fa802b007c00a81f7044608a419b401580561ddc00a4023812a036402e81208023004415a4021842a1bf4168401785ca07ea00ac7ad04f5004e11d80d51e79003e16e8dc6801317442e680088017007c13282991681001600586830009002e00180050202146c3ff81df0616142430e8753122a0ab42d2822303ee2d045a18b170c6e03b42638425001610443d6891d03de2d1409a80c1008a184427081491ac2232c423843703ea06a40b380a51669002e00289150006146c5a08b43098e2c5c07687ff055a088c080830b0a120134593808f00162d14022877b0f1637fa005c0ed0c761bbc0d484cd02d22cd416a8224800b007c001c525008e147c00a809506161424001890d000a003c0f3821d04b60b4c16b8033098e002c16f80f5046e077c31b80ed03ee088c19781550afa0a4c060810b019e357c6f4850500aa2362007c00f0a4a0054185851f0006243400282ed042a086c10b80ed0c6e083c26385090f5a093c0fb82230f020a7c06783090a09003e292890d002a012c3e48005000614fc28f8509001e006412c82630206131c30a86fd10d209dc4a58953108a0adc27287ad01820314061823d0afa088c13c81df0c6e10942e384b7044e05a40b28163033d003e00280030a4a003c3d681b2801f24340018525001e097423080c10afa061a007c2eb0f92000c292851f012a0b4414681df01da07dc11187ad02aa15f412580c1021637a402a88a70511000e2928002800b149404a80090e56003c002814108a6042c3484005801e1cac218852500120054023851f0616025400b83ef00261d3c87580050046064409c83548027147c04a801707de003c2928009002a011c009859906a9004e395843121d6020c3f8400f802e1cac292800907de003c311876503d9003e292830b0a3e0fbc7cd800f012e0084009402983aa216c048401383ca088c193819107aa)) (q (ReplayFast.packedGroup 3 0x2600d802a800300dc00980010066000400480030352001457482c9019e008c7ab40098026007a000c01d004600dc0008009001d000601c800900321d3c0004013801200c4180400f801e004c7bf8bad1e75007600e8009003224bc01a401d80120074014801e803b0024012806500d200ec2fe8023003900a601e8043008200a201ec00900320c2c05340398012007e011801e80030ab400040378072000201ac0a1000100ce122800080630e5c000402f82620002016c2cd000100ae19f800080530e4c00040258c720002011c7ff0001008628d8000803f195c000401d8ca6000200dc61d0001006642c8000802f) (ReplayFast.packedGroup 2 0x48015000a000c010800b00360004111830b15ba008c013800f005a2b8c57885a5076a097456d80110c8e037c09a80070f5a080430180450eea418c1c44007826a000c00b801b001a001c0ba8212801f000c57480010042088c185838f0d7e051401790c5035200cc0c8816b01d5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30469 : (runProg 6 (evenMask 217) (s30469,get4 s30469 0) p30469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 57] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h64 h78 h79 h80 h98 h103 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s30469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R u120 Z3299 120) 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4256 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),(R Z5225 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),(R (R Z7136 u64 64) u98 98),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3564,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1082 93),Z4535,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,(R Z5385 u20 20),Z1815,Z1815⟩,⟨Z2522,Z7544,Z2522,Z2522⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3741,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1233,(R (R Z4794 u8 8) u20 20),Z1233,Z1233⟩,⟨Z1996,Z5658,Z1996,Z1996⟩,⟨(R u120 Z2762 120),Z7709,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z542,(R Z4010 u8 8),Z542,Z542⟩,⟨Z1388,(R Z4928 u79 79),Z1388,Z1388⟩,⟨Z2210,Z6677,Z2210,Z2210⟩,⟨Z2989,Z7824,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3352,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,Z4322,Z927,Z927⟩,⟨(R u29 Z1564 29),(R Z5249 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2361 109),(R Z7248 u98 98),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z187,Z3596,Z187,Z187⟩,⟨Z1127,(R Z4627 u103 103),Z1127,Z1127⟩,⟨Z1832,(R Z5456 u103 103),Z1832,Z1832⟩,⟨(R Z2574 u98 98),Z7598,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R Z405 u80 80),Z3799,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1255 29),(R Z4821 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 Z2073 120),Z5719,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2810 u56 56),(R Z7738 u98 98),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z569,(R Z4044 u8 8),Z569,Z569⟩,⟨Z1412,Z4980,Z1412,Z1412⟩,⟨Z2240,Z6835,Z2240,Z2240⟩,Z3041⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3427,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z983,Z4403,Z983,Z983⟩,⟨(R Z1653 u80 80),(R Z5272 u79 79),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u16 Z2442 16),Z7350,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z247,Z3645,Z247,Z247⟩,⟨Z1158,(R (R Z4735 u8 8) u20 20),Z1158,Z1158⟩,⟨Z1869,(R Z5534 u103 103),Z1869,Z1869⟩,⟨(R u113 Z2612 113),(R Z7647 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z481 u14 14),Z3860,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1329,(R Z4850 u8 8),Z1329,Z1329⟩,⟨Z2138,Z5774,Z2138,Z2138⟩,⟨(R u120 Z2876 120),(R (R Z7767 u64 64) u98 98),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z593,(R Z4091 u103 103),Z593,Z593⟩,⟨Z1445,Z5015,Z1445,Z1445⟩,⟨(R u60 Z2258 60),(R Z6862 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3503,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1032,Z4514,Z1032,Z1032⟩,⟨Z1735,(R Z5316 u20 20),Z1735,Z1735⟩,⟨(R u49 Z2498 49),Z7514,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3706,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1196,(R (R Z4772 u8 8) u79 79),Z1196,Z1196⟩,⟨Z1946,(R Z5600 u103 103),Z1946,Z1946⟩,⟨Z2681,(R Z7686 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z512,(R (R Z3982 u8 8) u79 79),Z512,Z512⟩,⟨Z1354,(R (R Z4877 u8 8) u103 103),Z1354,Z1354⟩,⟨Z2174,(R Z6131 u98 98),Z2174,Z2174⟩,⟨(R u49 Z2895 49),(R Z7790 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4216 u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1474 29),(R (R (R Z5200 u20 20) u79 79) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2292 u124 124),Z7009,(R Z2292 u124 124),(R Z2292 u124 124)⟩,(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z3310 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4270 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5230 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,Z7147,Z2329,Z2329⟩⟩,⟨⟨Z173,Z3570,Z173,Z173⟩,⟨Z1096,Z4548,Z1096,Z1096⟩,⟨Z1820,(R Z5410 u20 20),Z1820,Z1820⟩,⟨(R u49 Z2526 49),Z7558,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z382,Z3760,Z382,Z382⟩,⟨(R u120 Z1237 120),(R Z4802 u8 8),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2030,(R Z5682 u103 103),Z2030,Z2030⟩,⟨(R u120 Z2771 120),Z7715,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z554,(R Z4015 u8 8),Z554,Z554⟩,⟨Z1394,(R Z4932 u79 79),Z1394,Z1394⟩,⟨Z2219,Z6757,Z2219,Z2219⟩,⟨(R Z2994 u124 124),(R Z7831 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,Z4328,Z934,Z934⟩,⟨(R u93 Z1581 93),(R Z5253 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7259,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z191,Z3616,Z191,Z191⟩,⟨Z1139,Z4651,Z1139,Z1139⟩,⟨Z1836,Z5462,Z1836,Z1836⟩,⟨(R u49 Z2578 49),(R Z7617 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3816,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1281 93),(R Z4828 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,(R Z5726 u103 103),Z2083,Z2083⟩,⟨(R u120 Z2820 120),(R Z7743 u98 98),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z573,(R Z4058 u20 20),Z573,Z573⟩,⟨(R u60 Z1417 60),Z4986,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2244,(R Z6841 u98 98),Z2244,Z2244⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z988,Z4442,Z988,Z988⟩,⟨(R Z1658 u80 80),(R Z5280 u79 79),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2469,(R Z7359 u98 98),Z2469,Z2469⟩⟩,⟨⟨(R u78 Z275 78),Z3654,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1174,(R Z4740 u8 8),Z1174,Z1174⟩,⟨(R u45 Z1886 45),Z5540,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2616 113),Z7653,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z488,Z3868,Z488,Z488⟩,⟨Z1335,(R Z4854 u8 8),Z1335,Z1335⟩,⟨Z2147,Z5800,Z2147,Z2147⟩,⟨(R u120 Z2880 120),Z7772,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z600,Z4103,Z600,Z600⟩,⟨Z1453,(R Z5031 u103 103),Z1453,Z1453⟩,⟨Z2269,(R Z6873 u64 64),Z2269,Z2269⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3530,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1036,Z4518,Z1036,Z1036⟩,⟨Z1770,(R Z5335 u20 20),Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R Z7524 u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z314,Z3712,Z314,Z314⟩,⟨Z1201,(R (R (R Z4776 u8 8) u79 79) u103 103),Z1201,Z1201⟩,⟨Z1950,Z5606,Z1950,Z1950⟩,⟨(R u113 Z2714 113),(R Z7691 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z519,(R (R Z3988 u8 8) u20 20),Z519,Z519⟩,⟨Z1358,(R Z4884 u8 8),Z1358,Z1358⟩,⟨(R Z2183 u98 98),Z6371,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u113 Z2928 113),Z7798,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4224 u79 79) u103 103),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1483 29),(R Z5209 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2298 45),Z7041,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z901,(R Z4278 u20 20),Z901,Z901⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5238 u79 79),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2334 45),(R Z7166 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z178,Z3578,Z178,Z178⟩,⟨Z1111,Z4571,Z1111,Z1111⟩,⟨Z1824,Z5434,Z1824,Z1824⟩,⟨(R u49 Z2531 49),(R Z7577 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z391,Z3764,Z391,Z391⟩,⟨Z1241,(R Z4807 u8 8),Z1241,Z1241⟩,⟨Z2041,Z5708,Z2041,Z2041⟩,⟨(R u120 Z2775 120),Z7721,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4023 u8 8),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1402,(R Z4946 u20 20),Z1402,Z1402⟩,⟨Z2225,(R Z6819 u98 98),Z2225,Z2225⟩,⟨(R Z2998 u124 124),(R Z7847 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3375,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z962,Z4349,Z962,Z962⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5260 u79 79) u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2386 45),Z7312,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3620,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1144,Z4666,Z1144,Z1144⟩,⟨Z1852,Z5489,Z1852,Z1852⟩,⟨(R u49 Z2588 49),Z7634,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3824,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1293 93),(R Z4833 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2107,Z5733,Z2107,Z2107⟩,⟨(R u120 Z2868 120),(R Z7748 u98 98),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u16 Z578 16),Z4068,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u60 Z1426 60),Z5002,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2248 60),Z6848,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1021,Z4462,Z1021,Z1021⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5287 u79 79) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2483 u80 80),Z7381,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u78 Z282 78),Z3675,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1180,(R Z4744 u8 8),Z1180,Z1180⟩,⟨Z1925,Z5567,Z1925,Z1925⟩,⟨(R (R Z2651 u20 20) u56 56),Z7664,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u78 Z496 78),Z3876,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1343,(R Z4861 u8 8),Z1343,Z1343⟩,⟨Z2156,(R Z5823 u103 103),Z2156,Z2156⟩,⟨(R u120 Z2884 120),Z7777,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z607,(R Z4194 u79 79),Z607,Z607⟩,⟨(R Z1462 u124 124),Z5049,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2275,Z6951,Z2275,Z2275⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1040,(R Z4524 u103 103),Z1040,Z1040⟩,⟨Z1788,(R Z5358 u20 20),Z1788,Z1788⟩,⟨(R u113 Z2513 113),Z7532,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3719,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z4782 u8 8) u79 79),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R Z1971 u98 98),(R Z5627 u103 103),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2731 u125 125),Z7697,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z530,(R Z3996 u8 8),Z530,Z530⟩,⟨Z1369,(R Z4896 u8 8),Z1369,Z1369⟩,⟨(R Z2187 u98 98),(R Z6531 u64 64),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2946,(R Z7807 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4232 u79 79),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1489 93),(R (R Z5214 u79 79) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),Z7107,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3335,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z920,(R Z4296 u20 20),Z920,Z920⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5242 u79 79),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2357 109),Z7230,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z182,Z3591,Z182,Z182⟩,⟨Z1119,Z4602,Z1119,Z1119⟩,⟨Z1828,Z5443,Z1828,Z1828⟩,⟨(R u113 Z2552 113),(R Z7590 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3774,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u120 Z1246 120),(R Z4817 u8 8),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2069,Z5712,Z2069,Z2069⟩,⟨Z2803,(R Z7731 u64 64),Z2803,Z2803⟩⟩,⟨⟨Z565,(R Z4031 u8 8),Z565,Z565⟩,⟨Z1408,Z4966,Z1408,Z1408⟩,⟨Z2236,Z6826,Z2236,Z2236⟩,(R u60 Z3008 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3413,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,Z4363,Z970,Z970⟩,⟨(R Z1628 u64 64),(R Z5266 u79 79),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2409 109),Z7340,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,Z4687,Z1148,Z1148⟩,⟨(R Z1865 u98 98),Z5516,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2602 113),(R Z7643 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z469,Z3840,Z469,Z469⟩,⟨Z1316,(R Z4840 u8 8),Z1316,Z1316⟩,⟨(R u109 Z2121 109),Z5745,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2872 120),(R Z7752 u98 98),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u16 Z583 16),Z4078,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1440,Z5006,Z1440,Z1440⟩,⟨Z2253,(R Z6855 u64 64),Z2253,Z2253⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,Z4487,Z1025,Z1025⟩,⟨Z1723,(R Z5296 u79 79),Z1723,Z1723⟩,⟨(R Z2487 u80 80),Z7493,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u78 Z287 78),Z3682,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1187,(R (R (R Z4768 u8 8) u20 20) u79 79),Z1187,Z1187⟩,⟨Z1937,Z5588,Z1937,Z1937⟩,⟨(R u120 Z2667 120),(R Z7672 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u78 Z502 78),Z3881,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1348,(R Z4869 u8 8),Z1348,Z1348⟩,⟨Z2160,Z5855,Z2160,Z2160⟩,⟨(R u120 Z2888 120),Z7782,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4210 u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z5196 u20 20) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2283,(R Z6994 u98 98),Z2283,Z2283⟩,Z3195⟩⟩,⟨⟨⟨Z141,Z3547,Z141,Z141⟩,⟨(R u29 Z1056 29),Z4531,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1800,(R Z5368 u20 20),Z1800,Z1800⟩,⟨(R u113 Z2517 113),Z7540,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z332,Z3735,Z332,Z332⟩,⟨Z1229,(R (R Z4789 u8 8) u20 20),Z1229,Z1229⟩,⟨(R Z1976 u98 98),Z5653,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2744,Z7702,Z2744,Z2744⟩⟩,⟨⟨Z536,(R Z4005 u8 8),Z536,Z536⟩,⟨Z1382,(R Z4924 u79 79),Z1382,Z1382⟩,⟨Z2198,(R Z6557 u98 98),Z2198,Z2198⟩,⟨(R u60 Z2962 60),Z7819,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4245 u79 79),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1500,(R Z5220 u79 79),Z1500,Z1500⟩,⟨(R u45 Z2312 45),(R Z7128 u98 98),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u127 (R u120 Z3292 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3300 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4258 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),(R Z5226 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),Z7138,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3566,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1083 93),Z4536,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),(R (R Z5392 u20 20) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2523 49),(R Z7545 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3756,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u120 Z1234 120),(R (R Z4797 u8 8) u20 20),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1998,Z5661,Z1998,Z1998⟩,⟨(R u120 Z2763 120),Z7712,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z546,(R Z4011 u8 8),Z546,Z546⟩,⟨Z1389,(R (R Z4929 u79 79) u103 103),Z1389,Z1389⟩,⟨Z2211,(R Z6705 u64 64),Z2211,Z2211⟩,⟨Z2990,(R Z7826 u64 64),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3353,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z930,Z4323,Z930,Z930⟩,⟨(R u29 Z1565 29),(R (R Z5250 u79 79) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7250 u98 98),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z188,Z3613,Z188,Z188⟩,⟨Z1128,(R Z4631 u103 103),Z1128,Z1128⟩,⟨Z1833,Z5457,Z1833,Z1833⟩,⟨Z2575,Z7599,Z2575,Z2575⟩⟩,⟨⟨Z406,Z3800,Z406,Z406⟩,⟨(R u29 Z1260 29),(R Z4824 u8 8),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u120 Z2075 120),Z5720,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7740 u64 64) u98 98),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4054 u79 79),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1413,Z4981,Z1413,Z1413⟩,⟨Z2241,Z6836,Z2241,Z2241⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z984,Z4427,Z984,Z984⟩,⟨(R Z1655 u80 80),(R Z5275 u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u16 Z2453 16),(R Z7353 u98 98),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z257,Z3647,Z257,Z257⟩,⟨Z1167,(R Z4736 u8 8),Z1167,Z1167⟩,⟨(R Z1870 u98 98),Z5535,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2613 113),(R Z7649 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z483,Z3861,Z483,Z483⟩,⟨Z1330,(R (R Z4851 u8 8) u103 103),Z1330,Z1330⟩,⟨Z2139,Z5781,Z2139,Z2139⟩,⟨(R u120 Z2877 120),Z7769,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z594,Z4095,Z594,Z594⟩,⟨Z1447,Z5016,Z1447,Z1447⟩,⟨(R u60 Z2259 60),Z6863,(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u60 Z3076 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1033,Z4515,Z1033,Z1033⟩,⟨Z1736,(R Z5318 u20 20),Z1736,Z1736⟩,⟨(R u49 Z2505 49),(R Z7521 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3707,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1197,(R (R Z4773 u8 8) u79 79),Z1197,Z1197⟩,⟨Z1947,Z5601,Z1947,Z1947⟩,⟨(R u49 Z2682 49),(R Z7688 u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z513,(R (R Z3983 u8 8) u79 79),Z513,Z513⟩,⟨Z1355,(R (R Z4878 u8 8) u103 103),Z1355,Z1355⟩,⟨Z2175,(R Z6255 u98 98),Z2175,Z2175⟩,⟨Z2916,(R Z7793 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4219 u79 79),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1477 29),(R (R Z5201 u20 20) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2293 u124 124),Z7016,(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4272 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5233 u79 79),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2330 45),Z7152,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z174,Z3572,Z174,Z174⟩,⟨Z1102,Z4555,Z1102,Z1102⟩,⟨Z1821,Z5420,Z1821,Z1821⟩,⟨(R u49 Z2528 49),(R Z7565 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z383,Z3761,Z383,Z383⟩,⟨Z1238,(R Z4804 u8 8),Z1238,Z1238⟩,⟨Z2031,Z5688,Z2031,Z2031⟩,⟨(R u120 Z2772 120),Z7716,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z558,(R Z4016 u8 8),Z558,Z558⟩,⟨Z1395,(R Z4935 u79 79),Z1395,Z1395⟩,⟨Z2222,Z6768,Z2222,Z2222⟩,⟨(R Z2995 u124 124),Z7840,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3363,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,Z4330,Z936,Z936⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5256 u79 79),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2382,Z7275,Z2382,Z2382⟩⟩,⟨⟨Z192,Z3617,Z192,Z192⟩,⟨Z1140,Z4652,Z1140,Z1140⟩,⟨Z1837,Z5468,Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z7624,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3820,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),(R Z4829 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),(R Z5727 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 (R u120 Z2822 120) 127),(R Z7744 u98 98),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z574,(R Z4060 u20 20),Z574,Z574⟩,⟨Z1419,Z4991,Z1419,Z1419⟩,⟨(R u60 Z2245 60),(R Z6842 u98 98),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3464,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1018,Z4443,Z1018,Z1018⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5283 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2473,Z7363,Z2473,Z2473⟩⟩,⟨⟨Z276,Z3671,Z276,Z276⟩,⟨Z1175,(R Z4741 u8 8),Z1175,Z1175⟩,⟨(R u109 Z1906 109),Z5546,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),Z7654,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z489,Z3873,Z489,Z489⟩,⟨Z1336,(R Z4857 u8 8),Z1336,Z1336⟩,⟨Z2150,Z5802,Z2150,Z2150⟩,⟨(R u120 Z2881 120),Z7773,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z601,Z4104,Z601,Z601⟩,⟨Z1456,Z5036,Z1456,Z1456⟩,⟨Z2270,Z6875,Z2270,Z2270⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3531,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1037,Z4519,Z1037,Z1037⟩,⟨Z1772,(R Z5345 u20 20),Z1772,Z1772⟩,⟨(R u113 Z2510 113),(R Z7525 u98 98),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z315,Z3715,Z315,Z315⟩,⟨Z1203,(R (R Z4777 u8 8) u79 79),Z1203,Z1203⟩,⟨Z1954,Z5610,Z1954,Z1954⟩,⟨(R u113 Z2719 113),(R Z7692 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z522,(R Z3990 u8 8),Z522,Z522⟩,⟨Z1359,(R Z4887 u8 8),Z1359,Z1359⟩,⟨(R Z2184 u98 98),Z6483,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u113 Z2933 113),Z7799,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4227 u79 79),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1484 93),(R Z5211 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z7057,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z905 u20 20),(R (R Z4282 u20 20) u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1533 93),(R (R Z5239 u79 79) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),(R Z7169 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z179,Z3579,Z179,Z179⟩,⟨Z1114,Z4572,Z1114,Z1114⟩,⟨Z1825,Z5436,Z1825,Z1825⟩,⟨(R u49 Z2532 49),Z7585,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z392,Z3765,Z392,Z392⟩,⟨(R u120 Z1242 120),(R Z4808 u8 8),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5709 u103 103),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u120 Z2776 120),Z7724,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z562,(R Z4027 u8 8),Z562,Z562⟩,⟨Z1404,(R Z4947 u20 20),Z1404,Z1404⟩,⟨Z2229,Z6820,Z2229,Z2229⟩,⟨Z2999,(R Z7850 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3378,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z967,Z4350,Z967,Z967⟩,⟨Z1606,(R Z5261 u79 79),Z1606,Z1606⟩,⟨(R u45 Z2393 45),Z7332,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z218,Z3632,Z218,Z218⟩,⟨Z1145,Z4667,Z1145,Z1145⟩,⟨Z1853,Z5494,Z1853,Z1853⟩,⟨(R u49 Z2589 49),Z7636,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z455 u77 77),Z3825,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1304,(R Z4836 u8 8),Z1304,Z1304⟩,⟨(R u109 Z2110 109),Z5736,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2869 120),(R Z7749 u98 98),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z579,Z4071,Z579,Z579⟩,⟨(R u60 Z1429 60),Z5003,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2249,Z6849,Z2249,Z2249⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1022,Z4463,Z1022,Z1022⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5290 u79 79) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2484 u80 80),(R Z7382 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u78 Z284 78),Z3677,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1181,(R Z4745 u8 8),Z1181,Z1181⟩,⟨Z1927,Z5572,Z1927,Z1927⟩,⟨(R u120 Z2660 120),Z7665,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u78 Z497 78),Z3877,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1345,(R Z4862 u8 8),Z1345,Z1345⟩,⟨Z2157,(R Z5830 u103 103),Z2157,Z2157⟩,⟨(R u120 Z2885 120),Z7778,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z611,(R Z4195 u79 79),Z611,Z611⟩,⟨(R Z1463 u124 124),(R (R Z5193 u20 20) u79 79),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2277,Z6984,Z2277,Z2277⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1041,Z4527,Z1041,Z1041⟩,⟨Z1789,(R Z5363 u20 20),Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z7533,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3721,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4784 u8 8) u20 20),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z1972 u98 98),Z5633,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2734,Z7698,Z2734,Z2734⟩⟩,⟨⟨Z531,(R Z3998 u8 8),Z531,Z531⟩,⟨Z1370,(R (R Z4921 u20 20) u79 79),Z1370,Z1370⟩,⟨(R Z2188 u98 98),(R Z6535 u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u60 Z2949 60),Z7809,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4234 u79 79),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1490 93),(R Z5215 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),(R Z7117 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,(R Z4306 u20 20),Z921,Z921⟩,⟨(R u29 Z1554 29),(R Z5245 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2358 109),Z7235,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z184,Z3593,Z184,Z184⟩,⟨Z1120,Z4603,Z1120,Z1120⟩,⟨Z1829,Z5449,Z1829,Z1829⟩,⟨(R u113 Z2553 113),(R Z7591 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3793,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u120 Z1247 120),(R (R Z4818 u8 8) u103 103),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u120 Z2070 120),Z5715,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2806,(R Z7733 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u16 Z566 16),(R Z4032 u8 8),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1409,Z4968,Z1409,Z1409⟩,⟨Z2237,Z6831,Z2237,Z2237⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z979,Z4379,Z979,Z979⟩,⟨Z1639,(R Z5268 u79 79),Z1639,Z1639⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7344,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3641,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1149,Z4703,Z1149,Z1149⟩,⟨(R Z1866 u98 98),Z5527,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2603 113),(R Z7644 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z475,Z3854,Z475,Z475⟩,⟨Z1321,(R Z4844 u8 8),Z1321,Z1321⟩,⟨(R u109 Z2122 109),Z5756,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2873 120),(R (R Z7753 u64 64) u98 98),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u16 Z584 16),Z4079,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1441,Z5007,Z1441,Z1441⟩,⟨(R u60 Z2254 60),Z6856,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1027,Z4495,Z1027,Z1027⟩,⟨Z1725,(R Z5298 u79 79),Z1725,Z1725⟩,⟨(R u49 Z2491 49),Z7504,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u78 Z288 78),Z3683,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1191,(R (R Z4769 u8 8) u79 79),Z1191,Z1191⟩,⟨Z1940,Z5593,Z1940,Z1940⟩,⟨Z2670,Z7675,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z503 78),(R Z3974 u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1349,(R Z4871 u8 8),Z1349,Z1349⟩,⟨Z2162,Z6017,Z2162,Z2162⟩,⟨(R u120 Z2889 120),Z7784,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4211 u79 79),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1471 29),(R (R Z5197 u20 20) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2286,(R Z6995 u98 98),Z2286,Z2286⟩,Z3196⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3550,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u93 Z1070 93),Z4532,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),(R Z5371 u20 20),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2518 113),Z7541,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3737,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1230,(R (R Z4790 u8 8) u20 20),Z1230,Z1230⟩,⟨Z1978,Z5654,Z1978,Z1978⟩,⟨Z2753,(R Z7704 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z537,(R Z4006 u8 8),Z537,Z537⟩,⟨Z1383,(R Z4925 u79 79),Z1383,Z1383⟩,⟨Z2199,(R Z6597 u64 64),Z2199,Z2199⟩,⟨Z2965,Z7820,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z787 16),(R Z4247 u79 79),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1501 29),(R Z5222 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),(R Z7130 u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z3304 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4260 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z5227 u79 79) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),Z7139,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3568,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1091,Z4546,Z1091,Z1091⟩,⟨Z1818,(R Z5398 u20 20),Z1818,Z1818⟩,⟨(R u49 Z2524 49),Z7546,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3758,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1235,(R Z4799 u8 8),Z1235,Z1235⟩,⟨Z1999,Z5667,Z1999,Z1999⟩,⟨(R u120 Z2764 120),Z7713,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z547,(R Z4012 u8 8),Z547,Z547⟩,⟨Z1390,(R Z4930 u79 79),Z1390,Z1390⟩,⟨Z2212,Z6745,Z2212,Z2212⟩,⟨Z2991,(R Z7829 u64 64),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3355,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,Z4326,Z932,Z932⟩,⟨(R u29 Z1567 29),(R Z5251 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2363 109),(R Z7251 u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z189,Z3614,Z189,Z189⟩,⟨Z1131,(R Z4632 u103 103),Z1131,Z1131⟩,⟨Z1834,Z5458,Z1834,Z1834⟩,⟨(R u49 Z2576 49),(R Z7604 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3811,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1261 29),(R Z4826 u8 8),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u120 Z2076 120),Z5723,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2817 120),(R Z7741 u98 98),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4055 u79 79),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1414,Z4982,Z1414,Z1414⟩,⟨Z2242,(R Z6839 u98 98),Z2242,Z2242⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3460,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z985,Z4428,Z985,Z985⟩,⟨(R Z1656 u80 80),(R Z5278 u79 79),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2456 u64 64),(R Z7355 u98 98),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z266,Z3649,Z266,Z266⟩,⟨Z1169,(R Z4737 u8 8),Z1169,Z1169⟩,⟨Z1871,Z5536,Z1871,Z1871⟩,⟨(R u113 Z2614 113),(R (R Z7651 u64 64) u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z485 u14 14),Z3864,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1332,(R Z4852 u8 8),Z1332,Z1332⟩,⟨Z2140,(R Z5791 u103 103),Z2140,Z2140⟩,⟨(R u120 Z2878 120),Z7770,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z595,Z4099,Z595,Z595⟩,⟨Z1450,Z5022,Z1450,Z1450⟩,⟨(R u60 Z2261 60),Z6866,(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1034,Z4516,Z1034,Z1034⟩,⟨Z1737,(R Z5322 u20 20),Z1737,Z1737⟩,⟨(R u113 Z2506 113),(R Z7522 u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z296,Z3708,Z296,Z296⟩,⟨Z1198,(R (R Z4774 u8 8) u79 79),Z1198,Z1198⟩,⟨Z1948,Z5602,Z1948,Z1948⟩,⟨(R u113 Z2708 113),(R Z7689 u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z517,(R (R Z3984 u8 8) u79 79),Z517,Z517⟩,⟨Z1356,(R (R Z4881 u8 8) u103 103),Z1356,Z1356⟩,⟨Z2178,(R Z6291 u64 64),Z2178,Z2178⟩,⟨(R u113 Z2921 113),(R Z7795 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4220 u79 79),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1479 29),(R (R Z5203 u20 20) u79 79),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R Z2294 u124 124),Z7017,(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,(R Z4274 u20 20),Z883,Z883⟩,⟨(R u93 Z1530 93),(R Z5236 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),Z7155,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z175,Z3574,Z175,Z175⟩,⟨Z1107,Z4569,Z1107,Z1107⟩,⟨Z1822,Z5426,Z1822,Z1822⟩,⟨(R u49 Z2529 49),Z7570,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z385,Z3762,Z385,Z385⟩,⟨Z1239,(R (R Z4805 u8 8) u103 103),Z1239,Z1239⟩,⟨Z2032,Z5693,Z2032,Z2032⟩,⟨(R u120 Z2773 120),(R Z7717 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4019 u8 8) u103 103),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1396,(R Z4941 u20 20),Z1396,Z1396⟩,⟨Z2223,Z6775,Z2223,Z2223⟩,⟨(R Z2996 u124 124),(R Z7841 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨(R Z959 u20 20),Z4343,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1590 93),(R Z5258 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),Z7284,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z193,Z3618,Z193,Z193⟩,⟨Z1142,Z4655,Z1142,Z1142⟩,⟨Z1838,Z5476,Z1838,Z1838⟩,⟨(R u49 Z2586 49),(R Z7629 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3821,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1287 93),(R Z4831 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2089 45),(R Z5730 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u127 Z2831 127),(R Z7745 u98 98),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u16 Z576 16),Z4062,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u60 Z1420 60),Z4992,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2246,(R Z6845 u98 98),Z2246,Z2246⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨Z88,Z3467,Z88,Z88⟩,⟨Z1019,Z4451,Z1019,Z1019⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5285 u79 79) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2475,Z7364,Z2475,Z2475⟩⟩,⟨⟨Z277,Z3672,Z277,Z277⟩,⟨Z1177,(R Z4742 u8 8),Z1177,Z1177⟩,⟨(R Z1920 u103 103),Z5554,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2628,(R Z7659 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u78 Z491 78),Z3874,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1337,(R Z4859 u8 8),Z1337,Z1337⟩,⟨Z2151,Z5809,Z2151,Z2151⟩,⟨(R u120 Z2882 120),(R Z7775 u64 64),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z605,Z4115,Z605,Z605⟩,⟨Z1460,Z5037,Z1460,Z1460⟩,⟨Z2272,(R Z6882 u64 64),Z2272,Z2272⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3533,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1038,Z4520,Z1038,Z1038⟩,⟨Z1782,(R Z5347 u20 20),Z1782,Z1782⟩,⟨(R u113 Z2511 113),(R (R Z7530 u64 64) u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z320,Z3716,Z320,Z320⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4778 u8 8) u79 79),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1960,Z5612,Z1960,Z1960⟩,⟨(R u113 Z2720 113),(R Z7694 u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z528,(R Z3991 u8 8),Z528,Z528⟩,⟨Z1360,(R Z4889 u8 8),Z1360,Z1360⟩,⟨Z2185,Z6521,Z2185,Z2185⟩,⟨(R u113 Z2934 113),Z7800,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4228 u79 79),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1485 93),(R Z5212 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2301 45),Z7087,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z906 u20 20),(R Z4294 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5240 u79 79),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2337 45),(R Z7171 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z180,Z3585,Z180,Z180⟩,⟨Z1116,Z4595,Z1116,Z1116⟩,⟨Z1826,Z5438,Z1826,Z1826⟩,⟨(R u113 Z2549 113),(R Z7588 u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z395,Z3767,Z395,Z395⟩,⟨(R u120 Z1243 120),(R Z4813 u8 8),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2067,Z5710,Z2067,Z2067⟩,⟨Z2785,Z7727,Z2785,Z2785⟩⟩,⟨⟨(R Z563 u79 79),(R Z4029 u8 8),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1406,Z4955,Z1406,Z1406⟩,⟨Z2232,Z6821,Z2232,Z2232⟩,(R u60 Z3003 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z968,Z4351,Z968,Z968⟩,⟨(R u16 Z1614 16),(R Z5262 u79 79),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u45 Z2395 45),Z7334,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3633,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,Z4675,Z1146,Z1146⟩,⟨Z1854,Z5501,Z1854,Z1854⟩,⟨(R u49 Z2590 49),Z7640,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,⟨Z1307,(R Z4838 u8 8),Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z5738,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2870 120),(R Z7750 u98 98),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z580,Z4075,Z580,Z580⟩,⟨(R u60 Z1432 60),(R Z5004 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2250 60),Z6850,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,Z4471,Z1023,Z1023⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5292 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2485 u80 80),(R Z7396 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z285,Z3679,Z285,Z285⟩,⟨Z1182,(R Z4746 u8 8),Z1182,Z1182⟩,⟨Z1930,Z5579,Z1930,Z1930⟩,⟨(R u120 Z2661 120),Z7667,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u78 Z498 78),Z3878,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1346,(R Z4863 u8 8),Z1346,Z1346⟩,⟨Z2158,Z5838,Z2158,Z2158⟩,⟨(R u120 Z2886 120),Z7779,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4198 u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1464 u124 124),(R (R Z5194 u20 20) u79 79),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2279,(R Z6991 u64 64),Z2279,Z2279⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3545,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1042,Z4528,Z1042,Z1042⟩,⟨Z1791,(R Z5364 u20 20),Z1791,Z1791⟩,⟨(R u113 Z2515 113),(R Z7538 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3722,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z4785 u8 8) u20 20),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R Z1973 u98 98),Z5638,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2742,Z7699,Z2742,Z2742⟩⟩,⟨⟨Z533,(R Z3999 u8 8),Z533,Z533⟩,⟨Z1380,(R Z4922 u79 79),Z1380,Z1380⟩,⟨Z2189,(R Z6541 u98 98),Z2189,Z2189⟩,⟨(R u60 Z2958 60),(R Z7816 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z750,(R Z4235 u79 79),Z750,Z750⟩,⟨(R u93 Z1493 93),(R Z5216 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2307 45),Z7121,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z923,Z4316,Z923,Z923⟩,⟨(R u29 Z1555 29),(R Z5247 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7241,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z185,Z3594,Z185,Z185⟩,⟨Z1121,Z4604,Z1121,Z1121⟩,⟨Z1830,Z5454,Z1830,Z1830⟩,⟨(R u113 Z2555 113),(R (R Z7596 u64 64) u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3794,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1248,(R Z4819 u8 8),Z1248,Z1248⟩,⟨Z2071,(R Z5717 u103 103),Z2071,Z2071⟩,⟨(R (R Z2808 u56 56) u63 63),(R Z7734 u98 98),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z567,(R Z4042 u8 8),Z567,Z567⟩,⟨Z1410,Z4974,Z1410,Z1410⟩,⟨Z2238,Z6832,Z2238,Z2238⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3422,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,(R Z4392 u103 103),Z980,Z980⟩,⟨Z1645,(R (R Z5269 u79 79) u103 103),Z1645,Z1645⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7346,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3642,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1154,Z4704,Z1154,Z1154⟩,⟨(R Z1867 u98 98),Z5532,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2604 113),(R Z7645 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z479,Z3858,Z479,Z479⟩,⟨Z1322,(R Z4847 u8 8),Z1322,Z1322⟩,⟨Z2133,(R Z5763 u103 103),Z2133,Z2133⟩,⟨(R u120 Z2874 120),(R (R Z7758 u64 64) u98 98),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z585,Z4080,Z585,Z585⟩,⟨Z1442,Z5010,Z1442,Z1442⟩,⟨Z2255,Z6857,Z2255,Z2255⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3500,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1029,Z4496,Z1029,Z1029⟩,⟨Z1729,(R Z5301 u79 79),Z1729,Z1729⟩,⟨(R u49 Z2493 49),Z7509,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z289,Z3684,Z289,Z289⟩,⟨Z1193,(R (R Z4770 u8 8) u79 79),Z1193,Z1193⟩,⟨Z1943,Z5598,Z1943,Z1943⟩,⟨(R u120 Z2673 120),Z7679,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u78 Z504 78),(R Z3975 u8 8),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1352,(R Z4874 u8 8),Z1352,Z1352⟩,⟨Z2165,Z6089,Z2165,Z2165⟩,⟨(R u120 Z2890 120),(R Z7786 u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4212 u79 79),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1472 29),(R (R Z5198 u20 20) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2289 u124 124),Z7002,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3197⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3551,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1076 93),Z4533,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1813 u103 103),(R Z5376 u20 20),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2519 113),Z7542,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3738,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u120 Z1231 120),(R (R Z4792 u8 8) u20 20),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1983,(R Z5655 u103 103),Z1983,Z1983⟩,⟨Z2754,Z7705,Z2754,Z2754⟩⟩,⟨⟨Z538,(R Z4007 u8 8),Z538,Z538⟩,⟨Z1384,(R Z4926 u79 79),Z1384,Z1384⟩,⟨Z2204,Z6619,Z2204,Z2204⟩,⟨Z2978,Z7821,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z796 16),(R Z4248 u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1502 29),(R Z5223 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),(R Z7131 u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u120 Z3305 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4262 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5228 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z7144 u64 64),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨Z172,Z3569,Z172,Z172⟩,⟨Z1095,Z4547,Z1095,Z1095⟩,⟨Z1819,(R Z5403 u20 20),Z1819,Z1819⟩,⟨(R u49 Z2525 49),(R Z7551 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z380,Z3759,Z380,Z380⟩,⟨(R u120 Z1236 120),(R Z4800 u8 8),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2001,Z5675,Z2001,Z2001⟩,⟨Z2769,Z7714,Z2769,Z2769⟩⟩,⟨⟨Z548,(R Z4014 u8 8),Z548,Z548⟩,⟨Z1392,(R Z4931 u79 79),Z1392,Z1392⟩,⟨Z2214,Z6753,Z2214,Z2214⟩,⟨(R Z2993 u124 124),Z7830,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z4327,Z933,Z933⟩,⟨(R u93 Z1580 93),(R Z5252 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7257,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z190,Z3615,Z190,Z190⟩,⟨Z1137,(R Z4643 u103 103),Z1137,Z1137⟩,⟨Z1835,Z5459,Z1835,Z1835⟩,⟨(R u49 Z2577 49),Z7612,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3813,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1267 29),(R Z4827 u8 8),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2078 u103 103),(R Z5725 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u127 (R u120 Z2818 120) 127),(R Z7742 u98 98),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4056 u79 79),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1416,Z4984,Z1416,Z1416⟩,⟨Z2243,(R Z6840 u98 98),Z2243,Z2243⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,Z4431,Z986,Z986⟩,⟨(R Z1657 u80 80),(R Z5279 u79 79),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2466,(R Z7356 u98 98),Z2466,Z2466⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3651,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1172,(R Z4739 u8 8),Z1172,Z1172⟩,⟨(R u45 Z1873 45),Z5537,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2615 113),Z7652,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3866,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1333,(R Z4853 u8 8),Z1333,Z1333⟩,⟨Z2145,Z5797,Z2145,Z2145⟩,⟨(R u120 Z2879 120),Z7771,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z599,Z4102,Z599,Z599⟩,⟨Z1451,Z5024,Z1451,Z1451⟩,⟨(R u60 Z2262 60),(R Z6868 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3528,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1035,Z4517,Z1035,Z1035⟩,⟨Z1765,(R Z5328 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2508 113),(R Z7523 u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z300,Z3710,Z300,Z300⟩,⟨Z1199,(R (R Z4775 u8 8) u79 79),Z1199,Z1199⟩,⟨Z1949,Z5603,Z1949,Z1949⟩,⟨(R u113 Z2713 113),(R Z7690 u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z518,(R (R Z3986 u8 8) u20 20),Z518,Z518⟩,⟨Z1357,(R Z4883 u8 8),Z1357,Z1357⟩,⟨Z2181,Z6369,Z2181,Z2181⟩,⟨(R u113 Z2927 113),Z7797,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4223 u79 79) u103 103),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u29 Z1480 29),(R (R Z5206 u20 20) u79 79),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2297 45),Z7019,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z900,(R Z4276 u20 20),Z900,Z900⟩,⟨(R u93 Z1531 93),(R Z5237 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z7164,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z176,Z3575,Z176,Z176⟩,⟨Z1108,Z4570,Z1108,Z1108⟩,⟨Z1823,Z5432,Z1823,Z1823⟩,⟨(R u49 Z2530 49),Z7575,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z386,Z3763,Z386,Z386⟩,⟨(R u120 Z1240 120),(R Z4806 u8 8),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2035,Z5700,Z2035,Z2035⟩,⟨(R u120 Z2774 120),Z7720,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4020 u8 8) u103 103),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1401,(R Z4942 u20 20),Z1401,Z1401⟩,⟨Z2224,Z6798,Z2224,Z2224⟩,⟨Z2997,Z7843,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3373,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z960 u20 20),Z4346,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5259 u79 79),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2384 45),(R Z7291 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z194,Z3619,Z194,Z194⟩,⟨Z1143,Z4656,Z1143,Z1143⟩,⟨Z1840,(R Z5483 u103 103),Z1840,Z1840⟩,⟨(R u49 Z2587 49),(R Z7631 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3823,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1292 93),(R Z4832 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2090 45),Z5732,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2867 120),(R (R Z7747 u64 64) u98 98),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u16 Z577 16),Z4064,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u60 Z1423 60),Z4997,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2247,(R (R Z6847 u64 64) u98 98),Z2247,Z2247⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3471,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1020,Z4452,Z1020,Z1020⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5286 u79 79) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2482,Z7380,Z2482,Z2482⟩⟩,⟨⟨(R u78 Z281 78),Z3674,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1179,(R (R Z4743 u8 8) u103 103),Z1179,Z1179⟩,⟨Z1924,(R Z5561 u103 103),Z1924,Z1924⟩,⟨(R u60 Z2642 60),Z7660,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u78 Z492 78),Z3875,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1341,(R (R Z4860 u8 8) u103 103),Z1341,Z1341⟩,⟨Z2154,(R Z5818 u103 103),Z2154,Z2154⟩,⟨(R u120 Z2883 120),Z7776,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z606,(R (R Z4190 u20 20) u79 79),Z606,Z606⟩,⟨(R Z1461 u124 124),Z5042,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2273,Z6925,Z2273,Z2273⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3534,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1039,(R Z4523 u103 103),Z1039,Z1039⟩,⟨Z1787,(R Z5353 u20 20),Z1787,Z1787⟩,⟨(R u113 Z2512 113),Z7531,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3718,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z4779 u8 8) u79 79),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1966,Z5620,Z1966,Z1966⟩,⟨(R u113 Z2726 113),(R (R Z7696 u64 64) u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z529,(R Z3994 u8 8),Z529,Z529⟩,⟨Z1368,(R Z4892 u8 8),Z1368,Z1368⟩,⟨(R Z2186 u98 98),(R Z6529 u64 64),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z2942 u125 125),(R Z7802 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4231 u79 79),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 Z1486 93),(R Z5213 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),(R Z7106 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z907 u20 20),(R Z4295 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1535 93),(R Z5241 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),Z7207,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z181,Z3589,Z181,Z181⟩,⟨Z1117,Z4599,Z1117,Z1117⟩,⟨Z1827,Z5441,Z1827,Z1827⟩,⟨(R u113 Z2550 113),(R Z7589 u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z398,Z3773,Z398,Z398⟩,⟨(R u120 Z1245 120),(R Z4815 u8 8),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u120 Z2068 120),Z5711,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2787,Z7730,Z2787,Z2787⟩⟩,⟨⟨(R Z564 u79 79),(R Z4030 u8 8),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1407,Z4961,Z1407,Z1407⟩,⟨Z2235,Z6822,Z2235,Z2235⟩,(R u60 Z3007 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3390,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z4352,Z969,Z969⟩,⟨(R u16 Z1623 16),(R Z5263 u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2397 45),Z7335,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3637,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1147,Z4676,Z1147,Z1147⟩,⟨Z1864,Z5510,Z1864,Z1864⟩,⟨(R u49 Z2591 49),(R Z7642 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z463,Z3837,Z463,Z463⟩,⟨Z1315,(R Z4839 u8 8),Z1315,Z1315⟩,⟨(R u109 Z2116 109),Z5741,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2871 120),(R Z7751 u98 98),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u16 Z582 16),Z4077,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1434 u20 20),Z5005,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u60 Z2252 60),Z6853,(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3495,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1024,Z4479,Z1024,Z1024⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5293 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2486 u80 80),(R Z7397 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z286,Z3680,Z286,Z286⟩,⟨Z1186,(R Z4749 u8 8),Z1186,Z1186⟩,⟨Z1936,Z5587,Z1936,Z1936⟩,⟨Z2664,Z7670,Z2664,Z2664⟩⟩,⟨⟨Z501,Z3879,Z501,Z501⟩,⟨Z1347,(R Z4866 u8 8),Z1347,Z1347⟩,⟨Z2159,Z5845,Z2159,Z2159⟩,⟨(R u120 Z2887 120),(R Z7781 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4203 u79 79),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1465 u124 124),(R (R Z5195 u20 20) u79 79),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2281,(R Z6992 u98 98),Z2281,Z2281⟩,Z3183⟩⟩,⟨⟨⟨Z139,Z3546,Z139,Z139⟩,⟨(R u29 Z1044 29),Z4529,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1799,(R Z5366 u20 20),Z1799,Z1799⟩,⟨(R u113 Z2516 113),Z7539,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z329,Z3733,Z329,Z329⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R Z4788 u8 8) u20 20),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1974,Z5645,Z1974,Z1974⟩,⟨Z2743,Z7701,Z2743,Z2743⟩⟩,⟨⟨Z534,(R Z4000 u8 8),Z534,Z534⟩,⟨Z1381,(R Z4923 u79 79),Z1381,Z1381⟩,⟨Z2197,(R Z6543 u98 98),Z2197,Z2197⟩,⟨(R u60 Z2959 60),Z7818,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4236 u79 79),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5217 u79 79),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2310 45),Z7125,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z4318,Z926,Z926⟩,⟨(R u29 Z1556 29),(R Z5248 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),Z7245,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z186,Z3595,Z186,Z186⟩,⟨Z1124,Z4615,Z1124,Z1124⟩,⟨Z1831,Z5455,Z1831,Z1831⟩,⟨(R u113 Z2557 113),Z7597,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3797,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1254,(R Z4820 u8 8),Z1254,Z1254⟩,⟨(R u120 Z2072 120),Z5718,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z7735 u98 98),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z568,(R Z4043 u8 8),Z568,Z568⟩,⟨Z1411,Z4979,Z1411,Z1411⟩,⟨Z2239,Z6834,Z2239,Z2239⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3424,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,Z4402,Z982,Z982⟩,⟨Z1650,(R Z5270 u79 79),Z1650,Z1650⟩,⟨Z2435,Z7349,Z2435,Z2435⟩⟩,⟨⟨(R Z244 u77 77),Z3644,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1155,(R (R Z4734 u8 8) u79 79),Z1155,Z1155⟩,⟨(R Z1868 u98 98),Z5533,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2605 113),(R Z7646 u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3859,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1323,(R Z4849 u8 8),Z1323,Z1323⟩,⟨Z2136,Z5769,Z2136,Z2136⟩,⟨(R u120 Z2875 120),(R (R Z7762 u64 64) u98 98),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z589,Z4087,Z589,Z589⟩,⟨Z1444,Z5014,Z1444,Z1444⟩,⟨(R u60 Z2256 60),Z6860,(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3501,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1031,Z4507,Z1031,Z1031⟩,⟨Z1730,(R Z5305 u79 79),Z1730,Z1730⟩,⟨(R u49 Z2497 49),Z7513,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3689,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1195,(R (R Z4771 u8 8) u79 79),Z1195,Z1195⟩,⟨Z1945,Z5599,Z1945,Z1945⟩,⟨(R Z2678 u124 124),(R Z7684 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z509,(R Z3976 u8 8),Z509,Z509⟩,⟨Z1353,(R (R Z4876 u8 8) u103 103),Z1353,Z1353⟩,⟨Z2166,Z6123,Z2166,Z2166⟩,⟨Z2893,Z7788,Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4214 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1473 29),(R (R Z5199 u20 20) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2291 u124 124),Z7003,(R Z2291 u124 124),(R Z2291 u124 124)⟩,(R Z3205 u125 125)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3563,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1077 93),Z4534,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1814 u103 103),(R Z5377 u20 20),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2521 113),Z7543,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3739,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1232,(R (R Z4793 u8 8) u20 20),Z1232,Z1232⟩,⟨Z1984,Z5656,Z1984,Z1984⟩,⟨(R Z2757 u56 56),Z7708,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z541,(R Z4008 u8 8),Z541,Z541⟩,⟨Z1385,(R Z4927 u79 79),Z1385,Z1385⟩,⟨Z2209,(R Z6627 u64 64),Z2209,Z2209⟩,⟨Z2979,(R Z7822 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z4254 u20 20),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u29 Z1504 29),(R Z5224 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2315 109),(R Z7134 u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u127 (R u120 Z3298 120) 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30469 ok30469)
