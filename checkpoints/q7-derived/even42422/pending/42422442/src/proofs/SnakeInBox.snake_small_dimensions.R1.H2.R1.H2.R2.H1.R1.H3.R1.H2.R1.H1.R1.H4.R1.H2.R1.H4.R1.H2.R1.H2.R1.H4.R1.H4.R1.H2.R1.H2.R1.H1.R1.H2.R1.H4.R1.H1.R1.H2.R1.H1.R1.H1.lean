import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s36481 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 7674512142180183867400) (lf 90117)) (node (lf 999903581552459918) (lf 123151745351747) (lf 8781623039076013375510) (lf 999903581552459918)) (node (lf 1564735) (lf 810742495758942252) (lf 9076861052532334362712) (lf 1564735)) (node (lf 53332287299617) (lf 936833943771676680) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9740205143286557491204) (lf 3178833) (lf 9076689871766028861448) (lf 9740205143286557491204)) (node (lf 1417261) (lf 6641539518842936737816) (lf 1071975465952673824) (lf 1417261)) (node (lf 48933166964745) (lf 963865983540903982) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638249700) (lf 85222083657748) (lf 15638249700) (lf 15638249700))) (node (node (lf 46731190542357) (lf 107212584878104) (lf 7969732108252646506510) (lf 46731190542357)) (node (lf 8929043885775664726162) (lf 6420178592157042720796) (lf 936839987327270950) (lf 8929043885775664726162)) (node (lf 119311307530437) (lf 1135007169977614390) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507124990160) (lf 936838892849070116) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 48930482233367) (lf 94563100622883) (lf 7231952420594004721684) (lf 48930482233367)) (node (lf 4362543157) (lf 774706002426953758) (lf 1044942878038065208) (lf 4362543157)) (node (lf 123709622509721) (lf 15033172040) (lf 123709622509721) (lf 123709622509721)) (node (lf 1024065) (lf 127556502716443) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1597579) (lf 3309873) (lf 747672307484590088) (lf 1597579)) (node (lf 303139) (lf 622659) (lf 1062939679260966944) (lf 303139)) (node (lf 4362543153) (lf 105564659515436) (lf 4362543153) (lf 4362543153)) (node (lf 1892581) (lf 747682759690207244) (lf 1892581) (lf 1892581))) (node (node (lf 9887797112474035109892) (lf 3539287) (lf 828739301008474124) (lf 9887797112474035109892)) (node (lf 130303739125901) (lf 783709902878392344) (lf 1044926384021225508) (lf 130303739125901)) (node (lf 100344827885064449117683724) (lf 100067638165556) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016382146554406048989228) (lf 828747553654112278) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117110136316053) (lf 85766739353628) (lf 1044936278149627918) (lf 117110136316053)) (node (lf 101716973625493) (lf 8855220867485170778140) (lf 8707755006783841157158) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 105558351347776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852433461) (lf 1130517866820010022) (lf 7852433461) (lf 7852433461))) (node (node (lf 84628054252200188107194376) (lf 864786796906020910) (lf 1062977065341255700) (lf 84628054252200188107194376)) (node (lf 864792845495992472) (lf 9297969747952281223198) (lf 1099005864776204344) (lf 864792845495992472)) (node (lf 680011) (lf 963886874261880910) (lf 680011) (lf 680011)) (node (lf 3449251) (lf 1062958374113345606) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 1044925282630533128) (lf 11074084997)) (node (lf 1368103) (lf 14228676692) (lf 15569649696) (lf 1368103)) (node (lf 1630403) (lf 116559775957036) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1098963530625744908) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961593097067773902854) (lf 3309933) (lf 127552744456204) (lf 9961593097067773902854)) (node (lf 61026049777679) (lf 8264961083723387158552) (lf 7969822192339821985828) (lf 61026049777679)) (node (lf 53331750412361) (lf 12080185396) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856700463) (lf 91267719807008) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 84022336846697872777953286) (lf 10940022812) (lf 675621310113693716) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855638) (lf 8265006121918684200988) (lf 1062950674377408560) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 12885540928) (lf 135804250415303) (lf 135804250415303)) (node (lf 13798700558169410289718) (lf 138001997414448) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 237595) (lf 1135006073083625524) (lf 7231862349700968775702) (lf 237595)) (node (lf 2056381) (lf 105563719991326) (lf 9076770969544670511172) (lf 2056381)) (node (lf 1663131) (lf 123159530176596) (lf 1663131) (lf 1663131)) (node (lf 3244303) (lf 1130538760359821392) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617434119) (lf 3342663) (lf 1062924286098276360) (lf 2617434119)) (node (lf 3825524745) (lf 16912449603) (lf 1071964470836232224) (lf 3825524745)) (node (lf 47834058006599) (lf 7896026214343152943150) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798663) (lf 936833944174329870) (lf 7986798663) (lf 7986798663))) (node (node (lf 114358739894408) (lf 3473789) (lf 6124994650483552600078) (lf 114358739894408)) (node (lf 62125695688749) (lf 1080947480969445400) (lf 7969930278730879074340) (lf 62125695688749)) (node (lf 16309215443) (lf 123157382692916) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946257) (lf 15570526240) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985488007) (lf 963877533244899358) (lf 127553281196052) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 1080949679992717340) (lf 1071971067906097200) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 138546787221576) (lf 53332287348761) (lf 53332287348761)) (node (lf 729145) (lf 936849887965347896) (lf 729145) (lf 729145))) (node (node (lf 990878240020267148) (lf 954870336271843392) (lf 1107967979624464406) (lf 990878240020267148)) (node (lf 4094074925) (lf 7896161313535881281566) (lf 1099005865715728454) (lf 4094074925)) (node (lf 16980353237) (lf 1130480481410842632) (lf 16980353237) (lf 16980353237)) (node (lf 3440925) (lf 1108015261108060268) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424553) (lf 9002677715489687502856) (lf 77978150488493595035746308)) (node (lf 53328528793629) (lf 589891) (lf 1108013061749260310) (lf 53328528793629)) (node (lf 4228309039) (lf 9297969755648862617644) (lf 1099009166532313198) (lf 4228309039)) (node (lf 123710025179345) (lf 1062934733338279944) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1006739467) (lf 3342675) (lf 9002947931467330224136) (lf 1006739467)) (node (lf 24741897609229) (lf 711652309242986520) (lf 130857453862944) (lf 24741897609229)) (node (lf 48933703852041) (lf 117659421818926) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 1130512368053829652) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980732527781374738436) (lf 1134996726496591896) (lf 9002749776382260445198) (lf 83418980732527781374738436)) (node (lf 64325255864357) (lf 711654508266242076) (lf 1098969576328527910) (lf 64325255864357)) (node (lf 117112149942421) (lf 1080963973643878454) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 1071946881670430756) (lf 7986913395) (lf 7986913395))) (node (node (lf 18143619751945) (lf 107213927071788) (lf 8707691946493453205524) (lf 18143619751945)) (node (lf 466997) (lf 8855211861385427648542) (lf 7674737348549831868472) (lf 466997)) (node (lf 1008925627905638552) (lf 123151745400908) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 925793) (lf 1062957274601717828) (lf 925793) (lf 925793)))) (node (node (node (lf 1089541) (lf 3424565) (lf 891787497707929608) (lf 1089541)) (node (lf 1400995) (lf 138546787237955) (lf 91262686642208) (lf 1400995)) (node (lf 106115624304824) (lf 1008900880974020652) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876131) (lf 882790748511567884) (lf 1876131) (lf 1876131))) (node (node (lf 11610988683) (lf 3473755) (lf 127552744325132) (lf 11610988683)) (node (lf 846771849111306380) (lf 95667712540696) (lf 882795691481890852) (lf 846771849111306380)) (node (lf 61028331806791) (lf 7822284277342989189172) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127639725) (lf 891797948437413910) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6641530511650192507012) (lf 89620667285532) (lf 8707754993589701623822) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 8855247889082935050268) (lf 8781587019075087368230) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 1135012667535720512) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461525) (lf 138004279902246) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119307280507017) (lf 107214061289518) (lf 9076861015148939018260) (lf 119307280507017)) (node (lf 499763) (lf 819741998700740638) (lf 8707755023276515573828) (lf 499763)) (node (lf 1810643) (lf 1080981565829988430) (lf 1810643) (lf 1810643)) (node (lf 3383707) (lf 1130537660177088582) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 7231871349203642138632) (lf 13221601413)) (node (lf 100617059360903) (lf 14362894422) (lf 882806686598234144) (lf 100617059360903)) (node (lf 46734412161093) (lf 117659287601196) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 738675560569667598) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745222795) (lf 3309935) (lf 1044936278015410188) (lf 11745222795)) (node (lf 91277957943849737030778894) (lf 7822284261949826400280) (lf 7305793448880598712356) (lf 91277957943849737030778894)) (node (lf 62128917192781) (lf 1135006070465986612) (lf 62128917192781) (lf 62128917192781)) (node (lf 110620845065368920025317422) (lf 101165472088096) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 87421443301523) (lf 774706001822973982) (lf 7969669061156398088212) (lf 87421443301523)) (node (lf 101717107957911) (lf 954848888547246108) (lf 972885277557686320) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 9298113881832055013440) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805928128694) (lf 138003205521456) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1302683) (lf 107214598111286) (lf 1044925283570057238) (lf 1302683)) (node (lf 2056383) (lf 1080950779504295966) (lf 1108013064836268100) (lf 2056383)) (node (lf 6510321741) (lf 9298167937122211463254) (lf 6510321741) (lf 6510321741)) (node (lf 3178773) (lf 1108004263844298840) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3457353) (lf 7305739390291907379208) (lf 10134560903)) (node (lf 3825606665) (lf 6420169582758764707864) (lf 127556636950560) (lf 3825606665)) (node (lf 98531217821735768159698950) (lf 8265006131814288850990) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 138004279705614) (lf 15638257863) (lf 15638257863))) (node (node (lf 13959790728) (lf 107212852977692) (lf 747675606019473422) (lf 13959790728)) (node (lf 7583703085) (lf 10201186328) (lf 9002947946860493013028) (lf 7583703085)) (node (lf 1744981) (lf 864791188845625398) (lf 1744981) (lf 1744981)) (node (lf 62129856716849) (lf 130852286480416) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7895918115861830975622) (lf 1134993975838007326) (lf 6125057704176870785044) (lf 7895918115861830975622)) (node (lf 9076653868811560468630) (lf 116558702215196) (lf 1071975465952673840) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 131948912164936) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056435) (lf 138004280049720) (lf 2056435) (lf 2056435))) (node (node (lf 1302559) (lf 1080969471201927232) (lf 1044942875756363798) (lf 1302559)) (node (lf 8389107757) (lf 8265105202209998159902) (lf 1044953874765119568) (lf 8389107757)) (node (lf 6510338135) (lf 85221278220296) (lf 6510338135) (lf 6510338135)) (node (lf 3359007) (lf 1044912088490803208) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 6789077433839769534472) (lf 1335429)) (node (lf 35736342732825) (lf 116559171977292) (lf 747687700647411744) (lf 35736342732825)) (node (lf 12953575599) (lf 8855256905078282829868) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095064) (lf 1130537656016338952) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 11476770955) (lf 3473749) (lf 1062977064535949320) (lf 11476770955)) (node (lf 59926403915789) (lf 7084324427007554584600) (lf 1108016358136594464) (lf 59926403915789)) (node (lf 7181279307) (lf 131953073193006) (lf 7181279307) (lf 7181279307)) (node (lf 15772246187) (lf 127553751908372) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235091) (lf 878288799225069596) (lf 9002758783581515202574) (lf 117108257235091)) (node (lf 93091568025198314593337380) (lf 8855148809891132719132) (lf 1044936279760240678) (lf 93091568025198314593337380)) (node (lf 119311307415701) (lf 116560447045686) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 91267719888934) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945329673) (lf 1080958479508570156) (lf 1044942875622146068) (lf 48929945329673)) (node (lf 4362543129) (lf 783713201681711134) (lf 1044949475107930168) (lf 4362543129)) (node (lf 778333) (lf 1135023662652096588) (lf 778333) (lf 778333)) (node (lf 3162371) (lf 1130537660042870852) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 1062924286098145288) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 963886881576763476) (lf 127554489204768) (lf 88255274414894044026257412)) (node (lf 12953567416) (lf 954857684640301100) (lf 12953567416) (lf 12953567416)) (node (lf 1892515) (lf 936833944040112140) (lf 1892515) (lf 1892515))) (node (node (lf 11611119757) (lf 3408225) (lf 6789140486433576091660) (lf 11611119757)) (node (lf 8707709974640019669132) (lf 810731500911099928) (lf 127554355068964) (lf 8707709974640019669132)) (node (lf 61028197523471) (lf 105565196386356) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590573) (lf 138004279771158) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957683957892) (lf 954870333855924252) (lf 8781587005880947834894) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 7896026204447548293148) (lf 1062977066549215270) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 963875879145537600) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980628) (lf 1130534359494672422) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 119309428007061) (lf 11677491246) (lf 891795194289324054) (lf 119309428007061)) (node (lf 417835) (lf 100066161770526) (lf 1044949475913236548) (lf 417835)) (node (lf 1827027) (lf 1135039055815114830) (lf 1827027) (lf 1827027)) (node (lf 3358987) (lf 127557308735568) (lf 3358987) (lf 3358987)))) (node (node (node (lf 7231862348606289805445) (lf 3260741) (lf 1044926382142177288) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 15033720928) (lf 127555697311776) (lf 1035923583015338118)) (node (lf 97926681115941660810297348) (lf 138550008840236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 137998239137806) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911371) (lf 3342711) (lf 8707754992490189996044) (lf 96217938911371)) (node (lf 855780147877691534) (lf 105563317338136) (lf 9002893903664964468772) (lf 855780147877691534)) (node (lf 12396716473473078755400) (lf 7896161325630509187124) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 131957436268774) (lf 138001863180320) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 100615985504407) (lf 878307491057238046) (lf 738671705165398036) (lf 100615985504407)) (node (lf 135802505339063) (lf 1134992876326420508) (lf 1098986069003108400) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 117660629778496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913369) (lf 138004547862576) (lf 7986913369) (lf 7986913369))) (node (node (lf 18143888187405) (lf 12215148598) (lf 7305658333195195957270) (lf 18143888187405)) (node (lf 1400987) (lf 963857187447865374) (lf 8781587036667273412678) (lf 1400987)) (node (lf 8389369941) (lf 138552827412566) (lf 8389369941) (lf 8389369941)) (node (lf 3211543) (lf 138004683096174) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 7674728314962298044424) (lf 11208351879)) (node (lf 3154485291) (lf 702645109988229144) (lf 1107994367903711264) (lf 3154485291)) (node (lf 126457193447558) (lf 95662746697774) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911015) (lf 1071934784895041550) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 734173610880778264) (lf 1071934784021987342) (lf 12013707411)) (node (lf 1466419) (lf 116558433779736) (lf 9076770951952484466724) (lf 1466419)) (node (lf 48933972254741) (lf 105565330604086) (lf 48933972254741) (lf 48933972254741)) (node (lf 7583965233) (lf 747687708499165220) (lf 7583965233) (lf 7583965233))) (node (node (lf 7896026205551422750854) (lf 783720904101576748) (lf 1044925283435839508) (lf 7896026205551422750854)) (node (lf 31339772813337) (lf 123155772080156) (lf 130857453862960) (lf 31339772813337)) (node (lf 48933972287513) (lf 1080980466318344264) (lf 48933972287513) (lf 48933972287513)) (node (lf 114852565098911132447113276) (lf 1107986671658254392) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86440483642843358226989070) (lf 12885450816) (lf 7674737329858134196246) (lf 86440483642843358226989070)) (node (lf 12953559197) (lf 9298239963929923944478) (lf 1099005866386817104) (lf 12953559197)) (node (lf 6376054815) (lf 85221278351368) (lf 6376054815) (lf 6376054815)) (node (lf 3490079) (lf 8781289765007005958152) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3408175) (lf 8781325793804024987656) (lf 1335431)) (node (lf 10625612834976808796184) (lf 131954482479180) (lf 891802890870751264) (lf 10625612834976808796184)) (node (lf 12819226783) (lf 864785691555921964) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 698139315498287116) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 9076861008551869251592) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 8264916047727113371672) (lf 7231871364596804927524) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 819754093328646196) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930605) (lf 82471626735638) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339658901) (lf 810737553593761820) (lf 972855590743572494) (lf 99516339658901)) (node (lf 101716973740197) (lf 8855211860285916020764) (lf 8781532975879558823974) (lf 101716973740197)) (node (lf 134704470204565) (lf 9298239977124063477814) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679221) (lf 1130511269750145062) (lf 7852679221) (lf 7852679221))) (node (node (lf 48932092911641) (lf 1135014320024813612) (lf 9002902902068126203924) (lf 48932092911641)) (node (lf 106115288719513) (lf 810734799177547806) (lf 8781623057767711047736) (lf 106115288719513)) (node (lf 761883) (lf 15033172044) (lf 761883) (lf 761883)) (node (lf 3227907) (lf 1130522267014070342) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 7231862342004387381256) (lf 2483200005)) (node (lf 1026919682631049378) (lf 1135023665269669972) (lf 107756703318048) (lf 1026919682631049378)) (node (lf 581699) (lf 1080958476085739564) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 138004279689228) (lf 1990851) (lf 1990851))) (node (node (lf 25840603750411) (lf 3162467) (lf 9002749775282748817420) (lf 25840603750411)) (node (lf 26941189316623) (lf 98966247473176) (lf 1107975676205858852) (lf 26941189316623)) (node (lf 1712209) (lf 963869282075738164) (lf 1712209) (lf 1712209)) (node (lf 1135039063399415980) (lf 1107970730551590934) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 30238650343447) (lf 1080953531236483100) (lf 1071984264193359886) (lf 30238650343447)) (node (lf 65424767508519) (lf 864776895462899740) (lf 882806686598234160) (lf 65424767508519)) (node (lf 135804250415315) (lf 954868679756595264) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041811574325428) (lf 101165472088112) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 972878684850667668) (lf 954862087988478004) (lf 1107967979624333334) (lf 972878684850667668)) (node (lf 1564861) (lf 7822284265248361283614) (lf 9076734940747651481668) (lf 1564861)) (node (lf 1728715) (lf 8855401042256591503444) (lf 1728715) (lf 1728715)) (node (lf 3260685) (lf 1071971070926241872) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 891787497708060680) (lf 4764803079)) (node (lf 3825524773) (lf 16107462768) (lf 936856480001851424) (lf 3825524773)) (node (lf 125357547602052) (lf 98967723868206) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443547813) (lf 882783600545136654) (lf 16443547813) (lf 16443547813))) (node (node (lf 14026924173) (lf 3375485) (lf 1108013061078171660) (lf 14026924173)) (node (lf 1071961176664227982) (lf 1008889885857742872) (lf 8707755005684329529380) (lf 1071961176664227982)) (node (lf 5839167571) (lf 8265105214304626065460) (lf 5839167571) (lf 5839167571)) (node (lf 131957436235950) (lf 114359611818016) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 118209782161559) (lf 107212987531294) (lf 882786895388737556) (lf 118209782161559)) (node (lf 100617327796375) (lf 1080949679992700956) (lf 127556636950576) (lf 100617327796375)) (node (lf 5973401685) (lf 138551351017536) (lf 5973401685) (lf 5973401685)) (node (lf 7986683961) (lf 882806692436803640) (lf 7986683961) (lf 7986683961))) (node (node (lf 85837127663781805736280076) (lf 107215269232704) (lf 891795194289455126) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 10603823134) (lf 9002983994349209714758) (lf 1548349)) (node (lf 8389369885) (lf 138554572243056) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 138005219967094) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3408207) (lf 9076680864566774104072) (lf 13356032135)) (node (lf 15772000427) (lf 9297861658262689251352) (lf 1071971067906097184) (lf 15772000427)) (node (lf 48933166964805) (lf 11677532206) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 698140415546802196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 864780748853870616) (lf 6789140487533087719438) (lf 1220629)) (node (lf 12148170899) (lf 123155503644696) (lf 1108013062688784420) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 1080963973643829302) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 828752499644497956) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31337759301653) (lf 864785697394393132) (lf 891794094777827348) (lf 31337759301653)) (node (lf 4362543159) (lf 6420241643651337650206) (lf 1108015258624950320) (lf 4362543159)) (node (lf 6510288921) (lf 1080981565829988424) (lf 6510288921) (lf 6510288921)) (node (lf 1139548160517701820) (lf 936856485035114564) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 86441664369572064459407374) (lf 10939383880) (lf 7969930271034297679894) (lf 86441664369572064459407374)) (node (lf 16980091061) (lf 783720898263105580) (lf 1062977069904658520) (lf 16980091061)) (node (lf 14967038111) (lf 882790748243132424) (lf 14967038111) (lf 14967038111)) (node (lf 3309861) (lf 666607514862911496) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 7969660047360073564168) (lf 155653)) (node (lf 8191210140077751713934) (lf 123158389325896) (lf 9076770944255903072278) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 810742496027377708) (lf 1071986469256413292) (lf 4362592311)) (node (lf 6510288929) (lf 1130517864806744072) (lf 6510288929) (lf 6510288929))) (node (node (lf 10268778631) (lf 3211601) (lf 1044949471886704648) (lf 10268778631)) (node (lf 26941055131685) (lf 7084261376612771282968) (lf 1098997064119549984) (lf 26941055131685)) (node (lf 48933703852101) (lf 11677581358) (lf 48933703852101) (lf 48933703852101)) (node (lf 16108036326) (lf 882790749048438804) (lf 16108036326) (lf 16108036326))) (node (node (lf 46732801155093) (lf 1008889885857701912) (lf 1044925283033186318) (lf 46732801155093)) (node (lf 1482805) (lf 7084261378811794538524) (lf 972868784883105830) (lf 1482805)) (node (lf 134704738771155) (lf 12214435894) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507124957392) (lf 127554355945508) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 31337759301641) (lf 94568939356204) (lf 7674674278363839266836) (lf 31337759301641)) (node (lf 35737953542169) (lf 7822194193255813709854) (lf 8781532985775163473976) (lf 35737953542169)) (node (lf 123709622493337) (lf 1135039055815114824) (lf 123709622493337) (lf 123709622493337)) (node (lf 8389533793) (lf 127556503429188) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1335443) (lf 3326257) (lf 74770012176392) (lf 1335443)) (node (lf 319523) (lf 1597516) (lf 1071946878649925664) (lf 319523)) (node (lf 4362543137) (lf 94563100852268) (lf 4362543137) (lf 4362543137)) (node (lf 1925349) (lf 85221546786828) (lf 1925349) (lf 1925349))) (node (node (lf 9887797121270128132100) (lf 3359067) (lf 882782497342226444) (lf 9887797121270128132100)) (node (lf 130304812884133) (lf 783709903146827800) (lf 9002758795676143108132) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 864790089333997620) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824881924623227781164) (lf 882790749182656534) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 99516339626117) (lf 107212853280796) (lf 1044942875219492878) (lf 99516339626117)) (node (lf 134702591025317) (lf 95667980976156) (lf 9076689888258703278118) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 963875879145504832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 972868789379727398) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84122774184073) (lf 95662344003630) (lf 1071984264596013076) (lf 84122774184073)) (node (lf 101717040857240) (lf 98966650126366) (lf 1108013064030961720) (lf 101717040857240)) (node (lf 1007699) (lf 1008922871206674510) (lf 1007699) (lf 1007699)) (node (lf 3482023) (lf 1130533262130511942) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 9002749773083725561864) (lf 13221568645)) (node (lf 3691372583) (lf 1008923977362178134) (lf 129749620228128) (lf 3691372583)) (node (lf 1663171) (lf 8265105209906579554348) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1107962482402443276) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961593105863866925062) (lf 3342701) (lf 1071933684510490636) (lf 9961593105863866925062)) (node (lf 91276186993368266130636814) (lf 100065759117336) (lf 1044936279626022948) (lf 91276186993368266130636814)) (node (lf 62127843434569) (lf 954862082686812212) (lf 62127843434569) (lf 62127843434569)) (node (lf 61030076637231) (lf 137999849668640) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 84023517438318590189256710) (lf 10469531676) (lf 6051207677487115059220) (lf 84023517438318590189256710)) (node (lf 93696104703966975552176150) (lf 8855301932278463594524) (lf 1107986671322202160) (lf 93696104703966975552176150)) (node (lf 119311441649815) (lf 7896161332227578953792) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805189939383) (lf 114359611818032) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 253979) (lf 1135006070465912884) (lf 7305649325995941199894) (lf 253979)) (node (lf 1564851) (lf 86866653675550) (lf 1062977068562481220) (lf 1564851)) (node (lf 9224371956932425629850) (lf 9298239993616737894484) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260687) (lf 127557845606488) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764917767) (lf 3375433) (lf 1071931485487235080) (lf 4764917767)) (node (lf 3825606693) (lf 16913031292) (lf 1107993268392067104) (lf 3825606693)) (node (lf 98530627489893313900199942) (lf 8264961095818015064110) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 1130517865209397262) (lf 6912794663) (lf 6912794663))) (node (node (lf 114358739894408) (lf 3506557) (lf 675618012652552206) (lf 114358739894408)) (node (lf 4362477615) (lf 1134990677303197720) (lf 1044949473765752868) (lf 4362477615)) (node (lf 14430134419) (lf 9298239976024551850036) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946225) (lf 16846225440) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118208171532423) (lf 1008893184392585246) (lf 1062930883167911956) (lf 118208171532423)) (node (lf 9076653869361651925142) (lf 10469621788) (lf 1098992666072973360) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 622664) (lf 5973401673) (lf 5973401673)) (node (lf 1024123) (lf 1130517868027969592) (lf 1024123) (lf 1024123))) (node (node (lf 990895282651873428) (lf 963877535526600768) (lf 7305739397988488773654) (lf 990895282651873428)) (node (lf 4094074909) (lf 8855392005370522796062) (lf 1108013064970485830) (lf 4094074909)) (node (lf 14832803997) (lf 698136016694919176) (lf 14832803997) (lf 14832803997)) (node (lf 3473693) (lf 1130538762238869612) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 675614713043927048) (lf 1106053)) (node (lf 35736342749209) (lf 1597512) (lf 9076861016248450646038) (lf 35736342749209)) (node (lf 4228309023) (lf 98967589650476) (lf 1108016365787070574) (lf 4228309023)) (node (lf 123709890961617) (lf 1130533257969762312) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5033271307) (lf 3375445) (lf 9076734907762302648328) (lf 5033271307)) (node (lf 26941055082509) (lf 7895918115857467949080) (lf 134155988795424) (lf 26941055082509)) (node (lf 12101460473106039095364) (lf 9298167915131978907694) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726091) (lf 936833944576983060) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840614172431630340) (lf 10939990040) (lf 9076536752677232869390) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 7822131141761518780444) (lf 1107976775717486630) (lf 64325255864341)) (node (lf 134705007239381) (lf 12214452278) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577896691) (lf 1098968477287219236) (lf 16577896691) (lf 16577896691))) (node (node (lf 31338296188949) (lf 954857684640227372) (lf 9002839851673342902292) (lf 31338296188949)) (node (lf 3825639449) (lf 9297933719155262193694) (lf 1044943977549709368) (lf 3825639449)) (node (lf 119311374647448) (lf 131948912164940) (lf 119311374647448) (lf 119311374647448)) (node (lf 925761) (lf 1130533261996294212) (lf 925761) (lf 925761)))) (node (node (node (lf 872488965) (lf 3473717) (lf 936823494652723208) (lf 872488965)) (node (lf 1466531) (lf 1335374) (lf 828753594659684384) (lf 1466531)) (node (lf 106115624304824) (lf 1080958476085690412) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 1130511268005314572) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 3490139) (lf 1062926485121400844) (lf 95118293049483)) (node (lf 1062952877763674276) (lf 6715425574329711493144) (lf 891802890870849572) (lf 1062952877763674276)) (node (lf 44535523106831) (lf 7896071253637961613364) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104396091621) (lf 1130512368188047382) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822122132367603810436) (lf 85767142006812) (lf 9002902898769591320590) (lf 7822122132367603810436)) (node (lf 9002857885867424759972) (lf 98966515908636) (lf 1044953871946547238) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 12885491776) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461493) (lf 1062940781927301158) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119309428007063) (lf 954870335063883822) (lf 738672804677025814) (lf 119309428007063)) (node (lf 1007677) (lf 819741998834958366) (lf 8781541999571487998020) (lf 1007677)) (node (lf 1810635) (lf 14362001486) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 1107994370387132486) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 7305658325498614562824) (lf 11074183301)) (node (lf 127005875364007) (lf 1135030262339436640) (lf 891813885987192864) (lf 127005875364007)) (node (lf 42336097181701) (lf 123156845821996) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443580645) (lf 747682759824424974) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480967) (lf 3342703) (lf 8707691942095406694412) (lf 10671480967)) (node (lf 96218744414351) (lf 7896071238244798824472) (lf 7674728330355460833316) (lf 96218744414351)) (node (lf 12396716465226540220488) (lf 12080218164) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13503521126143398363182) (lf 101163324604448) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 100615582834835) (lf 878296495940796446) (lf 1044917586854330388) (lf 100615582834835)) (node (lf 135802102669491) (lf 963856087936204828) (lf 127556502716464) (lf 135802102669491)) (node (lf 9076798002144061571222) (lf 116561118134336) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1112522164304265398) (lf 15570526256) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269907) (lf 954863182198366262) (lf 9002749780780306956310) (lf 1269907)) (node (lf 1466539) (lf 1134993975838048286) (lf 9076861041537218084932) (lf 1466539)) (node (lf 8389402717) (lf 123159664394326) (lf 8389402717) (lf 8389402717)) (node (lf 3195157) (lf 129757942603884) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 7674674271766769500168) (lf 11208302727)) (node (lf 1333096278577676296) (lf 7084252369413516525592) (lf 1062958370958917664) (lf 1333096278577676296)) (node (lf 127008023044231) (lf 8855301942174068244526) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257831) (lf 1062934733740933134) (lf 15638257831) (lf 15638257831))) (node (node (lf 1204243) (lf 116561319460899) (lf 78068547059726) (lf 1204243)) (node (lf 62126769446957) (lf 7896161310237346398232) (lf 9076734923155465437220) (lf 62126769446957)) (node (lf 64327135158341) (lf 864791189114060854) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584194641) (lf 130850138996768) (lf 7584194641) (lf 7584194641))) (node (node (lf 7896026205551489900690) (lf 10940039198) (lf 738671705970737172) (lf 7896026205551489900690)) (node (lf 1515577) (lf 8265105201110486532124) (lf 1098997064119550000) (lf 1515577)) (node (lf 6510288981) (lf 639048) (lf 6510288981) (lf 6510288981)) (node (lf 2056427) (lf 1062950677531951160) (lf 2056427) (lf 2056427))) (node (node (lf 18144022421519) (lf 1135012667535679552) (lf 8707745990788493377558) (lf 18144022421519)) (node (lf 8389107741) (lf 8855401012569777553438) (lf 9002983999846767853648) (lf 8389107741)) (node (lf 6510338127) (lf 738675560167014408) (lf 6510338127) (lf 6510338127)) (node (lf 3408159) (lf 639585917098639368) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3506477) (lf 7969669054559328321544) (lf 1597573)) (node (lf 53328528777241) (lf 116553870311491) (lf 90163174998048) (lf 53328528777241)) (node (lf 12953575583) (lf 9297978762848117375020) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095056) (lf 1107970729612066824) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13624254603) (lf 3490133) (lf 1071984263790706696) (lf 13624254603)) (node (lf 90671650296583557193433100) (lf 774702703623634968) (lf 1108019656671526944) (lf 90671650296583557193433100)) (node (lf 128656485138570) (lf 138550143057966) (lf 128656485138570) (lf 128656485138570)) (node (lf 9224444023324234301610) (lf 138004279754772) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626131) (lf 774708756574732316) (lf 9076545759876487626766) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 9297870667660967264284) (lf 8707691956389057855526) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 8265105215404137693238) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 828753601303609382) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48932092846101) (lf 1080971124496269356) (lf 9002893894868871446548) (lf 48932092846101)) (node (lf 466969) (lf 783713201815928862) (lf 9002947957855609290808) (lf 466969)) (node (lf 761939) (lf 14227767372) (lf 761939) (lf 761939)) (node (lf 3187075) (lf 1130538759554515012) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 1107960283042938888) (lf 1409392645)) (node (lf 99517413499013) (lf 1008922871206674499) (lf 1071947978161569824) (lf 99517413499013)) (node (lf 12953551032) (lf 963864884029259820) (lf 12953551032) (lf 12953551032)) (node (lf 1990891) (lf 1130517865075179532) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049477) (lf 3440993) (lf 7305649320498383061004) (lf 95118293049477)) (node (lf 1062952877763625100) (lf 810731501045317656) (lf 1062939679261065252) (lf 1062952877763625100)) (node (lf 100949364644900102929465414) (lf 98961147363380) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399416036) (lf 1062934734277804054) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7822230220957885309060) (lf 963877533110681628) (lf 1044953870335934478) (lf 7822230220957885309060)) (node (lf 9002857885867424645268) (lf 8855256896282189807644) (lf 1071984265803972646) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 1008911876090331200) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041812513980596) (lf 1098969578946330662) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 119309428007049) (lf 864790088998453300) (lf 972859988789952534) (lf 119309428007049)) (node (lf 1007667) (lf 864777994706092062) (lf 8707800059272789360708) (lf 1007667)) (node (lf 1827019) (lf 16107044942) (lf 1827019) (lf 1827019)) (node (lf 3178765) (lf 138004280246352) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3293509) (lf 9002758780282980319240) (lf 1105927)) (node (lf 1035927981061849222) (lf 15033172035) (lf 1062950674377408544) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 7084360467899201519662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 828747553117241358) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911367) (lf 3449251) (lf 1044949472155140108) (lf 96217938911367)) (node (lf 1071961176664260774) (lf 83568118792216) (lf 7674737337554715590692) (lf 1071961176664260774)) (node (lf 16175079633) (lf 8265096207105371308084) (lf 16175079633) (lf 16175079633)) (node (lf 1080995317913796782) (lf 108862053597216) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171548823) (lf 86866250981406) (lf 747678904554356756) (lf 118208171548823)) (node (lf 101717107859607) (lf 10469572636) (lf 1107993268392067120) (lf 101717107859607)) (node (lf 1777753) (lf 123158187999296) (lf 1777753) (lf 1777753)) (node (lf 7986913337) (lf 138004682096688) (lf 7986913337) (lf 7986913337))) (node (node (lf 85835946946058649289785356) (lf 12214362166) (lf 8781397859094644441110) (lf 85835946946058649289785356)) (node (lf 2056363) (lf 1008893184392658974) (lf 9002947965552190685254) (lf 2056363)) (node (lf 6241820701) (lf 9298240000213807661152) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 134155989114996) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355835527) (lf 3490125) (lf 1044942874816839688) (lf 13355835527)) (node (lf 7181033515) (lf 7895909108658213191704) (lf 972891874627551264) (lf 7181033515)) (node (lf 1035945575395639430) (lf 954858784151896110) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 1130534357884059662) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 878288798956634136) (lf 1107963581577822222) (lf 14161191059)) (node (lf 3691421747) (lf 8265105198911463276568) (lf 1062977066414997540) (lf 3691421747)) (node (lf 64327403610133) (lf 100060793208886) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107241) (lf 90170355744804) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1253401) (lf 878297596391964716) (lf 9002749779680795328532) (lf 1253401)) (node (lf 3825655861) (lf 9298239962830412316700) (lf 134155988795440) (lf 3825655861)) (node (lf 5973385241) (lf 1135023662652096584) (lf 5973385241) (lf 5973385241)) (node (lf 1139548161054703836) (lf 891820488761327684) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86441664234464075638292494) (lf 13087801408) (lf 1044943975268007958) (lf 86441664234464075638292494)) (node (lf 16980123837) (lf 131951999451166) (lf 1108013065641574480) (lf 16980123837)) (node (lf 6375989279) (lf 137997836484616) (lf 6375989279) (lf 6375989279)) (node (lf 3522847) (lf 5534689829625983565832) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 9002686722688942260232) (lf 1597575)) (node (lf 10625756950164884652056) (lf 138546787221571) (lf 936838887815544864) (lf 10625756950164884652056)) (node (lf 864796144030826654) (lf 7896071249239915102252) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 843811) (lf 85221546655756) (lf 843811) (lf 843811))) (node (node (lf 1155085) (lf 3424599) (lf 666609712812425228) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 8855211858086892765208) (lf 7305658340891777351716) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 819754093462863924) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 738675561106538518) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525703317) (lf 878300893853155356) (lf 127552878673934) (lf 117108525703317)) (node (lf 134702591025331) (lf 94568469331996) (lf 9002893904764476096550) (lf 134702591025331)) (node (lf 9003002018649834406084) (lf 131953610063926) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389566549) (lf 891803996086911014) (lf 8389566549) (lf 8389566549))) (node (node (lf 48932092846089) (lf 11544059948) (lf 1044949472692011028) (lf 48932092846089)) (node (lf 106115288703129) (lf 810734799580200990) (lf 9076770962947600744504) (lf 106115288703129)) (node (lf 778323) (lf 1135039055815114828) (lf 778323) (lf 778323)) (node (lf 3260675) (lf 127556637646918) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 7305649318299359805448) (lf 4630683653)) (node (lf 1026915284114751620) (lf 1135023662652096579) (lf 108856349163552) (lf 1026915284114751620)) (node (lf 614467) (lf 11543363628) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1062934733606715404) (lf 1990819) (lf 1990819))) (node (node (lf 25840603750407) (lf 3342691) (lf 1044926382410612748) (lf 25840603750407)) (node (lf 61026184060967) (lf 7084369463003828371480) (lf 7231952429390097743908) (lf 61026184060967)) (node (lf 44535523156041) (lf 1008905279020531764) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413930598572) (lf 90170355646496) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 47830836387863) (lf 1080971123422527516) (lf 1108013061212389390) (lf 47830836387863)) (node (lf 65424767508503) (lf 864776895597117468) (lf 891813885987192880) (lf 65424767508503)) (node (lf 119311441748119) (lf 963875879145553984) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 107762541953072) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850667656) (lf 1008905283517022260) (lf 6125057705276382412822) (lf 972878684850667656)) (node (lf 1548467) (lf 7896071241543333707806) (lf 1044953873959813188) (lf 1548467)) (node (lf 2056403) (lf 9298122900026426048596) (lf 2056403) (lf 2056403)) (node (lf 3293453) (lf 1130534362313244752) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543626759) (lf 3227975) (lf 936823494652854280) (lf 1543626759)) (node (lf 2617548809) (lf 16107044931) (lf 972885277557686304) (lf 2617548809)) (node (lf 1026937276495052932) (lf 7084369475098456277038) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 1130511268139532302) (lf 15369543845) (lf 15369543845))) (node (node (lf 14026924169) (lf 3391869) (lf 9076861010750892507148) (lf 14026924169)) (node (lf 8781505959233624260750) (lf 1080947480969412632) (lf 8781541981979301953572) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 9298122882434240004148) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 131407344877742) (lf 114357464334368) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615985488019) (lf 89620801503262) (lf 891794094777696276) (lf 100615985488019)) (node (lf 135801968418983) (lf 1134992876326453276) (lf 1062958370958917680) (lf 135801968418983)) (node (lf 48934106603545) (lf 5235114056) (lf 48934106603545) (lf 48934106603545)) (node (lf 958553) (lf 1130511270958104632) (lf 958553) (lf 958553))) (node (node (lf 85837127663780156267462668) (lf 105564055650368) (lf 127553415544854) (lf 85837127663780156267462668)) (node (lf 4362575925) (lf 963857187447881758) (lf 9076770970644182138950) (lf 4362575925)) (node (lf 15101305045) (lf 85221278965768) (lf 15101305045) (lf 15101305045)) (node (lf 3522841) (lf 1071986464089030764) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7305658333200028598407) (lf 3440975) (lf 1044943974328483848) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 85772107743256) (lf 1107999865461932064) (lf 11745452171)) (node (lf 40136939708425) (lf 1080959575597350958) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957033582820) (lf 85222083526676) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 29138736029715) (lf 878307490654584856) (lf 7231862345302922264590) (lf 29138736029715)) (node (lf 16308936883) (lf 9298239960631389061144) (lf 9076861023945032040484) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 12214403126) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587536) (lf 882795697320525860) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 48929945346069) (lf 864785690951942188) (lf 127553281327124) (lf 48929945346069)) (node (lf 3825655833) (lf 6641602572536254922782) (lf 1108016358136594480) (lf 3825655833)) (node (lf 5973286937) (lf 1135024762163740744) (lf 5973286937) (lf 5973286937)) (node (lf 9335178535360133824700) (lf 1130517868833275972) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 855771350710796430) (lf 5235081283) (lf 1044949472826228758) (lf 855771350710796430)) (node (lf 12684992669) (lf 783720898397323308) (lf 1071984269159415896) (lf 12684992669)) (node (lf 123160269340830) (lf 1130511267736879112) (lf 123160269340830) (lf 123160269340830)) (node (lf 3326245) (lf 6789068426640514777096) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 1044916486537379848) (lf 90119)) (node (lf 18144022470681) (lf 131954482479176) (lf 1062977065475473430) (lf 18144022470681)) (node (lf 4362592303) (lf 7822230229749414133804) (lf 1099008067020685420) (lf 4362592303)) (node (lf 6510223393) (lf 127553751810056) (lf 6510223393) (lf 6510223393))) (node (node (lf 10268778629) (lf 3244369) (lf 8707800026287440527368) (lf 10268778629)) (node (lf 26941055131661) (lf 711652308840333336) (lf 1108004263508508704) (lf 26941055131661)) (node (lf 44535120437257) (lf 8265096203806836424750) (lf 44535120437257) (lf 44535120437257)) (node (lf 16108036324) (lf 1130511268542185492) (lf 16108036324) (lf 16108036324))) (node (node (lf 29139004465157) (lf 1008913529116033048) (lf 8707601871202370748430) (lf 29139004465157)) (node (lf 64324987412517) (lf 711654507863588892) (lf 127554489286694) (lf 64324987412517)) (node (lf 119311307530389) (lf 954863182198456374) (lf 119311307530389) (lf 119311307530389)) (node (lf 132506990739664) (lf 138004279885860) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 48929945346057) (lf 107213927055404) (lf 7969822183543728963604) (lf 48929945346057)) (node (lf 4362543157) (lf 7895981169550786134046) (lf 9002893914660080746552) (lf 4362543157)) (node (lf 123159866687700) (lf 16107044936) (lf 123159866687700) (lf 123159866687700)) (node (lf 8389533761) (lf 127556503167044) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 1597587) (lf 3375413) (lf 828737101985218568) (lf 1597587)) (node (lf 1351843) (lf 116561319460942) (lf 1098968476816801824) (lf 1351843)) (node (lf 4362477601) (lf 954857684640268332) (lf 4362477601) (lf 4362477601)) (node (lf 1990885) (lf 828747552983023628) (lf 1990885) (lf 1990885))) (node (node (lf 9887797121271134789636) (lf 3391835) (lf 936825693675978764) (lf 9887797121271134789636)) (node (lf 130303739076749) (lf 783709903281045528) (lf 9076545771971115532324) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 864790089602433076) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091627) (lf 882787998591647766) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108525670533) (lf 85767007789084) (lf 8781532962685419290638) (lf 117108525670533)) (node (lf 134702591025301) (lf 7084360458003596869660) (lf 1044949473899970598) (lf 134702591025301)) (node (lf 9003002018649834291348) (lf 1008911876090298432) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664576213) (lf 1130522264866586662) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101715094462613) (lf 107214061273134) (lf 1099005862360285204) (lf 101715094462613)) (node (lf 105565532897432) (lf 7084369466302363254814) (lf 9076861034940148318264) (lf 105565532897432)) (node (lf 104576584825608356753915930) (lf 1080980466318344270) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3514795) (lf 1071965573368102982) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 747672308155727880) (lf 10000375941)) (node (lf 3154436103) (lf 14362632278) (lf 130849266073632) (lf 3154436103)) (node (lf 1728707) (lf 8855401020266358947884) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 698140415144149006) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961593105864873598982) (lf 3244399) (lf 1098955282677366796) (lf 9961593105864873598982)) (node (lf 91277957943850287122169894) (lf 864774696171208728) (lf 8707691955289546227748) (lf 91277957943850287122169894)) (node (lf 53331750395977) (lf 1008905279020564532) (lf 53331750395977) (lf 53331750395977)) (node (lf 61029808201775) (lf 10402267168) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 84023517546404981246148614) (lf 13087506460) (lf 6789077440436839301140) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 105563585773596) (lf 891820483057057840) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 8265096213702441074752) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805928259798) (lf 138002668585008) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 221195) (lf 12080930868) (lf 7674584207470803320854) (lf 221195)) (node (lf 1564843) (lf 954849988058873886) (lf 1071984267817238596) (lf 1564843)) (node (lf 1810525) (lf 131955623329876) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 138004280311896) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4765048839) (lf 3408201) (lf 1098953083654111240) (lf 4765048839)) (node (lf 3288637449) (lf 5829873772398985314328) (lf 936857579513495584) (lf 3288637449)) (node (lf 98531217785703672605851654) (lf 100067235512366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 972862741193359374) (lf 16040927463) (lf 16040927463))) (node (node (lf 13959807116) (lf 3539325) (lf 8781325797102559870990) (lf 13959807116)) (node (lf 7583703087) (lf 10201169944) (lf 8707800041680603316260) (lf 7583703087)) (node (lf 16309182611) (lf 131953475846196) (lf 16309182611) (lf 16309182611)) (node (lf 7584211025) (lf 129752774836256) (lf 7584211025) (lf 7584211025))) (node (node (lf 118209782210711) (lf 1008913529518686238) (lf 1098959680723746836) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 8855392004271011168284) (lf 127557845057584) (lf 9076626847213796245654)) (node (lf 48934106505241) (lf 117653516173384) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007723) (lf 1130522266074546232) (lf 1007723) (lf 1007723))) (node (node (lf 990895282651873420) (lf 1008911876090257472) (lf 1044936278686498838) (lf 990895282651873420)) (node (lf 8389107765) (lf 9298113863140357341214) (lf 9076861042636729712710) (lf 8389107765)) (node (lf 16980353181) (lf 1130484879457419272) (lf 16980353181) (lf 16980353181)) (node (lf 3490077) (lf 1108016360619688046) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 6051207670890045292552) (lf 1138821)) (node (lf 53328528793625) (lf 10939383884) (lf 9076870023447705403414) (lf 53328528793625)) (node (lf 4228243487) (lf 819749695013699628) (lf 1108019664321953908) (lf 4228243487)) (node (lf 1013431976714764496) (lf 1071941932593037320) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 80396297311661228071944203) (lf 3391829) (lf 1044953869933281288) (lf 80396297311661228071944203)) (node (lf 59926672416805) (lf 8264852997332330070040) (lf 135255500439584) (lf 59926672416805)) (node (lf 12101460473106039078920) (lf 123156980039726) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906726059) (lf 1130517865612050452) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657363) (lf 10201096216) (lf 7674593210272011567118) (lf 86321931657363)) (node (lf 64324987297813) (lf 7895918118056491204636) (lf 7231952430489609371686) (lf 64324987297813)) (node (lf 121510599237781) (lf 8265096208204882935862) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443662547) (lf 1107975678689460260) (lf 16443662547) (lf 16443662547))) (node (node (lf 48930482233365) (lf 1008900885470511148) (lf 7305793440084505690132) (lf 48930482233365)) (node (lf 4362543129) (lf 94568603549726) (lf 9002902921859335503928) (lf 4362543129)) (node (lf 123159866687640) (lf 639052) (lf 123159866687640) (lf 123159866687640)) (node (lf 794689) (lf 1071964473856475204) (lf 794689) (lf 794689)))) (node (node (node (lf 1409359877) (lf 3506485) (lf 972852292208558088) (lf 1409359877)) (node (lf 1351717) (lf 639043) (lf 936839987327189024) (lf 1351717)) (node (lf 106115624304824) (lf 11543314476) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 891797947766325260) (lf 1990887) (lf 1990887))) (node (node (lf 10537246853) (lf 3318163) (lf 1107962482066194444) (lf 10537246853)) (node (lf 1062944631225090188) (lf 7084360455804573614104) (lf 936838887815643172) (lf 1062944631225090188)) (node (lf 61028331806735) (lf 8265006135112823734324) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823917) (lf 972862741730230294) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7822230220957885309074) (lf 107212853329948) (lf 7969930266636251168782) (lf 7822230220957885309074)) (node (lf 9002857885867424759956) (lf 7084369465202851627036) (lf 8781623047872106397734) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 105558351380544) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664330421) (lf 1130533259983028262) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101715094446217) (lf 1008901980485607470) (lf 747680004065984534) (lf 101715094446217)) (node (lf 516147) (lf 7896026205547059920926) (lf 9002902928456405270596) (lf 516147)) (node (lf 2056413) (lf 1135030259721961550) (lf 2056413) (lf 2056413)) (node (lf 3211529) (lf 1130538759688732742) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 7674593206973476683784) (lf 13221666949)) (node (lf 819750800901554310) (lf 1135030259721961539) (lf 936849882931986464) (lf 819750800901554310)) (node (lf 97926090784102505085681668) (lf 9298239971626505338924) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241477) (lf 1130494775464869902) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745222791) (lf 3482023) (lf 1044942875085275148) (lf 11745222791)) (node (lf 131403384938639) (lf 8265006119719660945432) (lf 7969876235535350530084) (lf 131403384938639)) (node (lf 12396716473473078771788) (lf 1008905279020580916) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 132507192090799) (lf 107762541953056) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118207768879251) (lf 864780749256523806) (lf 8707538824106122330132) (lf 118207768879251)) (node (lf 105015777091751) (lf 1008892084880998428) (lf 1062957271447273520) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 8855401031261475225664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805122822326) (lf 16846225456) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1269899) (lf 1008906378532118582) (lf 9076536757075279380502) (lf 1269899)) (node (lf 1466523) (lf 10603790366) (lf 1044949476047454278) (lf 1466523)) (node (lf 6510321693) (lf 9298239994716249522262) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 138004548878444) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 7969822176946659196936) (lf 13355786375)) (node (lf 1333096279248764936) (lf 702645109585575960) (lf 1071965570347876384) (lf 1333096279248764936)) (node (lf 126458200121538) (lf 105564793733166) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577847527) (lf 1130533258372415502) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 734172511369134104) (lf 882783596853854222) (lf 1543675923)) (node (lf 7583834161) (lf 8265096191712208519192) (lf 1044953871812329508) (lf 7583834161)) (node (lf 46734814781461) (lf 7822284278442500816950) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584194609) (lf 138004682096672) (lf 7584194609) (lf 7584194609))) (node (node (lf 7896026202252887867526) (lf 10603749406) (lf 7305649324896429572116) (lf 7896026202252887867526)) (node (lf 35737953558581) (lf 8855401011470265925660) (lf 1108004263508508720) (lf 35737953558581)) (node (lf 53332287332377) (lf 963886874261880904) (lf 53332287332377) (lf 53332287332377)) (node (lf 2072701) (lf 1071957876786708536) (lf 2072701) (lf 2072701))) (node (node (lf 34636696838159) (lf 1135014321366990912) (lf 9002893895968383074326) (lf 34636696838159)) (node (lf 12953559221) (lf 117658348077086) (lf 1062977069367787600) (lf 12953559221)) (node (lf 6510338079) (lf 747682759421771784) (lf 6510338079) (lf 6510338079)) (node (lf 3440927) (lf 1044913188002447368) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3522861) (lf 1044917586049024008) (lf 1138823)) (node (lf 53330676293661) (lf 116561319460940) (lf 828752495148040224) (lf 53330676293661)) (node (lf 12819292335) (lf 100067101294636) (lf 12819292335) (lf 12819292335)) (node (lf 123709958062288) (lf 1130538755527983112) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 11476787339) (lf 3539285) (lf 1099005861554978824) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 774702703892070424) (lf 747687701318516772) (lf 90673421238059478307651620)) (node (lf 59928820162629) (lf 7084369478396991160372) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1062934734143586324) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670547) (lf 878296495806578716) (lf 882783596853985294) (lf 117108525670547)) (node (lf 93091568025196665124454420) (lf 86871887822876) (lf 9002839861568947552294) (lf 93091568025196665124454420)) (node (lf 134705007206597) (lf 117659958689846) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 1130504672680280102) (lf 2007157) (lf 2007157))) (node (node (lf 31338296188937) (lf 1135001675037114412) (lf 7674737328758622568468) (lf 31338296188937)) (node (lf 106115288719541) (lf 95668115193886) (lf 9076734934150581715000) (lf 106115288719541)) (node (lf 761931) (lf 14362001484) (lf 761931) (lf 761931)) (node (lf 3195139) (lf 1130517868967493702) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 738665108900970504) (lf 2483134469)) (node (lf 125906229436549) (lf 1008922877850550356) (lf 1107976775717404704) (lf 125906229436549)) (node (lf 1597507) (lf 1080958476085723180) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 972862741059141644) (lf 1925315) (lf 1925315))) (node (node (lf 774704907278172292) (lf 3473761) (lf 7674584201973245181964) (lf 774704907278172292)) (node (lf 1433647) (lf 8855247886883911794712) (lf 1071946878650023972) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 98961281581108) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007368016167084) (lf 1071941933532561430) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1237015) (lf 1008892084880957468) (lf 8781623034677966864398) (lf 1237015)) (node (lf 1499191) (lf 100066027552796) (lf 1099005863568244774) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1080969471202000960) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513849524) (lf 1107976776053604390) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 828746454143238280) (lf 107214463893556) (lf 127553415413782) (lf 828746454143238280)) (node (lf 1007659) (lf 864777994974527518) (lf 8781587035567761784900) (lf 1007659)) (node (lf 2056415) (lf 16912449614) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 1062963871671484496) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 828737101985349640) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 15033983072) (lf 1107986671322202144) (lf 8486322024707295297670)) (node (lf 125358554259650) (lf 810743595270570030) (lf 125358554259650) (lf 125358554259650)) (node (lf 15906676901) (lf 1130504671069667342) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206178758790) (lf 3187075) (lf 1044953870201716748) (lf 783713206178758790)) (node (lf 1071952929991475342) (lf 954846689523990552) (lf 7969885242734605287460) (lf 1071952929991475342)) (node (lf 16107962577) (lf 9298113875234985246772) (lf 16107962577) (lf 16107962577)) (node (lf 1080995317913796782) (lf 108859906113568) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615582834823) (lf 107212987498526) (lf 81367081943060) (lf 100615582834823)) (node (lf 135802102669479) (lf 85767142080540) (lf 936857579513495600) (lf 135802102669479)) (node (lf 53332287348821) (lf 9298239982621621616704) (lf 53332287348821) (lf 53332287348821)) (node (lf 974937) (lf 134150821412912) (lf 974937) (lf 974937))) (node (node (lf 85837127537679366701088780) (lf 13087719478) (lf 828744798566744086) (lf 85837127537679366701088780)) (node (lf 2056347) (lf 1080950779504328734) (lf 9076734941847163109446) (lf 2056347)) (node (lf 8389369933) (lf 131956428636256) (lf 8389369933) (lf 8389369933)) (node (lf 3375385) (lf 138005085749364) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3539277) (lf 8707745983091911983112) (lf 11208417415)) (node (lf 11745468587) (lf 8264843990133075312664) (lf 127557308121120) (lf 11745468587)) (node (lf 1035945575395639430) (lf 963865983540854830) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 1107970730014720014) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161207443) (lf 878296495538143256) (lf 6125057700878335901710) (lf 14161207443)) (node (lf 7717953587) (lf 8855401009271242670104) (lf 1071984265669754916) (lf 7717953587)) (node (lf 64327135043605) (lf 954863182198407222) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 90168208261156) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 18143619768341) (lf 810742501865848876) (lf 1044926382947483668) (lf 18143619768341)) (node (lf 4362543159) (lf 131951865233436) (lf 135255500439600) (lf 4362543159)) (node (lf 6510288969) (lf 14227767368) (lf 6510288969) (lf 6510288969)) (node (lf 1139548161054703804) (lf 891820486613844036) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 86441664369572614550798358) (lf 5100863555) (lf 8707754997987748134934) (lf 86441664369572614550798358)) (node (lf 12685058221) (lf 138549069316126) (lf 9076861048134287851600) (lf 12685058221)) (node (lf 15101321431) (lf 828747552714588168) (lf 15101321431) (lf 15101321431)) (node (lf 3178785) (lf 666607513789169672) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204363) (lf 3506479) (lf 9076473698983914684424) (lf 1204363)) (node (lf 10625756967207516225560) (lf 138551552344140) (lf 972867685371379744) (lf 10625756967207516225560)) (node (lf 1581121) (lf 8265006130714777223212) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 76974068596748) (lf 942187) (lf 942187))) (node (node (lf 42334217805837) (lf 3473751) (lf 738667307118886924) (lf 42334217805837)) (node (lf 95119232770189) (lf 9297933715856727310360) (lf 7674593222366639472676) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 8264961099116549947444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 59930162339885) (lf 747682760361295894) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 99516071190661) (lf 864780749122306076) (lf 1071934784022118414) (lf 99516071190661)) (node (lf 134702322573477) (lf 7084333436405832597532) (lf 9076680881059448520742) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 138550679928886) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566517) (lf 1130512369261789222) (lf 8389566517) (lf 8389566517))) (node (node (lf 84628054252200188107210772) (lf 11543273516) (lf 9002947938064399990804) (lf 84628054252200188107210772)) (node (lf 864792845495992472) (lf 7822230222052832739358) (lf 1062977067757174840) (lf 864792845495992472)) (node (lf 778315) (lf 16107044940) (lf 778315) (lf 778315)) (node (lf 3326211) (lf 127556637384774) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3440955) (lf 7674584199774221926408) (lf 9463472261)) (node (lf 1026919682161262724) (lf 1135023667417153620) (lf 114354578391072) (lf 1026919682161262724)) (node (lf 680003) (lf 8855392013067104190508) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1071941932861472780) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43433863667727) (lf 3178861) (lf 828739301008605196) (lf 43433863667727)) (node (lf 61026184060943) (lf 819738699897421848) (lf 7305739405685070168100) (lf 61026184060943)) (node (lf 53331750412365) (lf 1080962874132201524) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135039063399366828) (lf 90168208162848) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 47832447000599) (lf 1134996726765027356) (lf 9076861011850404134926) (lf 47832447000599)) (node (lf 65424633159703) (lf 7822284264148849655836) (lf 936849882931986480) (lf 65424633159703)) (node (lf 122610110881991) (lf 1008911876090347584) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986896983) (lf 138001863180336) (lf 7986896983) (lf 7986896983))) (node (node (lf 972878684850651272) (lf 1008905279020490804) (lf 738672805482364950) (lf 972878684850651272)) (node (lf 1548459) (lf 8265006123018195828766) (lf 8707836088069808390212) (lf 1548459)) (node (lf 1728667) (lf 117661971955796) (lf 1728667) (lf 1728667)) (node (lf 3162383) (lf 1098992668690514000) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617368583) (lf 3260743) (lf 972852292208689160) (lf 2617368583)) (node (lf 3825606695) (lf 16107724912) (lf 127556502716448) (lf 3825606695)) (node (lf 1026937276495052932) (lf 819750794525327406) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 891797947900542990) (lf 1892455) (lf 1892455))) (node (node (lf 14026907785) (lf 3416479) (lf 6051198666989325418510) (lf 14026907785)) (node (lf 3288719405) (lf 10201137176) (lf 9002902910864219226148) (lf 3288719405)) (node (lf 14430150867) (lf 117659824472116) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 118757658394656) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532435) (lf 107212987547678) (lf 936830091722489876) (lf 118208171532435)) (node (lf 105015642742935) (lf 10469605404) (lf 1071965570347876400) (lf 105015642742935)) (node (lf 53332287348809) (lf 116553870311496) (lf 53332287348809) (lf 53332287348809)) (node (lf 958521) (lf 891813891691561016) (lf 958521) (lf 958521))) (node (node (lf 103914386137229) (lf 107215269249088) (lf 1071939182068629526) (lf 103914386137229)) (node (lf 4362575917) (lf 1080950779504345118) (lf 1062977068696698950) (lf 4362575917)) (node (lf 16980386013) (lf 108862054031430) (lf 16980386013) (lf 16980386013)) (node (lf 3375389) (lf 1130534364192292972) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3457359) (lf 8707754990291166740488) (lf 1122313)) (node (lf 15772016811) (lf 6346391613663047041048) (lf 127557845057568) (lf 15772016811)) (node (lf 48933703852103) (lf 11677564974) (lf 48933703852103) (lf 48933703852103)) (node (lf 131957033582820) (lf 738675560972320788) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 29139004465171) (lf 107212584845336) (lf 7305649321597894688782) (lf 29139004465171)) (node (lf 12282388627) (lf 131951596797976) (lf 828753594659766310) (lf 12282388627)) (node (lf 102762974708232082422267924) (lf 954863182198439990) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507124990184) (lf 891802896575283236) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 18143619768329) (lf 94568939323436) (lf 1062930883168043028) (lf 18143619768329)) (node (lf 466999) (lf 7084324430306089467934) (lf 7305793459875714990136) (lf 466999)) (node (lf 123709622509781) (lf 14362001480) (lf 123709622509781) (lf 123709622509781)) (node (lf 1024113) (lf 972885279906660420) (lf 1024113) (lf 1024113))) (node (node (lf 999886538786652302) (lf 13086867528) (lf 9076734915458884042774) (lf 999886538786652302)) (node (lf 16980091053) (lf 8264925065921484406828) (lf 1099005866923688024) (lf 16980091053)) (node (lf 1843297) (lf 891797947497889800) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 7231790284410349322248) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155659) (lf 3326247) (lf 8707529810309797806088) (lf 155659)) (node (lf 35736342749213) (lf 138551552344136) (lf 1071984264730230806) (lf 35736342749213)) (node (lf 4362592287) (lf 8855247897879028072492) (lf 1108015266275442796) (lf 4362592287)) (node (lf 106389051217826615441096736) (lf 138004279656456) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 83572078723204) (lf 3342673) (lf 8781587002582412951560) (lf 83572078723204)) (node (lf 59926672416811) (lf 711652309108768792) (lf 129757942218784) (lf 59926672416811)) (node (lf 48933166948361) (lf 116559910174766) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 891797948303196180) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 1080953530968047640) (lf 8781388847497343172622) (lf 46732801187861)) (node (lf 31339638464533) (lf 711654508132024348) (lf 1071947978161651750) (lf 31339638464533)) (node (lf 134704470319301) (lf 1008906378532208694) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990771) (lf 1062939682415673380) (lf 1990771) (lf 1990771))) (node (node (lf 48932092846103) (lf 94568939372588) (lf 1044936278552281108) (lf 48932092846103)) (node (lf 3825639449) (lf 8264916051025648255006) (lf 9076680890955053170744) (lf 3825639449)) (node (lf 1008925627905638552) (lf 16912449608) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 8389402689) (lf 138004280148036) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 882780298318970888) (lf 7158066364012550996100)) (node (lf 1368227) (lf 123156241842254) (lf 1107975676205760544) (lf 1368227)) (node (lf 96716463925156082222497824) (lf 963864884029227052) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876163) (lf 828739305504964620) (lf 1876163) (lf 1876163))) (node (node (lf 10537246859) (lf 3440987) (lf 972854491231813644) (lf 10537246859)) (node (lf 130304812884109) (lf 9297942723055982067736) (lf 828752495148138532) (lf 130304812884109)) (node (lf 100344827939109294114897932) (lf 864790089736650804) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 1130511268676403222) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136348821) (lf 107212853313564) (lf 1044943974731137038) (lf 117110136348821)) (node (lf 134702322458773) (lf 810733699665920028) (lf 8707800042780114944038) (lf 134702322458773)) (node (lf 1761367) (lf 1080969471201968192) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 127554490163238) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101715094462601) (lf 95668451000366) (lf 1108013061615042580) (lf 101715094462601)) (node (lf 105565532881048) (lf 819741998432305182) (lf 1044943978355015748) (lf 105565532881048)) (node (lf 1827037) (lf 14227767374) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 1130534361642156102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 6789149491433807593480) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 14362001475) (lf 135247849455648) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 9298122878036193493036) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 137998239006734) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671480971) (lf 3285391) (lf 1107962482066325516) (lf 10671480971)) (node (lf 91277957943850287122169870) (lf 864774696573861912) (lf 9002839860469435924516) (lf 91277957943850287122169870)) (node (lf 62127843418185) (lf 1080962874132234292) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995246) (lf 16844718112) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 84023517546408279781031942) (lf 774708756708950046) (lf 7305586274501646270484) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 85767142047772) (lf 936856480001851440) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 8855392024062220468288) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805928259766) (lf 118757658394672) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1286299) (lf 12080144436) (lf 7969732112650693017622) (lf 1286299)) (node (lf 1564827) (lf 963857187447832606) (lf 1099005865581510724) (lf 1564827)) (node (lf 6510321749) (lf 138552693194836) (lf 6510321749) (lf 6510321749)) (node (lf 3326223) (lf 1062968269717995608) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9597689991) (lf 3424585) (lf 7231952413996934955016) (lf 9597689991)) (node (lf 3825508361) (lf 6346382606463792283672) (lf 972886377069330464) (lf 3825508361)) (node (lf 98531217821732469624815622) (lf 7822284274044454305838) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 127553751859214) (lf 16577798375) (lf 16577798375))) (node (node (lf 13959807112) (lf 3383707) (lf 738668406630514702) (lf 13959807112)) (node (lf 4362477613) (lf 1134990677303214104) (lf 8781587017975575740452) (lf 4362477613)) (node (lf 8929188018558074372242) (lf 138550545711156) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584210993) (lf 129750627352608) (lf 7584210993) (lf 7584210993))) (node (node (lf 6715326495144419672198) (lf 1134996726899245086) (lf 1107966880112705556) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 9298113862040845713436) (lf 1062968266563715120) (lf 9076653869361651826838)) (node (lf 5973401625) (lf 123151745400904) (lf 5973401625) (lf 5973401625)) (node (lf 2072827) (lf 127555698122808) (lf 2072827) (lf 2072827))) (node (node (lf 8117414155484147122316) (lf 1008913531800387648) (lf 8781478923887937257494) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 116558836432926) (lf 9076870049835984470086) (lf 4094009373)) (node (lf 1826911) (lf 698140414741495816) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 630578717843881992) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3440941) (lf 675614714117668872) (lf 1204357)) (node (lf 53330676293663) (lf 13086867532) (lf 9076897045045469675542) (lf 53330676293663)) (node (lf 12953575607) (lf 819749695282135084) (lf 12953575607) (lf 12953575607)) (node (lf 1013431976714764496) (lf 1130534357481406472) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9597722763) (lf 3424597) (lf 8781623031379431981064) (lf 9597722763)) (node (lf 59926672416781) (lf 86871619387416) (lf 1108015258624950304) (lf 59926672416781)) (node (lf 5302231115) (lf 9298239972726016966702) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 972862741596012564) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190675) (lf 734173611149213724) (lf 7969741115451901263886) (lf 99516071190675)) (node (lf 93089501971846011145191444) (lf 8264852999531353325596) (lf 7305739406784581795878) (lf 93089501971846011145191444)) (node (lf 134704738771141) (lf 8855392018564662329398) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 91269867372582) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759285257) (lf 1008900880973979692) (lf 7674728321559367811092) (lf 31337759285257)) (node (lf 532537) (lf 7084333437505344225310) (lf 9076689898154307928120) (lf 532537)) (node (lf 123159866671256) (lf 1080980466318344268) (lf 123159866671256) (lf 123159866671256)) (node (lf 7584096321) (lf 1130534361507938372) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 2483101701) (lf 3522869) (lf 127552475889672) (lf 2483101701)) (node (lf 3557138469) (lf 1597518) (lf 972868784883023904) (lf 3557138469)) (node (lf 12953567420) (lf 94563235102764) (lf 12953567420) (lf 12953567420)) (node (lf 1892547) (lf 1130512367516958732) (lf 1892547) (lf 1892547))) (node (node (lf 11610988677) (lf 3375457) (lf 738667307924226060) (lf 11610988677)) (node (lf 1062952877763674252) (lf 810731500642664472) (lf 972867685371478052) (lf 1062952877763674252)) (node (lf 52232104501263) (lf 9298023803242437673012) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104396091565) (lf 127553751924758) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822230218758660702340) (lf 954848888547205148) (lf 1044949472289357838) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 819740898920677404) (lf 9002983976757023670310) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 954868679756578880) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705544077493) (lf 1071947981182058534) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 119307280490633) (lf 11678277678) (lf 828744798566613014) (lf 119307280490633)) (node (lf 1007679) (lf 8264961087021922041886) (lf 9076689904751377694788) (lf 1007679)) (node (lf 1810587) (lf 15033172046) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 1130522267685158992) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 7969741112153366380552) (lf 13221798021)) (node (lf 1035927981531652258) (lf 15033172003) (lf 972878680487821344) (lf 1035927981531652258)) (node (lf 97926681079912863791333380) (lf 131952938975276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 85221681004558) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745353871) (lf 3252619) (lf 1044943974596919308) (lf 11745353871)) (node (lf 131404458745999) (lf 9298023787849274884120) (lf 1044942876695887908) (lf 131404458745999)) (node (lf 12396716473473078771784) (lf 12080234548) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507192058031) (lf 107760394469408) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87421443301511) (lf 864777994370547742) (lf 9002686729286012026900) (lf 87421443301511)) (node (lf 105015777091735) (lf 1080949679992668188) (lf 1071964470836232240) (lf 105015777091735)) (node (lf 9076798002144061472918) (lf 9298122889031309770816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974965) (lf 129752774836272) (lf 974965) (lf 974965))) (node (node (lf 1286173) (lf 1135007169977540662) (lf 747680004737122326) (lf 1286173)) (node (lf 2056371) (lf 86866653708318) (lf 8707800060372300988486) (lf 2056371)) (node (lf 6241820749) (lf 131955757547606) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 130857454231662) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10134610055) (lf 3440973) (lf 1044936277746974728) (lf 10134610055)) (node (lf 1400875) (lf 702645109854011416) (lf 1098987168514752544) (lf 1400875)) (node (lf 117661100425350) (lf 95662612480046) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040911047) (lf 1071941932995690510) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 878287699444989976) (lf 127552878542862) (lf 10134659219)) (node (lf 11216124835161333678124) (lf 8855392002071987912728) (lf 9002983975657512042532) (lf 11216124835161333678124)) (node (lf 64327403610181) (lf 8265006136212335362102) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722499121) (lf 135250333057056) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7896026205551489900678) (lf 13087522846) (lf 7674584206371291693076) (lf 7896026205551489900678)) (node (lf 3825655861) (lf 117658213859356) (lf 129757942218800) (lf 3825655861)) (node (lf 5973385289) (lf 1008922871206674504) (lf 5973385289) (lf 5973385289)) (node (lf 8389566573) (lf 1130534360702631992) (lf 8389566573) (lf 8389566573))) (node (node (lf 52228882882575) (lf 12886237248) (lf 9076680872263355498518) (lf 52228882882575)) (node (lf 12953559213) (lf 123155906297886) (lf 1071984268622544976) (lf 12953559213)) (node (lf 6376054863) (lf 1130494775062216712) (lf 6376054863) (lf 6376054863)) (node (lf 3473695) (lf 8707502788712033533960) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 8707538817509052563464) (lf 1204359)) (node (lf 53330676293657) (lf 123151745384515) (lf 882795691481792544) (lf 53330676293657)) (node (lf 12819292319) (lf 864785691287486508) (lf 12819292319) (lf 12819292319)) (node (lf 123709823844560) (lf 698136016963354636) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 13624270987) (lf 3359063) (lf 1108013060809736200) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 7895981166252251250712) (lf 6789149506826970382372) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 819754093060210740) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 1071941933398343700) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86321931657349) (lf 878297595318222876) (lf 936826793187737614) (lf 86321931657349)) (node (lf 93091568025198314593222676) (lf 774704902915325980) (lf 1044942876830105638) (lf 93091568025198314593222676)) (node (lf 121510330671253) (lf 123157516910646) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566579) (lf 882796796832153638) (lf 8389566579) (lf 8389566579))) (node (node (lf 48930482233353) (lf 1135001672419401772) (lf 1044943975133790228) (lf 48930482233353)) (node (lf 101717107974297) (lf 7084360459103108497438) (lf 1044953873154506808) (lf 101717107974297)) (node (lf 1007709) (lf 1135030259721961548) (lf 1007709) (lf 1007709)) (node (lf 3219847) (lf 972886381565771846) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 6789140484234552836104) (lf 4630618117)) (node (lf 810742502000967812) (lf 1080980471888609364) (lf 101158828245024) (lf 810742502000967812)) (node (lf 565315) (lf 11543347244) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 127553751842828) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3514795) (lf 1044925282898968588) (lf 1171471)) (node (lf 26941189349391) (lf 9297969744653746339864) (lf 1098968476816900132) (lf 26941189349391)) (node (lf 100949364644900102929465358) (lf 954862082686779444) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218402152620) (lf 1098963531296833558) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 17044108140563) (lf 1008913529384468508) (lf 1062977064938602510) (lf 17044108140563)) (node (lf 31339772698647) (lf 864776895194464284) (lf 9076861025044543668262) (lf 31339772698647)) (node (lf 119311441748167) (lf 12885524544) (lf 119311441748167) (lf 119311441748167)) (node (lf 1103514964915290292) (lf 1130538757541249062) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 972861642219094152) (lf 107214463926324) (lf 1062931982679539734) (lf 972861642219094152)) (node (lf 94905178124558540946620442) (lf 864777995108745246) (lf 9002947964452679057476) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 8265105231896812109908) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 1130533262801600592) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 882780298319101960) (lf 1543577607)) (node (lf 3288653861) (lf 1135039060579942512) (lf 891820483057057824) (lf 3288653861)) (node (lf 116561454579844) (lf 9297969756748374245422) (lf 116561454579844) (lf 116561454579844)) (node (lf 16443547845) (lf 882790748645785614) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722761) (lf 3219847) (lf 1062977064804384780) (lf 9597722761)) (node (lf 1071961176664260750) (lf 963853888912949272) (lf 1044943976207532068) (lf 1071961176664260750)) (node (lf 1728595) (lf 116560312827956) (lf 1728595) (lf 1728595)) (node (lf 131957436268718) (lf 138001997414432) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 118207768879239) (lf 86866519416862) (lf 828743699054985236) (lf 118207768879239)) (node (lf 135802102669463) (lf 954848888547278876) (lf 972886377069330480) (lf 135802102669463)) (node (lf 48934106603593) (lf 131954281152576) (lf 48934106603593) (lf 48934106603593)) (node (lf 974905) (lf 135250333057072) (lf 974905) (lf 974905))) (node (node (lf 85837127663781805736280084) (lf 105558217089088) (lf 882787994900496406) (lf 85837127663781805736280084)) (node (lf 9224227824150015983770) (lf 1134993975838081054) (lf 1044953874094030918) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 138553498501216) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 135255500742774) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 9002893888271801679880) (lf 13355901063)) (node (lf 11611234443) (lf 8855139800492854706200) (lf 1062963868517138464) (lf 11611234443)) (node (lf 44535120453701) (lf 1080959575597318190) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1130538755930636302) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 810737553325326360) (lf 738668407435853838) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 117657945423896) (lf 1099005863434027044) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 963870381587365942) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074449) (lf 828752501791981604) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13745439023113) (lf 878300894926897196) (lf 828743699055116308) (lf 13745439023113)) (node (lf 35737953558553) (lf 138548935098396) (lf 1071986461069115440) (lf 35737953558553)) (node (lf 53332287234073) (lf 1008923970718318664) (lf 53332287234073) (lf 53332287234073)) (node (lf 1139548161054572732) (lf 1130512371275055172) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 86441664369572614550798350) (lf 13086851144) (lf 9076689879462610255894) (lf 86441664369572614550798350)) (node (lf 12685058205) (lf 6641611587432091074604) (lf 9076897076931306881104) (lf 12685058205)) (node (lf 15101321375) (lf 1130504670667014152) (lf 15101321375) (lf 15101321375)) (node (lf 3277089) (lf 6051198663690790535176) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335435) (lf 3522863) (lf 738665108095631368) (lf 1335435)) (node (lf 10625756967207516209176) (lf 1335372) (lf 127554354970656) (lf 10625756967207516209176)) (node (lf 35737953509409) (lf 8855301941074556616748) (lf 35737953509409) (lf 35737953509409)) (node (lf 106994141370981130044981282) (lf 738675560435449868) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887652997285959254020) (lf 3490135) (lf 76969035431948) (lf 9887652997285959254020)) (node (lf 130303739125925) (lf 94568200896536) (lf 7969741127546529169444) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 9297978767246163886132) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 85222217875478) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108257235077) (lf 878307490923020316) (lf 1107963581577953294) (lf 117108257235077)) (node (lf 103916265447589) (lf 783712101901647900) (lf 1044943976341749798) (lf 103916265447589)) (node (lf 9003002018649834406036) (lf 105558217130048) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852564533) (lf 936839992360697894) (lf 7852564533) (lf 7852564533))) (node (node (lf 84628054252200188107210760) (lf 13087637548) (lf 1044953870738587668) (lf 84628054252200188107210760)) (node (lf 105565532897460) (lf 8264952079822667284510) (lf 1071984267011932216) (lf 105565532897460)) (node (lf 1007711) (lf 16912449612) (lf 1007711) (lf 1007711)) (node (lf 3350935) (lf 138004280164422) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3473723) (lf 7969732104954111623176) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 14227767363) (lf 118753161773088) (lf 8412526040113556504708)) (node (lf 1614019) (lf 9298113870836938735660) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1130534357749841932) (lf 1876069) (lf 1876069))) (node (node (lf 9961448981879698046982) (lf 3244397) (lf 891789696731316236) (lf 9961448981879698046982)) (node (lf 25841409253391) (lf 819738700300075032) (lf 7674674287159932289060) (lf 25841409253391)) (node (lf 62127843434573) (lf 1135006070465953844) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 91269867290656) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 1134992876326379548) (lf 9076870019049658892302) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 7896071240443822080028) (lf 127555697311792) (lf 93694038668630720082395158)) (node (lf 122610110881943) (lf 1080969471202017344) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 108862053597232) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 1080962877555081268) (lf 6789140491931134230550) (lf 1269787)) (node (lf 1548443) (lf 8855301933377975222302) (lf 9002983993249698086980) (lf 1548443)) (node (lf 2056395) (lf 9298167936022699835476) (lf 2056395) (lf 2056395)) (node (lf 3211535) (lf 1130537660848177232) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 127552476020744) (lf 4764852231)) (node (lf 3288653833) (lf 16912769148) (lf 1062957271447273504) (lf 3288653833)) (node (lf 1630279) (lf 819750794927980590) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1130512367651176462) (lf 7449927751) (lf 7449927751))) (node (node (lf 9530605704) (lf 3441021) (lf 6051207674188580175886) (lf 9530605704)) (node (lf 35737416622125) (lf 83568118824984) (lf 9076689887159191650340) (lf 35737416622125)) (node (lf 14295916691) (lf 9298167918430513791028) (lf 14295916691) (lf 14295916691)) (node (lf 7584211053) (lf 118755510911008) (lf 7584211053) (lf 7584211053))) (node (node (lf 118209782145171) (lf 954849988058832926) (lf 972858889278324756) (lf 118209782145171)) (node (lf 135801968320663) (lf 1008892084881047580) (lf 127557308121136) (lf 135801968320663)) (node (lf 6510288983) (lf 131948912148552) (lf 6510288983) (lf 6510288983)) (node (lf 7852466233) (lf 1130512370469748792) (lf 7852466233) (lf 7852466233))) (node (node (lf 846763051944411276) (lf 954868679756505152) (lf 1098960780235505686) (lf 846763051944411276)) (node (lf 4362575901) (lf 10603839518) (lf 1071984267951456326) (lf 4362575901)) (node (lf 15101304989) (lf 698134917183275016) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 1099008061853302892) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4899151881) (lf 3539279) (lf 9002902895471056437256) (lf 4899151881)) (node (lf 8633859947400709554314) (lf 6420178589958019465240) (lf 1062968266563715104) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 954858784151945262) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957033582820) (lf 747682760227078164) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 29139004497941) (lf 83567984533528) (lf 7674584203072756809742) (lf 29139004497941)) (node (lf 16308953267) (lf 138548666662936) (lf 882796790993518630) (lf 16308953267)) (node (lf 102762974726248130400518164) (lf 1008906378532192310) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1085498367919587536) (lf 1130512369127571492) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31338296188951) (lf 107213927022636) (lf 1107966880112836628) (lf 31338296188951)) (node (lf 3825655833) (lf 774706002158518302) (lf 7674728341350577111096) (lf 3825655833)) (node (lf 119311441764505) (lf 1135030259721961544) (lf 119311441764505) (lf 119311441764505)) (node (lf 1024097) (lf 1130522266879852612) (lf 1024097) (lf 1024097))) (node (node (lf 999903581552459926) (lf 116561319460936) (lf 1044953870872805398) (lf 999903581552459926)) (node (lf 16980091037) (lf 8855220876281263800364) (lf 1108013066178445400) (lf 16980091037)) (node (lf 6510288977) (lf 1130512367248523272) (lf 6510288977) (lf 6510288977)) (node (lf 3211559) (lf 7305577260705321746440) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p36481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x556e34086250e895566335953caaaf00ec27880ed08a2051442587cf91aa1f3aaa7c43f2a9d552628885132a924b2aaaac54506ae05aaaa9c3250a261cda350c6870d4155463178631004d5446a88885eaa9f012422c554d89ea4ba2a4fc4410cce527aaa5c66b0d01552632192e8aa8f1d5c95f400380064b8aaa2c22704a5550e334953d8c9a1a02a63d4c70101000ea4492d32a7a4afc0019541a53a53e612f92ac90bb4ba4016c74f25d5000e02c8439044e19aca518253238a0cd41aa92eb2a0e14bc42b885d11aa231c3d587d3005a4b840c2808100060512016c059005a53e4040553f803a02d2a9ec269255954ee34486b6aa730aec364553786aa094aa9ac6890da954ce37986650da9548e21f9522aa631bcc36a552f8a9e1acaa96c2bb255954ae3ef87eaaa5309f41eb54c7a98e2132a93c1dd026154960f5921aaa47013422d55218eae4baaa8fc66b29455476274851108a24b2aa8dc41f243500b60148031005a45bc96585112a3310fc326845aaa2f002c00d86570a1e116aa8ad45910b1544e2898325025d54464568804aa1f05cc0d981ad25c245bc29580ed0285543631986da8a7f14fc29d85c28a9f18cc398454d8a9a16c42a7550b80f251daa84c6570a1e530a3fec43f0ff953e60be921a828710e4233814329f22172a83c6610a5e119aa82c1a908e701a404343678ce601b4239436586ca0f0c1b355038c961a02a80c06d0cde14f423954ff919e1f02a7ec00f0016059aa7dc00b02d111b6220846ca9f3231c3e9433380e611c2197c33307760cbaa7bc5db0bea183a46cc07911b153d60a985f90a9553ce2a0846c833705bc8ab8191249d05be0c7819b22bd05ae0b7801702d553c6817921f04ce4942a77c225008e08da39cc393071e2ab20c3c18722be493c0bc91b2830f1ce48ab818722811ce60c9817b235d1cd607781288d7b1ce431287348d731af431186b8a9db2384408c8cd1021352638e87211a9120564248814a9d7196c11f45098a12170aa74c70b0e65539e38586570e6508061df83b90bee080212ac41708320952a72c0ef02d11b4e31186d2a9c721b446e8878a9c3104c21654df8d121aea3a6d4450e6d1d263a4862d0e995376209842ea8730724a1c85c28c2f0ef41e2842e8c2b185c2d38614906b234c41a445d887e195c22e85e30a3250420f2c1c703c9536e1148277004d53662088428a9af198c232c43908c9535621c806508cd534e17b83d6a9a31d4c3a89396a99f089c338863ca99b03d429d84e6a997021ca64c06701c9531e46b87aca98b237c447c8d3111d530e21f804308b5530631e87690e1e170aa5fc437089d52f646a8856a97749049188257243d2c1659b8b05041629b28a2c18902fa06548a254b98aa2162aa5bc6650cf552d63b4870d0b8552ce3968776a96303bc09554af891e172424f48b9882e22e2a56c1c3081604e40fa45958386103405e81f6894f1ca4392863c83ff07240ff44a18942165425354ab8a6a52a63d087ec8f0b354c3bccdd50f0a375a099c7670eee1de438586510c7904b6096800f026510ce11280410cb20c8c11e443188660ee42184797809a115a3cac0090f2e1e52a53c68f09251f6646987d8a94b193422a54a3844e0d4c12954a18a261622a4fc54108e5145628385150b85527617f83d6a93711043348472a93301340975497803a05a2237c44108dd525621f8225009e009aa49c2750551524646b87ca9cdf39cc73785c2a91f196c0278458a91b22b4429548b8e161d2a237c54308dd52263349484913f03c41eb47fb80960c9c097479f8f3e1fea04cc1cd01311fa644f87e8a90f11042375485888211c2a41c66f290319dc1695477888251daa3fc01d02e1049609287e8a8fb12d4a3dc7a30fdd51e634486d0a8ef19dc23854758cea094aa39c22704a951c60778166a8df0fec0f1412591ce22ba08ac125022a009aa36c111023e009aa35c27505ad078e2f181e288eb110423a5469888219dc23a5467844e19dc12a546587e210baa31c6af055d518642787b7919e1edaa2bc3f3085d22fe0e3945690ef239c43b485190a21f3646387cc905f233c45f47a78f4e20baa2fc5dd28bb0fe4a2dc7670ef1516646b884c91b319dc129489791ce225a43ec7df11611e8e3d1887c901b2374406489f91ce23623d0c7a1113520de44f88b7106d51460e39450a8af0fc40f2545587de50f2a29c82911a61f82a28c5e507fe0792a27c22f2561513641488d311bd512e13a82d2a89318843a346858ae635c2341c6830c421a12a23c22f2429511631686330da1510e31086230da1238e3d288e2a8830e6ca09543f845208ac1eb543d84ea0abaa1dc8470fbf23743ef543981ea07fa413c8dd104d50de22184450b8550d61798312a867156426c84faa863136429a542f863250aaa16c2f7285709d41fa83d6a85307042ec81d6a84f0fdc08c94108f531ea444b8534a84b07940f083f7025d508e1219228a8430bcc1a0541f824206f245cc1c902a207fa3fec65708b51b6646a87fc8daf1b5c31586d8903f1e9c40f47938f2622e430f481b919a206a40bc8e7102d50760778026a8370724100541989ba147a46dc8dd11b5505e422941591ce1fa23f8c8b70fe1504e1f684288fcb0fd415547a58f4a1f920f1c1c70236078aa08c1c703c5503e34983d10b85) (ReplayFast.packedGroup 6 0xef415948ab8b4a0edc46588aaa07b01b4780c66f29090d9e220854106cd2e5e34486b2963f194caa748d1882a50b2465c8b7108123160358002868f0d1c1eb489b80865412446c85b29fe031242bc22706be51d2429c22704aa07ea41cc22706aa19d412747ab90ae23543d580808007089c00148078ce653ca401c8b10fa7237444647cba876109a3e0d4b50b8603d427347bd80f251a228bc0f30b85142628b850888a310dc2284741809a009a363c5110362162a31fc5310b4a226c46988a6800f0fb421740038cea54da000d2e3000619a42208001000e40f2016c1ad0a49000697180030cd2110400095032a864ba49658487005a4b82238c5050b85051633480638882001e03684708007000c02992d308724b8c0a2903d00d201ac03391c5253a43fc1118663000e199433392e725d60b04258852f067a018a003d2ad028a40f4971800125a61a04312800300ce43fc035929d00d2471402980070c7e0cf4975463f866a1d1a003c2b90cc6088c12388011006233c46387c10fa6486c0f58007017d094e15c8663044610e42588253118a232c467884310b620043e38469048e04fc062425389621a1c37186c8828b4b8c0a2866b2a81051641c92d280c7091ca88846880074b4c00092e30006018c970848108f2094c81e92cb253a010ca9e822300ca198c04386650cce05cc0d381ad25ce4bac8e2916f0a5203b419e81450fa6231c401952d048d187646a87bc828f233c4624063887200049718f01255a2c7c0d986830ffe021c36e916f001e010c01e92cb216a051c32e866b0cca199c94e92e725d6088c15d806300ca471490d80e503a218fc12388071086232c46886c70d96187423087408d470a3c320849b0d4118fe19a83a3074a059c1f680cf03be2c8a031c22300c603b419e852f048e200c46387d30f9605120a3d2e30d061b7434095030c7e192497492e5051e126c0a38853115a23043b786a2963f4ab4971903d163e19ac12f929c963f20e481e486183565552426c01d01a920e6971800108f654f4965400380064b4a3ffc1af0a4b00fc04345218c9a1482001c0032abd051e32692cb0c7e552401d8452800f03140038461028d0b2e00381408007094c00192e084a7000497184792ab24b2a001c2cb238a000c971866b044e4afc292903d2ab21a0412882532a064b2c324841525d24b943ff8087007e00f48b7832f216a0c2c24d817915611ffe97491c521fe4ab495f8f01035e486c0fd916f065e07ac20f830b08622e5a292d2ad04d24afa001c00305970b2caa392ea8a431444a91435b91ce20e41db42cba5c619ac113835f04a5000e971866b257e000c97595032ac1000e95692e30cd6089c95f80032ab21a0412882532a064b2c32482cb06b64ba49728521007e00f48b7832f216a0ab4185849b051e300a290d2e30c924b949748627255a4afc780808701ae03240d790b5055a009c8b7832f051e03dcaa4830b09be3012001d2bf04d240f2000c003000201b481e80792a8100b6a79802c8003000c97192d30a4a1484035929d00ce43fc95682b90cc601a48e280532436000497081438302050a000d2ad21fe486c8e281eb0572198ca8782231e022a840ba916f0002091c19a833d25d6199c34086250e8d000621c87ff100e200446b8843119e213443087c108ce02fc2938001163e162a550ca852a422a82a92c0ed02f613c401d810aaa1f5494a8745218a42000aaa6c3f5066153e638587448a43148494e94f920795526326864b2a9a4b2aa90c41903f51496292806b2abd547632486890de61ada58fd5492a39236618584f50215217632f84b108c9149681e92bf04c24a74290c07101cd000e9719489000513ce11388d8889f068c04340a58a4216a42924003a5a6000c81e92e3089e13cc42e91c502e6021c01f916f014a4b840c6921a814b547c94e8683255a021c01e90b5007e45bc02192cb0052003c331806508723c0490d81d12ad6119c42c885f11ae22b43da880501ca548419a94fd07460e9406783ed03be029458f55218cc601941118247014b0aec16e92e72a420292ab5c5270b1a162c0b485db2ad317dc309485d82e6021c01f916f0f9705d490d44f3a5c6000c81e92d309e6113a084c03701da13c40e881088287017c21c852b03d6119c0a1885b000e233c3e080be89e713cc8e281a7010e010c01f803d0f9513ce42e929d0cc60194ab490b509e6021c021803f0f974b2c8b790b51e02486c3e581d125c229b427881e10bc62b523e5d16f216a3c0490d81d114da07842f185df0b1d13ce21c81b3035a0214970916f243614ac076803303a2119c42c88d70f96042427484f309e24ba4965864b08b710fc22d5569807a035c043921b21fe07aca87485d844e19ac129950306aa2172a90c49b0de64b92227c44f0c7e5482ab3c4652acb030ca7f885aaa434afc34086672a41558e2f181e0aac31d4c974444f889e557e94e955f257d55761e582d0889f4b4caae90b5089e4afaa8dc67d0c7a09f436682d6889f556496580370cd6089c12882b508721a0c34086dd0c924b9424d844f10a622b441092ad051e546c177555da57e557494e955f84ba4ab2aaec66b044e09441298415007a4afc78080870d02035c32592ad243643fc974841f2aba47141af875325d5557609a81eb03f62ecca2083891731)) (q (ReplayFast.packedGroup 6 0x46fca1691bca8cf470c90c92bd255607ac20f843117654b0646e81412a3e2eac00092c1035a0d44255805f178a326c90e929f255e07ac446d2e70572223264dd54700012f1625591ab238e46ec30094a725cd0d468e1916d2432326c0f586672a0654f434080a525ba4b2431284f50e962f141a881faa583543ca3392c0aa1f0004a6b9547292346fc8dd825d237947368e385292399326e8e192d52432548caa081eb1aee54b45e34baba206547c0a088dd00024b5c8e4954725d92e6e20b81fa8fa30be407b414182e623740008c9b119a06bc0d9951f28ea53348e0805b242e07ac95d8bab00d619ac42995452a060cd41978b9b09564b248b692dd01da00ec18584f50282042ca4887d097370e245cd4bab919a06cc0d7951f25764704a66921703d651d4a878bab0956535a5d5d47517565446333955a97574aec8e094cd242e07ac1b28bab03fa54b42d885a70a461612a87d5030cca199ca908365175654b4a8752bba57a11dc95d550f975607ec1e183b908260ca4a8784c5199a0dbc683550f871e34b25d5c37d1755485e90b84772431326e46e80012a1e437cab5910321fa11f488081af03665424aac90dd21f2442419790f506160cdca8888d5193555ae036949b22055586640813f18bd557e33394f8aa1f039401e80012a3e543c0d7955e90a701ac3358852aa1f0394ab0950e9937326c1b286672a795586326803d08b1543e04195612a122374000951f03660cbc96191c9243e07aca8781fb0832105c12688d2aac70bf407b5561aa3e039401e80012abf22ecaabc64d08b1555646992c2a383470c23b91c0aa9353fc3cc4d679ace54b45e15547895614ac6b255418a5614b496f54b3910a213a466c8cd00da526ca5992ecaa6f450c8df830b239554b62fb81fcaa474b543009218aa4312b425592da8a3314643fe551f80da521aa89c06d29355446332953caa1f4b5c97b917109560c2c5cd4eff9dfa3bfc2e15507a39207ac90f5501a37607ac90854f7a37e07ac90a48dd91ba53ce01e80e48c3352fc30c8464a9d71924379867ea9af4a6c95e825d2555533687e847721f551d6a3a92d6a967120c96748dd80d2000446e9487010e54140d392c121f24af490a860108fa12ac30a8d66a94f1a0c42d86dd294d52be2af857915ad529e44284ce968f19bc23a48ddaa0a000446e8b46a94b192433d4b4780d2521c90e90e7168e48642558d650a52489c42b9211291f0974909547588ee4b3aa1dc65308b12d1e90e847d243123760348001290e021ca82943b11ba1854a438b4728ea12ac87b91010c0235dc12e852921ea215c885547586d64aac96a841f0c0210c46924b4786d6359c30092af083e0974690929f0cd60944aa2841102a210a45e183f104122d1a46ec00111ba3594469885725ae4bb429492f8a877000445d88cd2ab250ec23e9467a55e097494f543ba556097494d542d883e10c46905425814e009a46ec8dd25ad503ea228744a5d7510ca5b52e986162aca966c417220f17dca0d4a758cca51e210fc08903a200cc050821f0fee1ee2473c5df07ee079246ec4ab2205235e2ef81e091ab12ac2549106917722ec97648d3a562097495048cf8ce20942466c8cd25aa11dc96648cd890611f496447cd8bfa1632004c7cd0011231e5668a8d040e29d245dc47d25ad22de0bd95568f8350dc3e048ad80ce5212129c05d04a522a60e3942490a707244294109831a0422453c76b281d22960d895128d471b8c35148a388825402449c4392a0d05be0ca816e91131d9ca594849897a52ba0ebc1c103ad07c60e181f083ef070c0fb47718ec61dc2118c221046107660e081d883b707040ed41d38382074a0eac1c103a9113621b844c88a710dc22941f9838607e20fac1c303e907ce0e181f2848f088c12344678872119a231c43908c511a621c84688fe721243f947e790921f9a3edc8490fb521ce45b8892908722dc439479d90861e72411c84310451f1e42187c68f5f210c3d7485f915a217a3e2c8ad0f891eee45687ba90e323344384869919a21a2433c8d310cd20a646988289013234c404483d91ba20f23cdc8dd0f3521b646e886c907f239c41f408d91ce0232418c8e710611fde46387f6910b233c44247b591ae1ed23c8c8d50f21187e45d861e8b4b229c2d248419152169241fc8a30b4920f645285a489b7222426d43b790820eda41dc83d076d1ec641f83b68f3720ec1db408d8f620232004c79b00111e663cc80088f231e44004479d8f3a0022973c66300ca12ac23252e5838e558a971c66f08d9217602f885ca5c315f4a7b433388820cca12ac22704a94b4e11294eaa5971114a6652bf80ca535a956c443294d16562f985948f2f10fc3cb446f80ee11ba94ec43f294903de0e580f68e271da4389427f845209fa128c22704a1093e113824e8927110c24941df838e077a0f0c1c703c1079e0e381e6847f089411f423d844a08f211cc225047108ee112823a849b089c1264457887e115a349c76b0d251dde3b387768eeb1d9c3ba47738ece1dca180c22b0601139e22284e6846f089411b41fd839207f2101c1c9040507ee0e481fa8ef71d9c3bd4459887e116222ac43f08a9215e03a8856a43701d4a8f51c580f2519a8b7c43f291d43fe02f806521e942d61d183ed0749232e26e85468567052401342ad855a) (q (ReplayFast.packedGroup 6 0x3f84131825d25f61ee499b4d658082541267bc88f0b492b5e32c823c953319aca814a9785ee10541b14a938b4e152a53ec6212909050ea0381450285180609094188433053407b4143a80e4f9410c92fb2802050c23c916f2795050e7f08fe304324bec3dc93370082193c11e9379028644f403380d7010e180412e93a48c03436c947860107ea4f9410c92fb28020c840d391a903be482c2a681d10a562d2a0a1d3e51fc23f8c10c92fb0f724cdc331804128024de415c928f0286097490593a50f9f01a40d380868f7301040358bda8c3b193c11d460184324bec020823b0c9e501a10cc21901b64fd406b822d055a4de486d828b0f72187430047b980ce5224a034219a6f20864300cc9b2415086689e940104324fd494794070f72180423e8ad68c0318040f581351acd1ee62558ad68c3b04d4a0093e50a9a14ac23e8c26843304d489e822d28024de406e90db055a4a3c145818103d600d48d48219035a098c9d2421994fa2a4c0fe952d0bf22a642ae8a96806b07ac044828b006a016c0e8809f0f661ee430e87f7017e0b8c10c42cb80b618743e782cb017d33ce2d8860e996b4f2c116937921b60ab414584971529326e12b8263280e4cdc90d93a497b719ac3278bcbaa8a094411e88d104752f1e32d823c978b0fbc2148bc3878a0aba5d3c65b04752e6e0208236973300ec21b80ed0012549256bc14527c92b4e4198340889b00ec2264abf859a19c4a3948cf859a233a286c41706c511c62868470957b0e64214409185421a340484aa1881e10aa30cc037092e1862440c29910221ec230cc4cb11062204a2c94bd0c31237602f885d057a5592469c2f7065122ee33a8250910b03dc013485383d614bc5ed4801aa2a21723e6c62b0d650246048827e818b016c06247c78cda503a2c6c641011200dc14780a328c252fa267c2b900ba022401b849701861efc30e87b51102028c17484ca88cf1994a7540c583d60312226c4f1089905062ee877281830ef40f2406180c201ac0a087c680c303040a088dd0002214ca89858d21fa133c46a90f50cc6437c030800121ce200456b846702ea060442d90dd2202221429087cd21f61a0c36e86f309a2125488248018cca14bcaad910a899f1634429951321fa43d446e90df0182050495f885b110a439c0008ad30302133c880458d8182050446e8001100212ac2c688bb2375163640080010282237406088530b1a000425588bb91762b4a228c64308a11636973885b110a12ac5e284cf8d06163436e84ce9003050400088dd0182214ca8988d32a42199494d8efd238648640f588012a06060496e92d50d0616342c586f32a5a176c96c87730ede2f2a469c8532a264a6c46e81410182470c77e921903d622ec40048cd919a2f1c09c8cf6919b04f409d8ba69177359409e813b19e62e6c5e14853a206000446e80c12a3e472496b94bb03d64a84255805b25ce216ca7f80c505724ac2400ca85154207ec12184171579133e2fe84ce8183030400091032a261334a6640c18282030403587c7a9e6021a388c043010d1b1e1dc83688617552406140c182820304a8f87c711ba00042c6952d061611dc36380e510021c4494c480181ca000423b8801242e484ca9e8b1f0cca488412992229003198c02f8001095607ac38892a90572031454494ff10b62004234813d048d1c46341953d163e1b2e33287008d8f13348e0430b82821f1c06087110b1a162c2ed88dd2a5a1a0ca8f800123864a6c90c81eb25560ae418584bb2a421994379950325b24b743b9876f17ad0c2e0f5805b0d061b742c685fd00020c2c06287c511922a240ba916d0d8e4b2424a92d90c921bcc42986cb25b51c46060951f00021c4426692ba8e230304a8f87c70282237400088bb29ae11dc25588cd25324844a84852102fe1c42466c001095622ec19b88bb0002233490b95090a424894197915102f24ba2466c17f03d62a245cd8abe917700048e191c1235612aca848521228654dc197818b15651c46951832f25d245a2060d51f000223740a087c711a64b0c8e4921f018212ac96b40c183d64a8445d805b28ea542406090b7163e4ac496b82b9018a4bcca7f825310b6200497a8469048e14bc19a871125f103060f5805b28ea022406087c30fee163436385fd22e205d40e8821a8e2319b485a83a30d8e1d2c38883309177198c96b488d80d6021a443c6670d01214e32e86808f8f0004a8f88bb119a1336021955686a31994340430b818a13343e38886828305041a881af0366214c86e90e721f243dc20f888d220619aca81832f22120c2c2188ca2911b43e487b825d21e9214e1a881b3035e547c0a088dd0002326c5cc84ab111a19ac4299503065e35dc5e181eb22a2489465a830b29ed35de19795371969223602f8001095652446bb929729ee22349534d779aee07aca4795009aef2f0c0fd8417082633cc1ba8d209733470c8b69219257a07aca6b866b10a6540c19792dd06162e6264dc00125ae12ac64d806b1aee541c5e14d7783f6105c20c824c993706ccaaa4bab87e25042462c41303f50d46a8f835121fa237486f91010a56050400090e70c0218546bb43519756547c0a088dd00024b0442991bd035a23141a884ab237e326c90e92f103d614bc5e351bfa39a35928dec00128ce12ac8de8c9b243a07ac5e151bda356) (ReplayFast.packedGroup 6 0x2bbc1028be295371ae49fc8c111872467c0808afb0d3e2a6a61cc797064a4eec9fe8449251d304658c8b338d3e2dca570cd9b1b1e2d64218839b0d061a14570871b27fa0404192919e91c33674a3093f507da23840f2941101ba0464218858b0d0a0c8434192e691c312e43a093f5281e518468c85d50ec61ae460883e90d3e2ccc4708d0f1b721cfc9f24c11982230ac61c8c45187a2c642ab848f0bde1cfc23084d9038218fa470c5d50e361dc447088710946128424784491ad12cce8dd809d091e2d3c5998b6d16ca11242ab85ef0e7e118426c849d0a6236c644b886a9a3336c46c18d19189a370c6e6848f0892155c2e785ef0e7e118426c853128ea2262a30c4b90e824fd4a078dd91b8a4fd425c83ed0bea18442c085531b3a1c6ca30869f189d51d6436849f0136027445f8b72a81f0fb43bb945b0e4e1cac38a86950d6e11543158747281e519e2fa86110aa61604a30cd851b6636746e28afd091e173c224849d10de223c27f80f9020250445ba540f88da361468d8db31b3a37146e784490e7e11849d753f58e82346c3a093f50bba0fcc3bb945b0ca21adc319868b0c561d9c39b8747165236cc6c28dcf08da1cfca07542d911e13da9e0c4490aae4f029f3c46127cd5076208842ea81f11847d5940f0c124f6e2b193daa827104416b540f8c22501e28185c2a7eb4fd46ce54058bbe2eaa9facdd91b66313c67283e90d3e175424784b927ea1c743b888e110e2128c04e8b74a8030bcc1ad53f587d21a7c2ea84b90bbe0fc40f2809b094621c4470871d0ee12ca62fa8b28a7cb1d2406253a587c2173c04e9379820e076a96ec0cf220d4aee2c191bd8bb61842594c57d0c212ad606782d690ff19ac127481f903e21fa3a0c40f0d0646ac3a0910725ba154c217843107b20ef41f783f107e60dac1cc8ab5165230d46158b19180e2e2403f85d701fe081495d4b29956a441c5949378979321c43f14b298d72441c9d28b2917922fc48e0807f0d3e435c06e909096531ae41028b4f16c22dcc59491bd00fe1a7c11782d10492424497993cb8082021a9d2d28724820a3c14690a929de487a9bccb59198e2f546cd80ff0bb21c74102822f062e514c0eb52dd8e821a0c96e52fb8ce6018a55ac6b9156a2b8457d8a9b0e3a08bc34f940525e64bc632c8238a5cf4d94846826525d94b762079107085e10c41f783f107e60e6497886110bb61a1497392dd17e14b9e35c92e725f54cde899927d03d647fa97dcbd517121a7c9fc52f1a20e17d457a92e9a5ce2fca96ecb7325ba2bea973cafd16ea4b76102927ca5b7124c2e152c991c221c425152c18162079295dc1a103ae482e3ef87d68e831a0c06c80db0e82482a94cc2a904f21aca947c71b1b05488e28f851b15b70134a1d46858d0a2b6c2b78aee8d0b15ec3424af5a4462b6c2b18af4a447159c2bd8d78a433194439992178c661aca8d5c40f1fd30e54a094991871232f23a0c8bf081e10bc21883d907da0fbc1f9836b07321ae43a08b4f16322dcc53b807f0d3e42423a0c5d713221d0465e8c2b1b061c7407f822f013a076ca29831693232a6c8d58afa8e8301fc8178fe9212208148e0809d03a2126c06585f703fe031c4c88993200a41cc0ad8740a417036445f80db0d06103c6af8b59085e10c41f683ef0732331c61a8ae1045e03fc03f9041200a47360258236a3832e2404e8b10a37b1ae458c8b2116b22dcc05e91bca37f193c11c48bf8bbe22fa8dec69f226d46ee61c8d8b013a2d828d5c09d0d3e435a8d4c5df03c945c603b9486957b103c55e51438346539289ec64f2217010411d510980de507255fc071157d1fee28987fa909b01bc4268170a20b206c3d8510380e63c02880c6f70cfd43f602380e888a313d422848cf80e2233a87dc6330e6d43e6023823aa1eb0d04873c8370a692a960258aa4a1bf17e4a0d50dd801608f286dc0452a4d0b2e0f582caa16b01d4a51509980961964193823c9fc722642984fe18092115a29ec65b0a793bf604992ac84ff09fc1eb4d778c66188c39b453d809e116a29bc53d0a6e170a6b3c5110f2d32d6326954e8a33013428c4c9b894621064388840954b193c190823c904301dca44480585ee0d8a3e2c6690665133e2ee945a88d3193c340429d8cd21a020a1c67704a10316062909902864bec13293788287031484c8143266e097c9bc4143a80e193caa540c5899e00f40a18d67274a06cc9bc80872a0a014c036806b00ce037490593e5266e44f49fa928f0cc60ae412b84ab25f6501c062864f0f8a53fc340823b100a216c332829d048e11a416a813d1549133e64d920b21b6050c6b393a503664de426793f501b644f4947808900b607ac65a800b00da01ac9f293370572198c05f87c504ae201441092fb280e091c3278683066a08ec36e83a5050210741774cb5899e4fd40a18d67274a06cc94780db227a326c90590db26f200b404391a9008205d401a92fa899f12e40a18d67274a06cc26780432995133e9bc90db1936482c9e58437006e125c65a913d0112016c6bb806d00d64f9499b84770956133a6bbcc9b2416436c0a18d67274a06cc9bc802d010e46a402080ed25f6088414587910f66028a65ac1431ace4e940d98c9b2416019c0168087251e46a40208175196a4bea64dc14326f254140208c9b25f5359ea0393791fc6)))) (q (q (ReplayFast.packedGroup 6 0x5006179956a98ef09c40e182dd19820f9c1178ef522d60a4c083880b280233d24c8d2dd18562d3c4c88cbd07ce08bc3428abd283a185467c8c770b061604205824305e635c46bc8107027e0c3c19f883110492d2e5938b2f96962cbaae5c8df179a23345a892dd0bbe50442188d850362540214dc8110536516aae4c39908614b7696e8d812b8f1dfc6c355a98cea093a96ecc2d2b5210c41cd83f3283a2af42f29451282256fc04d80f90d2a31e46608cfb05ba4b72ae2c4e301ed0a6e34a829aab870fcc55e55c187e22af2adfc3f328b52d464668bcd11be30b45a88abd283a31e436e8683283a1b5c67d8d6b048602f43609333227256f6038824cab77027414b55b9a40a07ac89b55b78b0618525a8c6dd0d060fb41f983f10efa2d4465f82e9289e08dca77804b22f743040e8917aab6b20a418855b38e2a1ddaad8c7891b0156be1f0822f07120c5aad6c11903bd56ae32a823aab532d4c1048d80903f02f4163881f096d55ee1f393a50e461f9c472958ea1f71ddca2d88e18ca243ec35b48cd91c2237c5e688cd15ba0834abd544f85d2513aad3c249074555ee6c083f10bbe504445f8c2d2af656963be8d86aaf71b743bb941d2af635ac36b8c7901b21b0405e82e12239568e141830e91c323845e6559f87da5072466cbcd119a23865a9820515b9233656e88df179a567c1f885df282223343bb957b09a62382466cd8507e2177ca0884d3085e1854309840f0bea162c0b588cd024e144c3a48cfb1b0e33046be871d0e7e483aad0c0bd2ad5567e6c0820d15b956761ad880b05291fc63f882c6ab3701d412652dd87c20bcc1b7822f061e562414d481d8caa08e23d8c40b038620ec3d8883510364b723f8c7f1103956661b58430a89b513418848e3ab1e238c0ed4b298bb62ca2acbc2392b2b196432a877aab2715ac27d559184e20b8414b558f8d3e17543b8558d87fe516aac5c3ff03c55626414880eab0f0ec41418310ab0b03e427c5583891e128aac0c58b2aff17d4309557d8ca254eaabdc6130c2a17d4abcc5130b151ab626986128d4f1ab4353863c91bf237c5e6557787de10ba87ac39b0861237e46f90f51a5555d61fd80b103be043408b808329b62a129fac3fd27e946ee05791baa94f19ac33d51bb8152009a87ac207294e237c59b90f507fa46ea5a5c2f3169555ce329845aa94f2d34a5355718f4e2252a53c20f040e529a87ac7810f162d449fa8b4e9697102c2a985810b062d2c5a485f1027e1cfc26c90f4aadf17743bb556d891e1272a65c3fb299555ae20585f1027e1cfc0fc83412acb20d43f6555b8b021852aa4c65708b1551e338824ea29f04fc083914eaa83177ca08553780e20b5a5a6c3fb16992a6e1168a9aaa4f137c07b552584b64c12a91c249019a0b42a90c5f50c21545644a87a7062d543e3f38894aa03134c30a51bb8f022d425a6c5df25812cde8dd8b37041e2d32a53d4a728a253ae3c08d7e950b02c454252dd867e07ac1614a8583be0abc154811729e5237e54283ef29d6361ca808d8125ba1764218836b07320e6c67d8cc105e610bc1e288df1aea160c30a84d30efa3612a83c5f3017a07e2a80c3ef04122d4c05881df0232045c1f7842f078a0abca7bc2a929e7195411e54eba9d6360410494cd16a553ae1f785dd28b61ddc55e94e508621abc3588cfb18f20e6c6c2868305ca090c9828839049e09349ba862d00ea01c43aa87370b064cdaa72c3ef2839535e26e8548a99b02c4a2854cb8162077aa53c0b11699528e30a949189a61a1257dc5d915f5523e2fa85810c2151d624784b6a8cf048419652178c4a485aa30c71b0e3a32daa07c06701a92a165428adca7eb1774973c6af28b52a160b9820b040a08349738a84a7cb0c84025823ca5d3039407482a900ce4f2a562c3250d792a165428ac50bbe3492973cd8125bb2d4c05888be976751ec25b4b05881e10ba562cac525822a12562c3ef07f62a165828ac50422081c5424ac5958a08145d9528f8bee22e28ddc209040e34926cdc3f328392bd620c92dc8e8319b43a246858e82346c3428dc511c20fbc57a84b9283a537421784011b3a2ca46d9848f17e6366c6e6c0bd1921366e6c28d0f1b9d1a1647083ef085e13a457a868511c20fbc25c84010822104c6ce8dd91b0a36cc5f98c91091e1ddca2d80bd0e2a1a5468794671b9d3466a5a873695eb1a142ee8dd88d0b23841f7874115ea17142ed85df086210bc1b583c50d0a33945ba8d1b1b8a2bee17988df87ca1c8c0838313105a20a43d288df03b61dc404d8695055d1a164708af508620fbca6e85df0bb6182c1cd868515f52bd657a88e107de4b043b6874109725074a6e842f080233946ce8b751b0a346c6d98c9117e6123c05e8d0f1b9e17d459486111b8a1af42c0871d020e04b457e820522c9343e2f9813f08c251f40fc4c4581fe075a61cd52b03ad3046a26831295eb23841f792c129ba10c41cd8af515fa361447083ef29ba1a0c3a08b751a362fcc09c820500fe46d481794fd2a092bd630885f515ea2bee34192e895df0cc41e582aa9537026c15648e1a7ea0fb447085db1112367454d8dd895c3049ca084a9b91c2176c9fa83ed11121ae459487410e92373c6278d1b0d3e1cfc06248e1a7ea0fb4470860b0bbe177457094dd08620e6c34286830d724fe493e8a9b1822) (ReplayFast.packedGroup 6 0x3d6432786410d46126c31e88bd13021c1c3c949898cd60f342de921b000626243278ddb8c7a30ceae88712931316dc22f85bd0aa23bec74d8f0d093614bc61944ed8022004c1e685bd009e3c0c2768ef685df0f441e3897305a616bc2db85c10b7a229c4a3801100260f344c482ef088e57a41318e051bea13b6335864d000618f4a81871285df26246ef828f1bb60efc1e882af128e0f1c4b982d71d2e1b8c01481bf038e07246fc86410d46126c46088c3162e2e043dd948d1046114c045c5d3016e0ad405182ef185e022c20383df040e17cc0fb87eb0fbe20f427681d693130efc1e882af128e0f1c4b982d71d2e1b8c0e381c900860104ae9808501b626246178b17170230d454a86ff040a522476c84a91da5301627a830d18093a5e0e38e3d1c1a0a3c021803f1f1a3a5c24d95e4abd357a402780431bd557a66fc80411df5579e42f88c8abc30d4ca7e497392e6576e0e681c91307035406f4973930625cc70f82572bc125ce4a383bf07a20abc4c195d3008625ccaed8efa92e7010c12b8c37093625caaf2cb1703a23ba2af1c66b04a1260e0e681cb292a251c02083bf07a20abc4c18ddf04be578671082510cd638da4c1c28f1306576e24d8c36930737e412f89739e2e09443358f82929715041b14947877e0f4415795d7128e0efc1e882af03960f1c0e689832ba6252c1698227133e009a4a5d5d3039607344b9894b1fb60aec7958227004e18bc128494b92e607340e480d5039607347978227004e10fc4a555d3abb6574c71d55db85160a3c7834f2fabb60af415c8f2eabb717042db85af0b7a392c15d8e6eabb307340e480d493070efc1e882af1e9e260c7114947877e0f4415789471e9e388caed89839de60a440e581cd1306126caec8f3aabb70efc1e882af2baf072c0e695e0928f575c1df83d1055e072c0e68947051a0a3caf08e1eabab11dc4fb4947abae0efc1e882af2baa072c0e695db128e260c4c480db2bbe578611d82250c4e009a4c1c1cb039a260c4c280269313262424c84951c512626718849b1ef1251e1e881cb078e07340e482d112e6252c0138987128e57844c1494b839226244c2894b2bc302f472b849b1c2d577eaef825704ca37b2aefcef104be37aaaeecf0304ae3c9aaedc1cd0396576621f80270c521162aebc3bf07a20abcaea81cb039a3cacaeb8027044a5762aebc3bf07a20abcaea8f2b2bae576612b8f06abaf189c11d55d58396073411380270c4e575471d95d704763c1aaebc43f1f12189c338828b130a125c7da91011f955756aea828d130a576471b843f051a2614aec8e29092a575c71855d9851a10fc24d84991ef23e0caebc6f70dda264aaeac627087e57541478985093608ec77d55d58476387a4b9c1cb039a25cc4b88026aba70a3470f41f3827607ca444c5e107f22222ae8c3230471573e04e81d8ab9b1b3ca4255cb8ed61a3c2e155b38b9a3112ad6d451008a30aa0b1c15d02c6009aac6c3271a4154ee2e49582a9d71aac352863ca8031c9c395863c82cb105c2fc816503fd4b7631686210e6d4b26a2885e507fe5044022845b08ba1aac3bd52c7882e05440fd520f8bf2054c0fe51df896a1e8c44e51cb8bf2054c0ff514f882e05840fd501b8b7216cc2a54d838bda2f0265dd3b1210611ec9e64c298dea54ea342c477090a41a214dcbcd0d0a082c14d8adc96a3188431586bb0dfd2cde345849291bf13642ad84fa8d0b1a1469548158baa4b24ac7429b8d0a2f3446f8b51166e20541078d8320360a6ca288d710d790a6e614901b19761c541ee809b0f0235fc2f283ff185603e4173822f2b5e0a6c4154c2b8bca30aa80dc3f7023250442f294ea9b07205459b820f1af253aa67cc3dd05be33e26bcc5e51a530ffc3bb4815902a347a651c8292b5d305e0398550902b2cdc60b8ca3102a1a5434f8d291a4b1794ac64d218cb208fa651c3e907c234a46518c5d8bca317240acd250b92305c59b8d791a5217941ff94511856317404d80f91946348425e848f094621bc43a8829102a56cc117829907620c526bcc77f1a490b6625e8d2085ab0b641e282d49ae3046c9724c7587ee56b25a8c685179a31d45a84d6d85ba33e6138829696a31a145a88d2a99eb136441f4cbd8bbe184a5a8c8df179a2d4c2ef8b51119a31dc0e18423185a33046be83dd0be22d2c1ff8c2b03c603e46b18d750b9e1c8426c855909f6222c44a87a706260ecc41f848f1ad52d462698b50992f193c11f4c778bbe509a63ac2071a55317608c8c2a98ab2d446954c2b87fe50425a8c78b1b092d2e3c08d86965f21c43f74991827e483a466c5f50b02183a342cbcd11be23345a892dd13220fc41f983ed0d0a10c41cc836b09a618542c18581036206cc0d586bd01ce03a405b94ef2b9a2cbc65b8cbf1972325c38d813f2396406c13291de965f16042c1822f169e2d2c5974b4f8e3a1c846b94b4ba39645cc0838cf5027e35b2342c3ed07e60fc496e8c2b169e32f46c18389045e1c743428b4b0c2a160c6b886bd020e4b1c8e6918a96970fb465e83f1169e0fcc1cc8cf90c2a160c2c081b1035635c435e914f1af1264646690f52b96237c5e688cd16a24b744c8941d09a62af4218842f0c2a0dac0d881b30802160c2c080e701d202dc04d94ef2b9a315463b8b4a98ab315462e940118e957366068c01184e)) (q (ReplayFast.packedGroup 6 0x395a498ce211c2e12ac15c89a8910718640e681cb292a08941778041004e220c04581c9126238a423b8de8928f241449b820512c924c60e681cb044a010401388ad292a19544a386811f05220e22082ef077e071c1e381c91c5a3dcc24b892712b23b4c0e88205040e3a1c48089d9035a10a23dac2250082009a30ccf1f1c620bbc04f81cb038e16bc2de81cd04ae09747d880011ec20894a4a8041154a10cc0138f791d163ef429184f51262074476c44cb9bf238b2002c477006e132c30c8883000a1ed40514df9895238f26f4c29b1c3530d6443854a85df0bbc0744c058516308a177cc3505de301261acc351c0a027c0e581cd1bf23e6c7028f8308f637a270cc2691ecd37e6a4a8972986b0bbc04586f90c920f441e395db294e0b4a53ac26504d23bda177c08b0dea29d40458c35013e0bbc7024cc380965632177c68904be09941348f271e063d9c11386710caa575c17780130c7930d604583d1077e0aa466186f50caa30d46f4c1c91bbf0a6c7704ddd884a3b826edc6650da1330e04583bf07a20aa432a86f5296d30d60e681cb292a3c0461a94b71c0930d661a847b296e3e6a61ad4b71f0530ce1e883c7039a072406a9481066530161e883c7039a0724a42867705a6260a533c6531851287e2878454931318cc35d48dd811212c446e4981809a1cd2449c689299d027e04f8f4a8f571eac449491983d6299207dc2330551027e71181cb039a03ec04f8027087e110479d8f3f12323d0c4a3c4972ba9246607d88ad0e0e022a04fc0fb115a022c38389471e8e03ec04586491c463d0c04f8f3b092e287a04fc2251de60efc0e383cd0a423a0422d850f1eaa0cc4186809f1231251e07d88ad011619242c68f430aa616dc2d7860d0bfe2942461d53d115b072c0e6955081f7022c07d82358df21a0a07dc08b01f63cec32481c91e860a7479f847704691ece31586ba8e0f19242c6c6f90cf503ee0458649009e010c77980fb1be108d614d8ec481f7096caa58f0e8117251c04580fb1e76013c0218ef31be2096c7a595591e1d03ee0458e231e9e251c1df83d1055e190424d80fb05223bcc0258e81008237c42238029038e16bc2de82350b1a52fc42788550f6e1ebc11c86591eaa148c27a8cc316ae03fc3d9458d88f61c1c7a54235808237c411a858d08f63d2c14e8f3e8b1b012c74080411be200a4a5f884f10aa1edc3d7858d0f670204002809f014116360258e81008237c40c48ec481f7022c7118f4f0936251c1df83d1055e03ec020804b1be216343d98f3904c23d2c54c8f0e8f67163432c95d08b1b3a0422385af0b7a3d5429188c281f7111c0458e231e9e126c4a38029077e0f4415780fb1be201442c68df11de6099c79c4707a9123cfa2c6c49b0c8216340b981b1034a3d1c74f848700ae531ca5f458d89362a5403f8c2281f7071c58b803f1d02027e0e88ec48117251c1df83d1055e022c71d858d1f121c1c70480412ba622b47d0809f1cd6036c7da849708ee308a04fcfa100823c1c3238221007e3a5421b8029038e022402f8ee503a2027c04287b30f76299c3c887f901f608c2456cf010116251c3838e09008222b4783403582ea00d2456c3d1078e095c7958fcb0cd6094445682d6914f0724411c29b1dc91c1e04583bf07a20abc4a3801100263f2c1328f070c9e17041e883c704be09a47958f6b0cd60944177863d0d26233ca8d458d809e010c78384ed84ca3822166c0890145022e27683bf07a20abc4a3808b0e0e163414782cd093607245c081c7162e0efc1e38de9040e10bc60c42cd877e0f441578947011613b438395e9045a037caec82cd2bbd1c1e2c6828f038e010c01f87072bd23a0c76681d1010a299c12b826302ea3c5c7ac8f8324363a8a383c03f00820a3c320849b0e0e39f44118e8b0dde30d4611825708ee39fc74386712b9a0942411ce910f3f1bdc34147078e0e01040e38b170052021454a80ff0202114c42a879f04623c0a383c043008200fc38386652a051c1e0e38b17077e16bc1e685bd0662148c6018107186116366ef8043008200fcae98e370cca540c70c8e1f1c520efc2d783cd0b7a39041988523180913b6276808b104638dc3328e37128e004400983bf07a20abc1e3825f04ca09a47108e1f0e0e0944327858c90475764166825f1c4113b604589471046229c2768e672bb20b3412f8f2689db13b47c1804f12e7099478144ed88f613b2453cf011f35208e411807d2bbe0a3c4a383bf07a20abc0e585af0b7a0734a4a804b0c9e09a445395d10a46097c78b8e7f1e66126c461c4f51861229e12f8f129047022c41181cd03920b3406a482380fa037a2c6c6332a3513b624d858c85df0f342de80031865022e4a3801100260efc1e882af0b8216dc1e385af079a16f4453897305a60bbc13282690e0e022c7848fcf09da3db2383c3cd0b7a387c71b8e2509db193c33580031bb5022e2d785c1128e16dc2de88a707a20f1c4b982d305de099413484ed05ae00a40088013077e0abc14787071302022c24d87c51ee5022e335808b1df63dcc0dfc64f0539022e14781c91702071c58b86e3037e190435188c111861eeca46882308a6022ca428ddc9303071c7818f830096126c7488b1703a23b82383c7071f061904351849b08f622f6460948d297d1c1e32f8439051e1a1c33589891dee) (q (ReplayFast.packedGroup 6 0x13b411d48238cda1b52276c2a52992027a029c0dd013e01ac2768655047a0c8402944ed846a07beaee8f4a80a7037404f806d00d6036c4d4836b0b5e16f432a8433047a148c02981ef046a3a420f7c135038e16dc2de81c90b1615444438ee102ea38dc73381d11231014e1e383d105a2027c0298135038e16dc2de854909da088c0f78e8f1e8e399471a8edd057207440ba8a6883df0c0c0f78e5d1ee63a1c7168089173107be0e481ef1d0639ec177c479053507be29581c702f607bc1778a7289db16f42d7851d0b6e04d42a48f231e363c5c73f81ef8a5613c40bd8aea83db07b40f788aa8117022c00588231f1224a479584ed1cd6019c7048fcb143e2d52276c9291e56229c4118f890116002c1e883bf078e0f3405b84ed1d6601a403b8e091f4212047e58fc7196a1484a8b8e951fbe287c78382b106620c347a782d10572574c5fb4a1f996a0f441df82af174d13b605b89291e56208c7c4808b001613b47da83d1077e0f1c0e48a1f1c1203747a782d1055e3b9415c8ba703d6574c5bc4a1f92523cac12f8f4e9253208c7c495591f95208e0e48823143e382423d8fcb1f4206fc045801b001624a47958b5584b63c1a50fc08b00160f441df806b1f96287c30e82af09da03747da4a1f9e563c1c12b8f4e941b195c50f408b81163f2a4c3c47b08c9022e2768fb501163824a448fa10392027c65a8f8908f6208a045c0dd011524a60e581cd044e01e401344ed930e12e427689291c76039c1e883bf038e073401e82ab016913b67a789871e0e24a471d80d709d9261e45389871c1211fc7d081bf1f95261e4c3806d1f4211dc5064987925238ec023822503960734a4a802708823e2423b8fa09253229c4948e0901363772494c9291cd6026c5fd47b5839607343da4929985e382449484ad09563f6c81e8fa0925330bc704892900da3e844c38a0d9f1213347e54987892e11dc6ad4929985e38240e581c7039a24a47c48497141a2d52494c09b07a2072c1df81c7039a24c4a4a8929141a0ac404e898696ab283c5aa80271dca00fc0e88e949bc701d41a9824c9bbb12147e58f890c9a1164005808a985f01f405b809b09720382611c58108d929c60e381c915122cec584820b14e12a265448bb7040a2b1a544c211040e2a225fdc0670115289e00580d493f352cca5f497d80e20352085c97d013e019c074809f00e2019c08586f912b925f64be83d1078e039437c809f05ae399c06f806900d63b840e48f4b1d5e27e46ee81eb171d27e679382c11f9d276e4d289ab895a12ac7d2495b92b6276c1078a26929b23e4102894c828701e40a149a58b8216dc2d785bd1cc239bc2548e5c92fb1bd4072809f00ce1bd4074495d9e4e097c7a5410b813e002c1e883bf1276378c0388e0502160abc4ae8df08217381404f893b1bc601cc038806f0c9237b46f883d1078e119c70682d30576221c6f38ded1bfa16dc1e383cd0b7a384c1b485510a5e0cf463040098012042a4aec61d2bbd25664578606927702dc06f49178962320248ac29b0c333e0c4ae8f9a8997189c314802685df38a47ac8ecd03a20c84741409f85de027c49884ca813f186404f8225044e5772265c6191c6e132c177809f01160f440e583bf038e07344ac86f501b6399c770897d122e0aa478189a505163a4448a803f004d245e1e881cb038e0f1c0e68655008208f4456802712760b941768917123e0b448d59544934b5774781867104c600d47b390b51d5d25f60e581cd03a23a4401f802708823e6c01f8f83010e07240d7829b12bb11e47e149598c320bbc04f808b12b225f430c8fcf013e0f441e382d71cce0af44ae497d8996036c177495d8c323f3c71b84cb05de027c1e883bf01b6050c1288e671f3622b4258804105523c0c1458bfa92b33f3c7c183d103960f1c2d785bd039a3c9c16982bb2bba097432a8041047a3d9c013843306423f4c2918e9109ea26aa30cc4cb046a022a265c6190996233c07244cb92fa3ec404f82ef0c3225f44fc82271262022c0e581c7039a07246118655008208f445680272a8a11048d5895912ba125c265892d1c35257622081c7039237a4766892d925a257410389dc92b311040e381c9124e25644ec820705da2692611c09f05de18644be89f9044e24c41e883bf055251dc6118c2f1f06125c71b4c23899637a424b8c2308ee3e6a6f4cf7309523e324fcc28113f2301602095d693f338dc1458f02934f19ac4b849a59db2386c7698ee91d9a00162548497000925f630c866b011625c6324868091ab3aec1318ec891071a24a994619813e186444195dd0b8216dc2d785bd29122352498c1cb039a10fc021802691ab3c6c12b8efe8c33220c04f8de9078e0f444d282d112620efc44182a90c320bbc04f808b11aa25c470b8497180a3bc487f8e490cc612ac04482b92acd25c61e383d105a223540e581cd0086009c4be89f9051612ac72448d58396073423b8e17008622b401386371bf254c47978971134e0a2c46a4e179df6395c78b828b09560ae45fd4df9877e0f3423e95731e063f0c287851105163f4c7488331061a25d26f4ce2104ae387a4d4c65300861162498c931134b0efc1e888830552022c04f83c72bb226a41694931877e0f4444182a9011610fc30c809f078e0b4449889a51e5e26a6a8e95dc934b26944d484970956) (ReplayFast.packedGroup 6 0x3806a0b81f68da718843694dfd827a06726fcc24306ea4bf2546caf3027e2a32068c0d1004d344e0878026975f2b04689813b175d37d617c80268fe3165420687f09be317041984ded85a6379c16b4deb880e100c5d74de9808e1872001c0710005379e03895449bbf0bec1eb4ddd8c4a18843a542b185620cc2617c3f5185d343e024845a990300740b64c7fa04648a4638c06b0499311613a83f500a650bc1544c3584660ab2617c2ab06330c641eb4127824e079a602c321055924662f1891897f704e40f84bf7882e0f5a5d6c2790d252e9e3c08d52934b0fdc4d24b99827e2e4e2f881f485630f2c1584b559086204a286c2f70a192b861fb94108d9f09d415546cd8d9a1b3c31e4a998816343a545c8d52ae929d62e3959294e70f84ac34a71897a54ea534c2132b6507ce2f881f294cb0f8c62244db8aea52ba0e2c43d09b502360e2808c943f0f9c4ad482387d6208a228c03b08a1276e034914293570fa4ac749a787f64b024d2c5e315c1201e2208806930f104c88346c989621b8c32f82bd0d0e1b224b9c3f103c50d1632a834492cb013c5d344cf87e6133a4b0c04f25a5257620991ca92b7175cae747cb8bae1f2cae749318bee160c308492da2de2c7c1544919a82207940478114922b174408083eb03ad23560588c74918752ac0fa4033878a0ee41554009811200cc00448ad8be204ec0fa48a782a2105c1b04883a8360a6a411c5d903b10d1602382a5047d0d0e1a283ad06851efe2f784d923be14ca3dac04503ba54fc86d47138caa0a8c11d46d580d203bc0d1816c8187072c0e680c28c371944a9744ed80de0352177c4b118e10b6e10a820f14c9042e1048a6a81870894023802680a7022c015c10b00a6257406185c1013e01e40858053018619542e0809f00160b6c11e832312ba01c403a83d10b6e0f1c2de86d51f363abc733861b00560bbc16b8fcf0aa23f5c15e84ec8c373e6c32a83bf0b5e12c42558fcf1f621a2437a87770d65030e4b98f4a80a7042c0298e0480571a2408583cd0b7a257433882db216a1b541328f9b1cce3abc781843900b219542e0809f1c6e006c005802b0112533c11e832106463a4438980ed10720ad406187bf29fe1e5442d861b130e45bc7c146d582163d2a16dce191e95042e1e383bf085e0b6c2e0810b0d05170602388a685b7192402985b70b7a07bc33582db1be237ac1318df52436379c33e84670df238341778e011c260a746fe85510da90b6e02981ef05b63bcc53a866b2436192433e84670df20bbc14e8f0d00023c2474d85c10b6e16bc2de85511dfe1b5629784a91b550b6e13382651e72119c16d82ef87a20f1c41c953700050b6e7ab8a990e9e3d520f7d5df1e1e3bcc12d8df080a70bbc04182ef00da01ac03388d5078e014c1df84290daa29c40f78e671ece0b6c2588fce83df0bbc03685b700ce1b540f783c707a201ac1688053079a24541b085bd03921be4a5286670aa21ed47508e531e263d7448b8f6c8f6b16dc48a82ef00da16f40f786f9294a199c2a888d503920a6c1e38053077e10a40338a7100d61ed4725825d1c9d1b5646a83c700a60efc2148a710d1207bc37a88d5078e0724177806707a201ac168806d122a16dc2de86d5104619942a8829b05de019c73380531ece1ed6177806d00d6245446a81c905b61ed423081eb02fe2a2a0f7c3c705de019c1e8806b05a201b400588d500a60efc2148a7101ca229c0f788ad1106276a456cf1f1ec209747a148a78caa0a9411d42ef813e00f4043809f007a132c45688a711aa0f1c02983bf0852072c2db85af039a072448c8027044e07bc06e867f05de1bcc309948912b6230c4d289ab09623ee248cc09f11aa0f1c02983bf0852071c0e4844101ba0a6c461891908c224b248cc1c70b5e246449888cd126724cc103820f126d24ce48f820913cd24c6499820713c524662d781c9123223344b048c380a6230c7ae491591aa072c0e68069013e00f4453896503de089c4988027088211cc0e481a912292596034809f007a132c45686809233071c0e48951122208544b248d592323afc03580531d8a027c45388d49233014c764825d1d89230e2e085b70b5e16f479f809f04c6229c77f47b59d3a097474f42db9e36097479f40538b6e16f40e480530366069c50f82db044e000c498854b134e51a430c8dde85b7014c0d381b30b6e16f416d87b50c9230d4a8947b5943e0b6c22087b503dd0b6e50f82db05df035c04f42db943e014c5348649034e16dc2de81b30a920f441e383cd0392221c1b48085115a230ca5286f305a20b6c48c8ebf1e363c8c1778f1694d3014c77081b303920a6c4d48618943f020c02948538962214a48cc9191cba3eac7d28f9705820cf42968c60923316dc2e085af0b7a072448c8fe51dd239bc19e852f03d62eb248cc1c9122e399473a852b067a345248bc2c1096255845c942db8b6e0f441e382db0b7a15247568e451d3a3aa475a8eb90a520b0448b405387a20f1c2d785bd00a62464033806b00da01a41688e9d1d3e3914754825705723abc74d8467154a10cc75a84cd1cf23adc29184b11d4624a627a8c7e9233027c455c03d010d229e1528c0480a7014c005803d013d132e0e581cd0995014e0298135077e0f1c1e6808700d607bc324888706d210bc1d244ed8a5e3202029c0530caa))))) (q (q (q (ReplayFast.packedGroup 6 0x1146894a83816a03a216dc3f515dd042e16d810b05b62a0c1098b0285b7085c16d410b841a042aabac65308a9343e3298d0eaae70f0c1dc8330aacf00fc6898086974b0be41984b83871e2e0a5bccb791749014608e8050a587027c2e1431f8af20c7a575c12503e90c7e2af856b15d50c6618f8318a5434a84961825904ce4142961d31104b641ba950d2c3254209848205565a5da423412d932a85630fd4024804d05615586982905f04c24cfaaa8c55f0ad6350aa9fc2f9021e03daa9dc64f110d54de03780711d0154ce8b78323014937d6a1f8df507ad54c603680e6a4670af415c9232a65b0af415c932caa5f0b049b455298c5a18843984ba5971e0b745be4b8386fa2e925bfcb7f0ade2e0aa92c5cb0b92171c6c84ef78b5203da5bcc2e305ce2de2709cef71c2554762f485309903005464048158d3e0fa440a551b8bc6269aa8bc017001604c20f8c40d038607c20fcc5f1027e07e2a86c6390c4e1cdaa7ec40717dd256e04e869b12b5530609d8567081a5302864d0c903a2461a162c2dd05893bce04e8ef2a9db35e4abe8d24858b09c416254c9820e3d747b54fd78e423f5aa63c5670276530678188ac90632be415fcbef040a2dc20f8d41510620d6c0f882bf067d36fea7791cd03bd2ebe0f18736951b2a345d74cdf8cb21cca669ccd31b7e337a669c71d19a52fa62f181e4951b2fa454654b78166045c0ef54b395ae08f432a8774a95f4bc440e87729eb3102c7ac54ab8bc2516a9bcc3e30ba64de2a52c24d18e201d40da54958382070c587424182720902a40c827061d334e38d8cd2a8ef4bc440e8774a8d3026ca285431845e484aa17c3db0625304660890fea85719cca605429912e14ca969c4d9089213da960c10311bd482e3108fcea3bf102c68b51c584e20f843cd514387e2537287fc3e50ee143ae316950ca1b7209c18950bd801a00740974fe98dae19e2182c80d0f360c1414a4fe587fa0f5a7efc6891fb719543594fd787c63f2c7b54f3386e20d026dfc7211b7d37f62b38dfc904b0f8c0e08825105a0d6c3d2859714c92b361f180ff1eba299239acb41159a3ccc07f91af22ae53f439a4fd385e60c4273ec71d1cf91b4631886370da13f3e31186da9f97041c7aa4fc785fa0d8a7e1c4031a2d3ef609d819c907756d441d4fb98e923cec9a1470b8e161d1a38fc7190e3e187a7dac1071f631c841894fab8cd218f27bcc7151ef1385e0b283a292b7564470b895a8483102c4189415067e07c412080b705a13bfe77f87e09ccf0ef421448a781fa04143ce43b785060eda0a8d2c702a2399c4534fa585523e0e32a8f829f4309241684f9b85fa0f5a7cbc2ab1f1b011c7c4c64f04793e0e020823c9ef308b41884f73904e0c427b6c66b1bcd3dae1f185d3020e075a7b3c03f02512e662058b989ec318843994bc7809e2f1a7aec7e110520c3a7acc13f0be20d04ab281f49eaf3d5c64e838119dd3d5e1b7837519593d56a2983129cfb17641f58e7d10453d3e15782ab1e8f011c56b4f43808e01141944f3f9a2e3cee39f8dca9e7354ac50f4f33977a2b3409c8cee9e5f002c0954f2ba9623c5a725c3f90e5a17843bd4e099c123caa6b7cf1700820ca2576c4151fd12b6656c857b0ae635ba56ccaed0ade2b62704ce091c953cae7048cee9e4f38443b78e0a9e47193c325832e97d304f409c8be89e3f4d04953829121793c6eab2833e9e2f0ca477b823a9e271daca94416182c2056c0134f0f9e1a01d41684ddf8ed2377a786c2d705a219c4aa24ba7974e375a784c5731b6d1c5e38b87929e0f0dfc39f939a9e071fb477fc7d903393bee77b90f906513bde1948659065916862d084f69de70fa414b94ed0ee12fde17b8bf68fe309c43f84e8381f230aa2adc5f10ab63a0a778c5d50d2e1dc2774c5951b5d3b9601f812a9dbb385c14b4ed98bf2080a769c413288138a67148d529d9b174c080857309fd3b2633987469d8b102468b47f18d821fc229ac73f09b2156409f85349d7f385c1494e7d8fce39f2733ce6706c53aee2d3851c9d7316ec2d6851c91871cfc26c85f111853ade90581a09d5b174c7564eb598560c946bc4eb3a562549482f4eaf8ba60f7c756c10103ad3a8e033806b05a10c761e5831d05553a861c78393159930be3b383f5185e0aac2d783230ef53a7e33685509d3b040446f4e9b88b614f402482a89d2f18bc31a86d09c930fd41198e489d2b20c419f4ac186fa0e4c5604e9187ea1cac35887749d1f09a412f93109d1709748244e7f9cfe1fb2743c3eb28513a0e26c88c29d030bdc1b04e7f8fb2067a73ec8e50ee139ee0ff806f283539e61fa81230166077a73ad22921d60b049224e6f80d2059a735c3cb0551399e33a807104a1399627385c29cc339841338261242139868108259203d3976a8788de9caf1b046d74e5390621f72727c06902d9392e1bf8acc9c9300f41544e4585ae0b443388e4180d6551271ec321055138ee2ad9430824f178c0934e37ab52471412680750a99322e3c08c8a9c6b09d41fc86af0ef60c8c1554e3182420cba716c6650c7938a63c58dd49c4b16a42a44e2380ce01bc0db4e21835607fa70fc22b1be90ace0a782b28fd31fa43b84e1b8292549a069c1cb05f250aa068c0d301a1386667c8e1790221f8a709c731065938360898123004d38261c883791581) (ReplayFast.packedGroup 6 0x3d4c3278e2c965b0f242da82030ed61da41e785bb044a3b8c327863d0cce19941b48551122e3bb253fc3c907a60b441e485b504062e5253ec5ad078207941e483d305a216d41018e5f1e3a3aac7178f411dae0ae40f58b0114fe07440bf8e891ebe2a947cf45bf81060022196c32d1c9a097472a432d865a3c5479b8f310a5e0cec15e8c60865b245c12e8f6e801301041ea83d30782021c004843f0c4e18bc11d823d11aa16fc06e82af065a16347e28f9f08f23e1a196c087079210fc31785bf2882036c06e83c1079e54143ff81b3065a540c2da83c928363a4c7b48ee31d6238e47348f4d084207ac0e88b028b7f0f041e78f7f065a540c7cf80eb9f0e11dc7d940098082021c1e985bf07820f3c00480eb165a3e6453e8bc6965b16fc1e98041001203ac00e808707aa0f041e782251efe1ffc0d98b2d23763bec11b4b2d8082021c1ea85bf07a600240758f7f03661ffca8283c901320324b1d95a91d023c9459684771e3a3d7c12e8f40965b0f041e484290b5a50447158ed11e323cf47428f5b1d4e074420f833716593c967a28f6304ba3c82075c0dd01b60262004c041010e05cc1ea83d307820f241e785bb044a009c075942b1f32037406d963b0606559c07b81a7029635bc78682af294a26a40048f491eca097479240099f5e3c747178e5f1eee3a24111805d086e13c40044faf88f23c6479e825d1eb53e661ea916f1eff3dfcb1e8f9908ee3ebab1ec48308f23e527bfcf771ef611f47bf563b87a60f0411b823d0caa0abaa15d5050ffe03da53ed5090659252e794865b84be3d321ead63312963e1c2da8441044a16b43b585bf07aa196ca158fd9178e29f47e2963b0ea23f52b1dc32318b71d5c7b44a7dac66252c7c3865b044a16d422085ad0ed616fc1ea942b0a7a143c7ea874f1fb10cb63ff81b30659252eb19894b1c0e01b453e96331296381c0368041010e11043b585bf0ed20f542da83c90b5a0f3c11295ef285618f411e8f291fb219bcb1c8fb309063f14a8281b31d620d8c7b4833b18b558e61118303010e05cc21b83d30b7e0f3c2dd80db01ba39a471c809900ba009cab380eb01ee3a4c004950509e23f12b19c2250c9e3eaa4a5c4871f8a252cb198fd92c6258de3a78fd4929711bc7b483c9079e252c1308f28929713cc4a587bcac37586c77155ef8ed61da422095eeac6b19d43a256338ed258ca764c7691d9158ce33985410e8958c63b487670646337a7d5c76b0ed211047d5562f893652fa5a0c33d0a5e2d02b16ce151f5a11ec7c94def9bde3c7423d8f1896830aec63048c78216231c587cb0f041608145a04b0f977a08445874c5b9e9a3ca41e983c905a63f4415d8c5a98bf12b462f4c5b9e9a3da41e083c908523b8c20f8c5aac5719cc19956298caa1c12b13c6210e8927e67cf8f8708f6381a268c4950c8227e4268562587e61ddab11c60b0a6d588632b9418ac3f0fc40ef561d82023bfc75647f1817a1fc2b0dc1ff053519162fb841303fd08c609c94ad06e23c0a01cc0390c8a08c27a3c3231e8d113e034803f089d58660768008a9ab198ca6a48bd893600dc45e86a2abcf579c3645617a71211e49bf561580024e4c8c1c30d230548ae90a922b04b640926c7d05708f241625f4c3f117d130f661e869f1b1d584e2fa94d6ac2301ac1284f2f802e3cba61cc5d907d630e2b07c1d52c1b21f4303560b87e61dd2b04c5c70bd2237c4018606a833176c2be9418ac0f3a1ca9581f4a8cf0bdc1cb9466ac0b19a42365603817a2ecab00c3e303ad57fe03895e2a1bb093c126862121b914d62f885349867440c61955f5841657d20fcc40b03f153861f894e09c37044470d49318bb624c2a97c3ef29b929a61f18a68a65b0f440298695077e0aba0f6c1c303d943ee2ee90fa950b0fec54248b7886e22da3e5c3e70f954c9612b93249d1f40fc7475303a606244410988f2a607082410688eea2334c0c887913505764462981d32d2a5e4c0aafec3e703b124ce2fe8932abf70ee41b14a31802a002c05a455d8aba15a45184219821e0862986d05b04b64c02499c93312a208544884e8b9d164c3412f90669d1709a474552ffa0ae4bfc1309338abf317b42f48becabef4d1c82d847b26a957d620388acabe7106c1eb55f180ee11d2af7c6770c7957b62bc857515b9151e42b8546abd74d2c23d9358abd34e0423d938a809f013c22b55e5ab9a4232ac9d5932119577e1fc877aabbb126c85255db81e604aa826c25704ca4132adac2252b6957662f2877aaba7574c7a655d787da5362093c3f7024d2fde0e48bf6abab1abc72555d39c0e09a47b455d19c1a5042ab0ce652ac1573e1ef81d8ab9b4eec23d93d6ab6b08a415555b38b92171c697421989c60862ad4d5bd11762012197d16f08aa1e5c32b832e8a9f19442a786baab27097c9954b57827a1cfc90142b18b9a17242e38b56809f013c158431d87ea0c72ac8c3e705ce1f2a94fc3f928021dea827c3c503fd3a3e957930304b64172732ce8f20a2097483742f985f239924c4c625131139961e782fb1cc940fe94f904f04ae40fa94fc26504be4a7aac7c51d0a3e1cbc22c5533864254caac6c09d1029561e22c80110c79348e2ba8d22aa6745bca99557d8caa442a10cc2f904311ece31087b2aa670c8c2915407864254ca285c50b280d344e3e984f695df)) (q (ReplayFast.packedGroup 6 0x3d02196d6331e9a097ca858f2885df00242da83c9207a036c4418eec828f00242da83c9028d091e00182471f4608d47cf4247844a1104b198f871f9a1954af78f4d1e52097c703804100da58e411e414781b6220c76340eb80063e54b198fb2800703ac1238fb3048e03ac3278f45000658c47b1825d2a963c82001c0eb048e0024327832d08ca3eec7a285c11c6623747318fbf028e0bbc001874f1f81051e12380eb1f7e193c19684651f763d140a3800907a60f242d685bb1e420b4c15d825d1ec62a94746852309ea31ca196c64f048e051c07580090ed60f4c3b483c90b5a16ec1128fb708c63eec32f8687079e18f4333866b1f823c841968e331e8a0b4c15d825f04ba380c7b180d708662a947318fbf1d1a148c2588928865b088c3208439065a212ca5e87930e7a53521e7c0130c3a091c0758fb708c63eec343865f028e190421c800907a60f042d687670b760abc32d8f63154a3d1c74685231f7e13d42288a3d11d60f3a32dcf4500360f4c1e4826904ba380c79080d705ae578a231c24701d63edc327876b07a61da41e083c9044a199431e80130c3a3d1415784631ec610ac21089f288c7091c0a380eb0b5a1d9c2dd8aa51e8e3a342918fbf09ea0f563b78a3c848f051c3b58769044a0f54123864f0cca18f4009861d08ca0f4c1e082af08c6125451144639ea2118c4678f2d04be035c705446388c639b2232c76b0ece1bcc3594247828e091c24a84971f9a170471c4463895628ba123c009048e118c7e686611e99091e07587050caa0f542328f290cb63ca47a68e07001209747b4843327ca3f54b1b8e93048e3f62232c7691446224a1eac14700120f542328fdd0b8238fc331c4971ac5119633183d5028e119470780310dba002426886051dd911960a384950d2a198c1ea80eb0dfe00241e983c1227a356c25584651ce5198e1ea81470012118c7ee84951ea619863778d5e88cb035c15744638ed61d9c7ed43d5895200246b5414781d600243b587671ef63e1c32781471f161acc3798f8f095235aa0a3cf8701d63dec3b581470dba1b846ed8f8e828f03ac7bd86611f1e12a43308f8f0cbe03ac0a38f7b0012356c1ea8499119238ac42f846500b2118a330c1470d2a3e1c327876b07a61da41e082250cca18f4009823b055e233c78c8f3d04be118e06b8dfa87ab3e1c32782251e7a0f5432e86650cd63e3c78c86872a710f563b5876907a9051e7c3864f01d63dec00482251cb612ac231885b028e3cf2231c05f0ed21194231865d0cc2149c3a28f92828f12ac3b58769028e1b247c7866507ab28bc31e432d806e58ba177c75d1ec503ae0758f87065a154c00485ad0ece16ec177851b1faa2d3c3af84ef0ea232dc7b48fd90642091c749432d81d60cb44298fc4865b03acb188fd507aa03ac7ec8a7f2c6203ac0048247065a3a4a123cf870c862d0479480650cc6088c21c85ad0ece16ec07c84f508a2148c42586d9297a2cb4a6a92bf0cda149c7e88749066a091c36187171b8d2d063b4867506aa1d1a596c7690e8a1d1c293835529aa3ca2196c0eb27ca0c840d891cd0caa0e8c1aa832d1296381a53fc0eb1f8929f6007800b06a605b2177c65905dd27e645e8e3890a700242da83c92ba63594b0d43d581d658dcb188c5a879f1c5c42542ef8ed21d9c84c83d481d7193c1e780eb05de036453e866b10a63d4c12f8f3090a70f4c177864f079e0f2406c8a7d0cd60b4c075800913f229fc37c88531ad61b046c24a7f85de0f2400480eb01b229f433583d30c9e0f3c16989f901b20f4c1e082af0ece214c6c38d63185a0b7434f8f5093f327e47634a7d8c9e1dac1e987690782089431e858d00260abc11d49f9abfe097c76148538536033c63c42ef8b6a193c1e783c90012220c1e982d71dda391c76382bd05dd03ae11a85bf01d6382a2dfd13d065b0f4c1e0832c81d703ac34143d59d721cc2075cdfb0c82193c00486f71be6383c45e8de11f1a03ac4438e1481d737ec2d687670b76214c55283230a4637947088f2709ea371a004c3d5001203ac327916f110e58b42df874f1c2258c4429c7571bed16fe004916f10a603ac1ea864f110e58b423d85bf0e9e3e422dfd16f10a658c42df4853801245bc1ea80eb0c9e1dac3b48767044a37fc7bb84851f2a214c335863d2a0616345318fa90ede3e8a429c00922de0f546ff8def04be3d022dfc47b1e7a09a47ad43cf8cca4402075c00907aa45bc4fc400987aa01040048f8901d63e7a196c0dd055d03ae0048bc700823e2407580dd2c750026004806707aa16fc034806b00361dac1e9876907920f3c11282d1065a3e5472f8f1d1d563d047cf82b90c9e221c31e83691f5a199419e8c5f1f4d0cb6004808307aa16fc8b78f7f00d201ac033801b0ed61da42da85ad0b760894075864f0c7a214ca99832c90a7188444394b8865b18841e483d305a216d410183cf0b760d8479284771f0e3a9c79e88870cca154419645bf87aa0024033806b00d216fc06e83d300360f044298eb1227a08d4157485394fa0f242da82030ed61da42dd822514fe3ca47268ec30c9e18f433386650aa23cdc4298f3094ff29f41e483d305a21dac3b485b5079e16ec1128a7f1cd23944327863d0cce19941b485511cee2d047394a7f94fa0f241e982d10ed61da41128b2d03d629fc15c82c11e9a) (q (ReplayFast.packedGroup 6 0x3016081823090fb181c43e8a68824b049430349f7898227da5e5c0ff033928962f6813906fe52b43f694150fb222bc0ce8607020223a425e8a24924f17342e48926978f35e43138639185610c4aa9855c9683000c5e54985a99a2612596c5d315431c84a194a7f87fa1abc3ba4a4387fa4b9a51ec22f05ce4a9a51acf6b142b543c27d4a07abd241ba501d51b025e077a4fccc051789279e25f958293c7112492c49e18bc2277635795be8d9f1abc36749858d6e34924a8c3ff03cd24de1ca8aa0923f425c9e4847b27c5148e19e938e888b10fc222872d0bc2148a482c47b205d23ee17983730e7e3d62477d2b72546097c82142178ece071c2f2943681d703ac47d952f11de085c49b48f38c32254410888f291f703ac47d8905042254bc4f348fb842a084ca9788fa842f085c48f48e9942a040448048dd866206c419548c99cc248aa441c2130202583a429c78114c5186630c88fb040a247a30cc20b040e23ba221c5dd0ece110c22286188fef1fdc5314619839218623fbc77d14b91f3e3e78a190d3e264a3e7c6970d3226123e4c257265519fe2fa85488abb01945054435878a515a084c01b0026021a032c01b0026214c043867f086a01942ae843080cb19fc032810908f210d44298627002610fc92e80db01ba10c49a59123219a069c0d6839b23d2464411e8035259d1e4620990de8cff19fc03287910cfe01943e485db0ade27823e4c67f021218442fa87f713c51d869ad92ab052242fa084c883087e11049d3844102121d849c5410980ca10d4429844102124d623c8c57513cd0426220926901b6037408491268ec31d84032443580ca110444188dd08f2120c9e641098882433c04480370c4e10d400d8013010e1f3c01691f3232e042402d80ed03a200d43e492d70f2208f463a88e88cff0194220843f119219fc2ae894708f224a44a5c421084648ea4a3c9470846109499c4947a492108491c467f9296251a2aec853003600b400987cf00ca18bc3138441087e19fca81888709a602942a6855c929711e42209359084a49a24a3c43f2696109492e49338bbe1842494d33b084a492a464c0651192110423c8483279a24a49c4842324c92326220843f00ca237446489298026006c42980650c5e189c220843f0f9e00b4a8188870a9a029430a855c91932324210934508fa4d1a46ec441087e4e9c23e93b09193110421f961708fa4df230cc5f70b85051e20c91ca81d74c0c4a340658c5e189c340843f2776214c009801b087e237446480db01ba03ac00186270c5e110430c8bcb028e021c11e830302e610d499590d52266088c032825d272e069c219832123fe4ff48cf84f52c3123ae99b81a3233d237622093d681d718bc313844101d61a049eb40eb81d6051e441936481d718bc313868110a6004c00d843f1192036c06e80870c5e4bb486a927d04ae098c99593972a8a09440d392c707320ad40758933028d23269f484772775214e21f844110a6216c441c6270c5e1a0242fd34908f64d5a42dd5cd0902121c9d348538c5e189c42d868110a5216e31786270d024232429c441087e212e83d847920e520be3e18a548fef11844ee47c38efe298a2aec55d1486155c51a47aba4b6499c23d902c8f271064a0d473d888210fc92e847724d11c5e080915e8e1318bc313867a8dff09d41f782aa8db31f8444784f88d93126492f46a19d164bfa343ca070efe280a1a6c4f508a50d1e1a683468cc71a2434682d68cc3188431586b68cbf01ac016465b89ba3aeca6b461d80ae1eaa307c3f1283916fe2fb861088cb57ac82f44638e5a519a177c2ef24f90f562b1856f17c10f4e1e991b10a5a49c21e9c52b0a5246e21e7c51d2a92147a196d1fb03d644ba177d27508fa49a2130c5db0c1d086e9c8826326bd051e0b99133011249f499b91ff00b602fc3e187f7043608740e8841f233e06b49cb40eb80d644cc0a38087007e03ac1dc81de828f435493e936518ea02140a38a85046e4bb41319397005a069c8cf803523fd051e1de827503be36fc0d692ed04c64e5a075c06b21aa44cc93e9365008200fc976919f03be098c01a83bd272e47fc1a98f0c80131774b124003a2de000ca858147000658cc4a5400380063e7c0a380031eee00c40758009044a193c1968fa30c821254a5f884f105e098414082ef079e3e9a177c6e10d4109860018f7701d60cb47d18495028e00c40048641297e212c32784370ed61da411291bf0c3a004c31e866b08c63c747d4826106463d7a0a3c0eb000600241e983c1044a051c32796331eee37fc89e832d1f460abc24a83cf1f4e356c06b82ee879f1dac3b48665144618f2196c0032c663ddc07580090b82198c7174147828e000c7cf42ef895a397a0a3c147088203ac004876b07a61da41e482251f9a3e1c2e086551c7257bc31e8f4d092e3ca43378fd105a60aec63741478012051c7e885b50792440c4418ee2848f06cc043414781d61b8434a8f87092a1afc07584b900121bfc6af40eb8006002407582470d2a0cb41e78f9f1f0e381c320814701ba27e417743cfac6616fc6ff432d81d6091c00180090ed61da42d687670b7608941968f771f3e10dc320864f079e2a94b188e890a463ea422884f51096118c1ea863c88c7197433286670cd63e9c7d68f1d0d0e1c241118792879f000c7af800304d2) (ReplayFast.packedGroup 6 0x251600994da924f004ca6744a78026129a099c013026518f6009863c804f004c0134923a90a18763158492806300c423d861c92371dbc27a8d90922f245c8148479204d245e243848124ad24064799500910b004c44d8043110923f6021845691eb22ec1b1824c91d34bec2a448e391c623a46018697180d23a634f8699198d238e6648c090d36338a46ec03f00d203bc0b692e1025d214e03587fe905f19ac72047f784ae3ca23e1cdab19121b046e7473d969e518465f473181e650e41dc94108c5f13742be851a83ab04040ea41cd8026105413a82f711a2034c0e6932d1e86009ca9b8fa08c330fac04e88e28abb004c05694248887110c8d7902502ee455a221d1451ff605d480844418026195444940c38026030c04f443f801e53ea1a4c78d1a6d04260de8349036d0086920902f04be48c200dc397152d004e3988441021215742c1801b0c5e004c21f80211482282c30c878b128a29749fa80b5133e288c224809d2145006e398855d0c3218bc00d8a5714aa25144298207088625ba37dc0cf258d18be00d89f28c4f223c4374619821231dc2ef858308825434694421788322ad2084ca0b0df629542ae862f0c4e042433d82171dc61cf4770860b0c1250da10bc6fb14aa157400d87c30886186410b8609105d1f0e08487f68df7006c52b410980361bec08484d30aba004c01087c30bea162c22093f511e62a0a3e1c4d30f86184a417c55d0036177422186130c3217d461595791af11f0e2ee84408e63006c37dca5714a9110600d8e1480cb02dc032401b80361102343c411289518e688f930b05824dea032d2331ce9006e032801b105e43d44db444581620aa2075c40f2aed01963988a550f86006c3988a55178e1abcadf8927136e17848d58c612a5e03ac49188fd11ba255451289c8803718e437d84b90e62295420e89d91c06245c00d868700ca154c30388b10fbe264200dc993122e1cc452a86fb1c0610744ec8639003612e4474860711621f7c22288f512fe21f44bb888918c123a63988a550df6380c20e89d90c72006c25c855311ba019444489b4888b0f9c50f81d7120203e447480ff088a246a4c9c6391289245e3988a550c72006c981841328ae20ba220c7310882295246ec55300ca27f231ccbc7105d18d6aaa863504c6095c9884635a67e0964982401b8e62295400d84418f122972012c2e91d65006e313862f0d0200944ae89990c6a18bc31384410036004c31c80212b9210c437e87470d762f1c6cd80b501aa037c3e7c1b3034e1532012c73114aa1f3c3e1862f0c721d141f98d9b157a10c4a6e8df303660094032829a8f9f006c0098021105e0fcc5e38d9b29ba02d44c1470987da382c46e46fb8e6229544fb862f0c4e1a0431a86270df6245c35b46fba7da1bec34a89990e021c2237dc69513321bec4cc93ef087e4ec49af87cf0d2a189c00986e3143228144c98449051a28dc0008e4b047d26464a28a23143e267a417c731105d22f632088bc922f266438147318aba006c01087310c16245ca72952f01aa10c407381b3145d245e39885dd0c4e26642ae860b0c6a1aec38087f68e6318bc313868113aa17d45248df30c5e18e43a2891713221cc400484430aba006c009829b14c6021c87a85832a19298e21f8d5f1bb611fc23b907294932874398491793aa17d43988443122e28762079456922f18bc31c87451be6366c012c025003605c43179473004203544cc8441237249c494890f3122e48d24eac61313231cc426786950ece15743048053286d1cc63fb84d30c2617d4ab4855d0c5e189c012801b0c7228742c187450e6257240b88df314c625bc5248a4113aa1c6c4c84a1d945e26643fb95690c6a189c00d802101aa539450e4a2f8036004c04380e6943b1aec38049ed8002413498649998c6a18bc517899913da1db470a49ed943a27b2715c5f7082e07fa50ece2b143a295451785df0aba085c1ff85f5282255e43bb4e2b943a29542ae8583145e31dca868d791c2927b642989ec9c2b214c4f94a2f9c5628ba708c3c1085d28be51786350c5e38547084e2d84ca095c8284e119c2218d431386bb1d2e18bc31386810e0938ae50e8a5509a63a5a70ad4e50db5384651786350c5e0fcca0e86da945f27cc5178e111c2a186414d8a1d14aa3a5c2698441087e38ac21295f69c5715740d989fe9c2b287452a86350c5e2bd436d4a2f9446282c25d8a2e9c23287452a8e9709a618bc31380130042214c9fa80b501ca1a0411d88cf2975383e210925298b74a5c953825f206d283e24b90d693ff108c212933c93fb27fc2b688fc93b3316c4938bc713b127de4fb8a0f098a27f24fbc4bd13ed382e1e194409c0717ac5174dff87da537250eca1d14ad220e2b6888294af1e344f94a1d8c6a18bc36d8d9b0f85266630786da8f27033c3c94911892e125485547cf8f9e295c4cc869b143923ce6bc85131855186630c88f3122137ee2c08abd0e9137de92c95dd24ed37ce4ea873f1491256e1f3895a9bdf0fc42144de58b9a21f239ec73d24e93786b068f6a9bb7110421f8cba9abf11049f14d5b9d5a040475b4c73897a29c430388b590e222d2637c09b14e131862c78064936f0ff453f86af295654324dac8fd124626d42bc887d842621f248dc9b712ee287c48d49d98b92276262fc1250b29316e2e585c91439)))) (q (q (ReplayFast.packedGroup 6 0x1b4631b86290d6656d2032c0651cea43c415d90e88c7718ec478890f041623b231dc94d123900c611382250057316c12b8265208d008e55a8a5913aa294401189ef0e2e25aa011c02b0bba1d9c31b86310c52004400c8023003e1b4431d85f51652184c308845b092638e42c085370a7e19ec29c89850256021c72f86e72346424c944940b240e4f149ef8189006100ae2ee83bf0056516a31dc63b0c621d1436889d503d21d9c00c801f13de28ac52283f31b3650fc06a89af081e1b0405e89d10e7e44fa4c2c6370c522612701c6951a492ebe1b682f3285d2e4e35795b48d9f0ff43674ab58f122962524c3ff149235e2525c32507412926314863b18ee2eba51cc38f2b21284637a82d48e2f07243b3871693ab1e2c52c49c587be175c0eb46b587de089c34384112b6a396c23386b493831604a8049bfa82a2e4a478c211040e23c24ddc5f703fd26e63c08a5e92eb095c99a49679c1a42ac705909d051a427a4a8c5ed295924f616f8426918704fc461493987be1f2c21388470fbe3abc508491385be1f2a484c13911ed241e2b38ab491ef15ccb0e47f785820af498043398bca2542115c8f70fee08ac208840f082618c400c80230c761d1c4cd896b135e0b7419c90f502cd0ce611383390736242c1218139239d0ce6483890906724752484c33d14924bf2483d3431492478247bc22b081e27423fbc22b0822103c4e2899b13a226bc113822505ba090c11792948e971b6c38046b59e9a089c11287f71e0908ae708801104520064115801f0d6a0fcc7178a3907ad1ad6314863b0d6a1d2c218899b14960fb41f889bf0e6626ec3188629044a23dc48480dd0d021a543828907234a387c07f8913127123de4dd88f713721dbc11289c1127a25d407f85db1c0608144b389870bee036c30949bf8e9610c452583f107da26ec4cd86b50c6e18c4314863b03661ccc4df89b913aa02924dfc6290c761ccc34a8631044a242406e86810e0a39cc34c8e61137d39ce4e08e61845e3a22525c01104520064115801f07ae071c51cc0b5013d26ee0088023035a04a24bac225138224f452580ff0426380a484c90905220a3c95b4909a1720a34862474b8d6a10bc21883f107da26ec7308909073225d431886290c7608943b78e7313821c843a7830d147215fc340874b25f124263b789c1127a03fc4844e618022008c4ba8e61025206c4739c227044a1dbc4e0875b045e40fc9574e61844e08943b789c1045e45ac8b4825f1fed380e8aa828d22a126e6701871d13711ad6029943f0d6a0fb44e289bb0e3a297a72ac6811d6526ee314863b0e66089c11288ef91de3954984825b20c9265606782d08d6b18c431486810d69263611791728d6b014ca1f83ed1cc210c473989bb132a18a431d87330e3a004400c808703661ad4a5193fd0c0626324ddce85036618a431d8733044a08bc74486b5294626ec30192ec8d6b18dc31486dd0d6a39da744c22525ed3a160088019010d39de113822525e64cc412b936e9ce70fb44e24e6da58a4d0414590ca9cd3316c731d05504b64bf2730c6310c52089c11286812975397e11382251d65396e114822b07de56d401583d6937726ec38e8a4a8e2f104c72d456d8ada1c5a72dc3f3287d3956132825720a539460c58ff282df05bc0c6819703323fea0b7c16f20da062c801416f82de06248c24e4d9c9a39440be818922913946726900302ea404a726c18d032e06047f94917a332464c23b919c8f57245c3d54e47a05e48c412d921e922724f434c89129c7f1c541894e398c6e007c30492da956b17c409d8ab49c6738cc71c9195090a463271cc47b08fe463a719cfff1ffa11dc8004c9b838617cc2478c9a9c5f071c3b383ff287d387e4e08699137d25d64ba871d132923de47b871d121138562f685f31b5d241e48386991211383670592210516490a705c291051e484a701c9c10e4228e24dcc71b137137d61798f329be712fca3a46018e5a18026edc2d711260b426c8ceff1d0d357e20994569a5304fc1b9873f08165082461c5591185318600a800b18c1338e23093da94bb29743ee4cc98832033c0fd4cc78ade11242e784fe997f173c22484a498c317dc15980cb03f9302675a843098070fc42ef91a918065042603d41b1cf62462601c6451482261a46fc8df14aa22b2401c55509b2181c40184fa978f51a4538444184ea11025a7c27528d61106168943d08820aa24c0c5730722587228dc51f1302146a577c5f7220e004c0ff4aeb8bba184255ac20b080e2a2e78181f4942b28540eb4a6387f21dda52ed4150b29295eb018594946b174c0838a348ab704ec2ad4a55911e1fb2151c29f05460f5a524c33b066e4c2a19cd1e10672473a520c08f008a004a51bd41b145f0ee40f24a258bba17dc1ff9411235256b488381ff011e004a511c66d28b61a240994a19874e48da505c073290d1c5e1098716919717d44654a058bda2bac30349fd8092343c22d89f78cae1dea4f9c68b13b3024c2494013802644224eac0132b0d272600995d0936f004c94f49b58026387a4cfc0131be926660098aee9327004c706416180260582159c0130565034600980d09233004c48c48938026224a353c0130d4d1b3600986cc82c7004c0b14991802651b24bfc01329d525de0099400822b004c08a496f802646ea4aac0131515) (q (ReplayFast.packedGroup 6 0x2ab2442c073293511462ee877a81831574060809886b30d64228485d821a157212cc25904c64c0242cc5f710ab05840ff48538e361c8464f4731838e1cc42e1480184f602623fcc3fb03c91eeea6686611a491b4636887bb14da041c56a47bb81fe040c5a446d1964e2abc0808cb68023004451246cd8022291235ac01114811ab60088c608d4f0044511463d80222bba31dc011180d18de0088c028c63004444241cd802207322aec0110ab9004e00880128c5300447d543cd80220f32253c011136d117e0088998889b00444c9416180220582159c0110565034600880d08617004448c42cd80221a9a115c0110d99058e0088162845300444c84227802225fa112c01112ed0456008811483df00444b741338022129a018c0110265009e008863c804700440134003800608ea00fc1df03c20ee400cc5a703fd0046008802305990046166801111da08aca80844c8023004422f8227044a18d40d98e8480230c2c16688ed0c5200441c7803080230b34476830b1336242c00882cd0ece23b4115830b074e0fe41148019044e08940f7801f133e10041d28bf711120dac31482e71d6a18ec49c89408c53089c11281ef04560b343b386310c5200441148019003e25e447c839300620e9c1d283f9133e10544d082dd1ca90c2e166830b11da004400f84d314922a0a185c2cd11da08ac22642cd86160b3411583ef0d6a1b4431b86310c52134c34086ac8f5f06cca80430b8616297a383c5f719791b2639f80048d5b1b6c38146a38bb6162a323c5f70b1b17743564547845e0c5a254c41b133d11a61fc873688bf18c43148680889b11344f744519222428a226c78d14a10f4e1c0959086bb027470c8a1e86b337dc48886c886171dfc52842cd937227ba14ec2f30f35099e26e857d0a95094e20c87168063089c1128c5b0062398a11ac965009602920dfc4f30a8d01e638186890e0901c611989b480b70d741ac83d680b3016c044830a800b0014946405786460d1202ac1730b1500e617e95c4800b001491a8b9300aa00e48198c3324c6193c020814524e20164942807122ce015c0d98433010e1a0494980670cca114487988012521015e0028057246901c60029235154a015a02cc07122ce2a9402c407188d21994948803920660514938805500e249ec06d868321e6491c37c885d2bce0312038c4690cca4a4401c9033028a49c402a8005246a30cc93184a9257e2164a2c8a2b0899016692a90991c19015601c90331866498c02a928508f205149384055800a48d402a8057a4aa09749234055800a48d45c98039206606cc00292351866498c32780411aca0a743408087237249c43328067248e11dc94890f324f6094c11a80c480732f6c002c039000a40cc619926310a6459c01d924700b243cc02a805710aa1ebc040826508f6489c0df927080af491c02b866b00e21c1c0624071800a40cc42991670cd630cc9318eef0c82540c949834d08a2099424d847b244e42b4938804700f2274202cc039000a40cc619926310a6459c01d8eef00e2233c3e2929124e211ec02c80810f5a5164228929304ce031413288bd244e42b402389d084cf192c02b866b0b19015e00290331dde49ec02b925504ce489c166807121fa2742166c00501cd015e0029033243646e402b8c3324c6121401c885322ce00ec33580810f5a51642288cb880730014819885322ce063c0bb9255243646e2002c85322ce19ac77787b9244e0f4c856800521e6039438380c5052230cc931849b00760b343dd87f92a0600e4949400587a642b461992631dde1ee4913864700d619ac4299167119e491c948800524f61c1c062849b0d462304a469503069a4a4a002c28b1866498c3748005169d0f4e06e80d721e600f4035927b1bfa2d3c8dc805b1866498c77787b9244e191c3358e41066a01ac429916708be11dc1e99285048e2a5a1e9c3d3116d2a5e77787b9152e489a6feceef0f72489c90d8a97a4aa098c9234a2b892a125c06285c12159214e42990331c16489c5528a9690a728ac29388532a264a1422783d29973540c9494a2b945632e432f9032997328ac5528e0b244d309e05b80e6945728ac8198a979c224952515c44f00d6578c3358e41082a2a5c1b1803f044e01ac3358e4105fa009caf18eef0f72489c42992851866498c0648a2b1bfa117c23c854d197208bc6134e1184d2491a706c75f2525382e132924697272e4c9134c3398664a326fed50b24e130ceaac9247246a095c8b7922697b748d412f92469727095c9234b4fa91249c2596c3ff2bb12ad632586490ee52a161cc8748945f07f40fd85a7145d29661918ad682db003c005816c911b01044464a45839625bc996421b84360002515c41507760bf417f896f169d289620a827505a209243b383fd144a25bc0e58f9a944b0ff43b3841504ea4cb4a4e8b4e85472354542400380060a8a300c57f0c01230e20588c283ab174c0ea46198bae18624eac10716590d3601d834c8fe30b843f849d180062f6a465c57d119527267178a24935f0844757462f8bb618ba231c3f908c5261632594e880730c3401c496b80e630ca3dcc0030f710c161f08304929b0fcc87d404faaea013a1e6c3f713910be61e682f8923b0dfc6fe431980060c62487c579249d23c626f851c91db0ff45c947178ece3f92222c3fb0889) (ReplayFast.packedGroup 6 0x1efc767496f886e51444f5820f1d9e387429e8ebd2aea0a44773494f886e02b44a78c2b13d6083c4a9c4571d9d253e04d80f910ba24843df89410aae28ea4a0c4bd1451248621b8439124124fe46a85f103860d8c21b843d087210ec5268a33142e514461587bf0b9e217407c84f91116225c41f853312433b3c7ba81eb00e6396246ac5f103860d8c21b843d08761d8c490942718ea23542e2809b107e21ac87a89390f0e263c3ed8a16927310dc21d897b0fb6275a490c76d0ec617c40e1843d08761694a928921107e2684445813f12ca0fc455e89ca8b4b0d8c51985a5137924964928a609257032c495492fa58e2274495c0c7004524860e18787124124963c3894e9243277c4d985a58ec610dc21e843b0ba21c8c2d248bd886e10f421d85c713f50ebe1d7890c9143227420b85e303f6506c0ad85b30aba0304431489d8196453a1d7c943075e14443f9813b11390ebe28883af1286219444ed14312d921de3bf8a6090cb14443f9c78d13e11f6e34f84a4875f10e421e85e90a6622843ed87f3038627bc10681f5075e26842e285c9124a08340fa840110c921a63c48a5a90cb08344eb8bab01f206741b58dee90c70454972463b87e2104c31d47bf87fe17944fe8339009a146422d865316590066209801917551e863e995848e771e344f5434384860d0a288c36314a512ce08189d086c714441b1873b14da12cc4a185df117e2eac04d80f91442155e21b843d08762aba288c4b31242155c504436392421e842f887bf10c60d8c09d890c86c729b43d087bf0be2218c09f89d3081e04d425985d303820e6455e95c307762984288836290c712cc2e981c114da10dc21e84390a66268444c87630fa6298449c84f68f7f156425947a189661efc4a985590f411efe259855712da1e8639d8a6d096610e421d89870c8a02dc09a87bf14591cee5048a2d09762882288c7630e762272259c7a113e2144451f8943086e12cc30a8583121a218c53080091abe2224289850f12da271c10280ff22b1218e2ed84b30c2a160c4868869148e1d8c2ec8977149112ce5048869148e176c259890d0b06158c4318a612b8616fc3a489d312da28b439f813f19c645c490148638966243425c81c10ec61764431893112d9218e4348a471412158c21b843d087210ec2f8883f10c6122a259c8bd10c6219443b886d097221a45238437087210eca488a21145a175c24e85ef0dbe12ca45eca0910d2291c2b284b915a9227621e8439117914464908a3f12e60fc42ef81cf087210ec28886110c2a26644868a090bce12e42b28941145a22743d184b5017a50744d84511934a25cc2ef8bab039e21a421b84390a2623cc2888999121a271c530813b0e3a47b48b893ac9243291c434c9e90afa28fc53689e9124254bc4348a210b0224ac486810114c2267438d8618924321a44f48581124224bc080890c925f27a42be8a3e924327a42be8a3f10d228842eb89e90b02154c21b843d09f2222c44a87e7121a24844b6492b944217d42ee8a97154924864348a210bae070421e843b040a3ab41d5896e90d324844928869097217d465e492190d212e42fa8cbd10d2248425d892a90d327a42be855313ea25e44978921154a24fc448886915a92abe2e7849f0c4e13e24bccb4d14da22fc04d83f10c6e177c4f4857d0aa617d4a0e8613292251942008aaf10de219c56a829b12f12b5621b843909152abe21b843b093e12842e7869b131527d64f48553086e10e4557889110d2122c4fa4aaf924a27a42be8a1314da177c5d580f913d2154c21b843d09f213f42e887150012286a49fc965127d2a962e78a6d13d2154c21b843d0876133c00486950e2a268a4b2c437087a259254bc4b90c252a0e2fa899094db1e844f848ff942625cc47f49e98bea27a43be8aeb14c127a6a5187a12a0227a24d0c43d087226824e8c72109f91e864e88a2084cf17d413345318f4214c252fc46d290e1884005845894a31164317497992f2254a4e8c9d10c2a1e2c2698a5a948b158c25d9272944b58ac2a4496f92de20fa4e8c437087a10ec2a98a25148e29144a189d1147e173c528896d13de243463b89c70f021c8453084f71a4a514444886950136266a528c9d1148a250c3c58a5b144a17dc52384370f02162c5308c77117230ac96489c713a61d240d883850e7e4e1a4e8ca4512861e2c52d890113a129165128a470f16296c2a984d3148a176c2c1890d13de2926ab4896c948b1e2c52d8a0909a610dc3c08a6127ea191c4ce896d145a027410384bb24b23f8485248bd917a3f8a520c207118528ae3e98864944b1e2c52d85f50b1a2742511c4552aea195c3b949fb99ee13e24d1c49d0c4e13da4bcc9a312f227ea4f7c5f1128252a4afa4979817a25e24e8c78114c126e63908a34936f1d2436449a1917a2264299499b90e212924ccc96d0c6e250a4c9c5f713231774309497f912e222a4bcc439087617cca3e81f69083210424f4977838610f421d85f10ace20f444c894092df17cc51649658e36174427b45a5a85a16924a0c43d087204ec29949398e2a002248cc3ed29a513f627e859309fd24465d3878d174e1dfc6ac47c98f924bb2068c0d10405242e725872d1be123e617b90f9066123b613a83bb05fa0aaca1e8047004523065328e531be922f621d843d107922de1bc837f06e6))) (q (ReplayFast.packedGroup 6 0x24bca2d497b82a617e451294f484a709d41294905a4ba24149344979808601340db497799822d4c0838d7492df45bc32692a092db0abc156804b128925a6037947092cb35dc59649638d1e257e04b849292af257c45bc8b712ad257e45b8391070a2aaa4abcabb071632524a9cd49195e1c6c654494f860218b4aa249498b522a4a4a1c2f706d1250638d84fa927f251404c40d18832034249cc5ab013124d6a859103289523b600e84e325b502ce0ab88ec815702ac059492f8d621cda492c6af287924862bc8ae8921b15ac2bc8af091ff171c47f490385fa1c5a47fc5c91b250cfe121833e91db053401148e18efe2fd246ac77f159d04be00b800b025d09fe00e80f104fd22f63c48dce916b34841a28b2c914f0c7c7848af2912f35e44708d24912b17242b484490c0e22d425040b38166008a448c6b10d52009a43bc6c11be521ae3e382d290d30bcc1b98fd690cb0f8c0ec42618b06098224fc449093d212638e871b19a11fce1fd94b68fb71da4a4e405981ee008a00cc01900b11c7e00c871e8fa30064453479980321e623cec0190f39187e00c861e8f2b00643ca435986b237da3d3c5951a751e867f0879711ad1e461fb85988e771764532463b8efe37422f1c2f702a11696ade824d00ea23122ccc5df235250440228591882e216404791068aaf0b3447645118bca277221ec5f30d8202f42ca947b1be508d611b92f1046910ee1fe84552aea195c3ba44378cae115200cc59910ca16945108019086e56fc2f085e3087900662d288650a2200641048d5f12d910de00c85110b9a10dc21d86950d5e164221ec8650b4a582cadf87150bc210f451f95770aae10c41e289c706461f922f1c5e30a2110f600c85110b9a10dc21e8a21147e267427b950f143d178e2b58a3e8b4b21dc288459990d21442099c5e102661dca2c8c99d013a287c4cd87e28aaf006421e89b88a6724aca0d445d840e16521b1c0ff071650d200cc45d06c600642998a330ade2802299c36308ba24d4299897313ca155c3c08a4c8aaf0d8c22e89352b1614ce22e83630032240c2bd8a0083cf0fec05881e6894b1574a28445d803215d450444398092117200fc01f241e045c086892a803f054c8e5920f003e0f0c1dc80cb28223bdc2ae43af8bf224ac0fe83af146d057649581fc82331c54ad7401986c6294c00c894302ba1e3408c85e3086e29844f88d79087225cc4b6890d041a2eac479851924b504663c680191286057421b843d087629844f88a3f1af210e42e3871512da046427b81c30bda222c41f843718563b7c6b38ece887317e43c8841328a230ac35a81fe823310e4486820d023225b221ccc2b01f2514421b895d12e625b451f81c30bda22f442e87bf02ae248475243af814e058a00cc019148d046608c8a2082bb1dfc288411986c6294c21b843d0bf2104c3c8863b03fe39ec51680b7147e05742ae84bd0232587c3d0887883c7138c0ae81130fa1046621c843b0bd612d200cc943075e0d8c00c89732b1651bc0f18d7107760ee405680a7023212942998a1b0b922932299c3630b96175450b44a581360d8c21b843d087614cc5268a1712c6263c3b181c30be21a7c41f886b094914ce04d843d087617a449281c30e761d8c3c3883f10d624e218ac14b02aa157208cce1b12560acc0fd4019875e0c5400c81190a2228fc61580f9086e10f427c889110e2514404d8437145a2124510411986c625dc51985cf142d00661b180190b8a16442cc9525284e1694526401994c20064086811701f210dc21e843b147e13e4448889510e21e9c08c809b016214cc4ab87db129114ce05880a701360d8c49582b3118a14cc49c8557142d046608c810d022e03e41b1877f12c626f449783ab0e4627340d28baf29c227921d5c92b145d00661b183ab146628ec4af80192c3e1e1c4ef4019815a029c00c853287570d8c1d58a4d142e258c3f980ad014e155c00c89e48fe70d8c21b843d18ea077c4de83fb0e46263c27b94c51355155e1b184370876026c05680a701620acc4c78cc90d3e26b42528b5519f10eae1d587f28a671e1c4f843ab886e10ecb0f809b015a029c058801912d225244ab869f094a21bc447896480330acc00c4315875e10dc21e8439038617c446a893f12ee253c4a988ff112e286c18a961f01360eac299889910da212451443ab827e57044e74315886e10f421d80f9023213e445e89c3112222541d583b310e21e9c4a087210aae12741488314912f24fc4bb8437087a514461587bf01f2217427c8897111523fe4a783af127e25dc46a8173086e10ec51d88ff28a230ac3df809b10ba225c435896e912f17c40e1843d087210ec44b883f124214ca4a9c8d512a628eca66898a92a724fc4bb88d50be2070c21b843d0872254ca288c2b0f7e03e442e84f9117a2484a14888a92a710dc21e899712aa02c4ae080df2c3e273c05b80f903f2295427c494f875e24fc4bb88d50be2070c21b894f12f20fec05894cd03be28ec4f580f9022e083c4a988bc92f3070c21b897b132e262c1078c2b0f7e03e476788bc92ef171c2e48a12929f0ebc49f88d50be2253c435888b115e25dc50d89eb041e25043034977886e10f421d94511856026c07c84f9142625be70184a4929f24fc46a85f1038610dc21e84390876225c41f853312de253c4eb8a1b041e) (q (ReplayFast.packedGroup 6 0x1f846ad859b1052223c6f283171d9a099424a917c805f0ebc3a88d5f005e02e405d8a9f143e29ec69294510d2a2ba4510809b165e29c205dc5ed1abe27844868ae9144212f409240b98fba5054510402f8bda0ebc3a8802f017622248d5890d017250544578607097a30245b140bb817610342f6813701721fac43681a1027215dc56a8b5283432cd469294510d2a31bc68541378bda357c207946516362cac11782dd0af209c41f08a490fd6505440688af052a0a4c24c86068177103428889e1121a02ec8d58b350272281425e8b62817714444f08b69121a17b45958c05143a2cd2017c40d0bda0ebc3a887e5005e22248d5890d017652b409c837f0fd62a2c3ef8101143e310205dc5ed182a3444603887c805f17b401780bb18162e9c65040e3aa5652b205dc5ed14ca1f74a0a80b98b2a52b4685402f805e302c13883e705ba15e460186950e9500be1f9840f08560dac20685ed0ece149c07f8a6507c61f743f094150fb220a40fb81f5016e02e405d81370af237940d084b900fa038c3a586950122014c3ed83d7044e0bc432e8fd7159a0c4c110802f0e321e7438f81c50eca124413981ec8e9756fcb0585e10e951f9620685ed075e1d444f08a7f0d5e24343a587e50272281425e8da713330dfc61947e59d2246ac3578a7f13c217b41f98d110202515c1e282af05563a6c04d87e5213227ac1c98999230130ce0808a8a980f12f4685474ba5ba35dc38a85ed0e96335c60387eb282a1f7c3e988af03aa3b3424b8606980f1654667474b8bda379425c874a8ea31d444fa4c03943e027476e4af385ba50c23a8c9f1075e2bcc6018751180d304e25e960c8ea323845c584130bf2450c20481ff085e10c4593813507b20fb41b58a1f165a1f8446082f301fe1f6441483130ea20672603caf3075e2384a978b48980705944704ae78efe2b9a5f2c5ed17162c9c5d3cf3929592bce4f883af15e62e9a5edd46501620f142188e3d2c3d2e9e2068b8b02721dfc2bc8a05172712f46da4b8b8efe3472579c40f235651944f88b2715e62cb25a7cde5097a253a5a4c77f18a12cb63bf8ce6964f1dfc5bb4af394ca1f74a0a8595129d15de262857695df0b74a114ad5a8ca2b3e2078aaf874610c250bc2ad0466285a555c7152c152a962bc8a8e952f15e4554494f8efe36d23fbc94f0fee445c15d910c952748f493c82bb245929b651880de94c31a5c34d8a9c94b71a5c34d8b8a94ab1a5c34d8c1294a748fc91782bb2501293656e844915e129265b18595162928a61c58bca94432ba45548595151d27766f986c1155127365f985951b65253e9b09329057244c2497c5711441249602689dc8157251405549198016253a485c4dd125d23661fc890a80071954001403b807623622e3c5e90b8d22d65148e3683271bbc4e6416f82de064a1b1c3e306c5216602388b4896715cc2594803881e24623c2c41710b11e0e3c187848c870ff4492434d8c860d322e3c5c7100523760d188dc948f1584b0441cd87ea07324d9c0af01d1266624a9188875f1e341d7473187f208943bb43af875e0b6469684c11a3d0b6626282d8875f1e34636878d0e620ebc69b85c90bda26cc4cc8606947f287c61043af875e2f02510c4490965266645794150b2a350213cc27704f2124a00cc1370031244e1728bbe856f0adc1ad4883880a29ec5728913153d21f62e4887c875f1e341d744ff94ca26621d7ca33075e13fc1a4487d813a220a27fcc6d137a2d14568873102ca15e42e48d410bd6181c43e88b10fbe1f4c50f8cf1196230841bf95d50d5e29fc6a587150202075427f849b074a2884121931294770404654493987f208943ba47318f1a1cc20f1c5f903c624e405680a71256058c0fe49398bf2078c51783ab02c624ac49c47318e6228ce2fe8910945f0fdc09181de8e632b44106821317822d141d7c5f90ece34942f294512b5a27cc39883ae945b313c34b8c509273506c1e28939146d0ce62268338847f08fc02580470671030e13a80c29453050c41c83530a9928065008000944b48fc917825f205924b68b7892d0555288612795470cd61bf250dc7890efe37623f2c6af14fe3d1c3f24a1787de1abc53f82af055a0f1452c842a94271e2457e44e189c21532504c78917e52806992935e93fb194419849fba95a31924fac77f1b3d27c63bf8afe8c2f0fbc30b82a88fb7103c3ed45cb8b9617246cf45578efe2a9a184c3092305030e124855701860f5a4a7c00f129d155e17f824b0aad27be3908be493d7173444149e9879603dc4a249e5a1320ab24efc625289113862708746813309dc04c49dda87614643bd49d7808600fc28e415f91d2252201cc15f00711f263e4936493a73e5c15747fd80861ff24e8c1831fe9066e13a83ef29ee51520c9c19b1fea40940c9902c8f9b18843e649cfa6be4fb44e6c6e327dd227e0e5889e93974a6415649c78e0601e436d49c3855e195415440ab804602ac04c478f8aea181a2b4c5cd0ad237823c3d44d21fd15de2bb8a048f071e0c3c787871bb11e0e6ab87831ab126f63c48d56936715e456849b1867626824d6c56b1a9518062f08600934333b4675844919d1013e22a8657009d26762bc8ae49337364c0808ae49333335c7568ab8932f17342e38b3c931f352c6588f6b1689262e29e82ac925f0ff42d484e10eee) (ReplayFast.packedGroup 6 0x16b414e89a50b1246ac4fd429d969218ecafc85ad165a0f84470863b027608340e185fd122251943078401081e1244456816b171609c43f58e99053916b6470820d0bfa24442d683ed126e2f922d6c5610adb2c9c5a78b2c863f1c8c960410b87f602c42d68a2f03be269c08985a71256266a05cc0b902161abc692831f042654bc5a2431f805e02e418f810b1486178453f87150d5e3494a978b451a96040416c8a46863f54bc6a8410b8bfa54bc48840b9937a290c2f086af1a4a00bc2fe831f0b12278405c810b10fa04ec8d9843f29622d142b68d4a8173290c2f0802f0bfa162418f86af1a4a17243a880b90d5e34943a8802f027603ac4fdc16b236527866a886af1a4a26bc52185e1063e57e42e48d9b16de2fb4644840d13c228146f2813919ba46ac68a49bd805e23843bf8dd1137a2ddc6da813b0ac208342fe89110b9212f44fd8a04937b23843bf8dd1027615842fe89112bf217245c9820d140a3794206840b137a34724fdc40128c927ae1558f790ef50e561f6816b087e0bdc1ca8f2a867f102419f47f98e424b022d6c0b107f639e43fc81df113a16b4089894517ed278625e8daa86f72c545328ba2839b1d9c46881cd0b5e38d219fc37b067d27362b0820d1f79270e06783cc937b339c5768c92935f084c1068b0c933b1d9ca2895ad0072029c0b08cc8933707f436a80de879b105ca0d81fb0b4e0f324b2c0cf1e1e33221e6c89d1142056c2ae88a901be00fc0f0427f897a34ea01cd451014e30ac1ff85e5038e105c44e855d022a0f3413f86a512c900be01c8349005e00e43bf8d9b1b3d248634d8d5491ab0dfc1f082f302063ec22fcc38b07c2151a2f5c5eb1a8100e601c85f90f2600ba01cc8d500722a3a46ac921041e00e401788d51b362b4246ac74b0c1e2352490c039124226663c68ad0924300bc49085ed0b921044a328a7b29ca2a7c50f87df116257b43034921897a2ba2487c78d184123fe5c4869f17e11d9620a94d2807300e43b2887d0f1a08342f685c90af223e616c8606807300e43b2878d0bfa24446928695116221b45e38d40913f0fec13a80b11385200e13a8444894f0324066802286731d9c0e383ff082a0bdc1eb827b1e2617941258249094e089419c844d0d5623e201cc7650072038e3c689bc807317f43b2810b005e00e444f891110fa17b447f878d19e2038c40148ff8bfa1b3c32186af14fe290c32c85e111fe255c193872704561c0406e858f02dd23fe2fe858f121d227e01c8765074900e63b2803910fb1e345e04803947e2d1201cc02f100600e42f68765021615e440fc5c910fa2224406881f143e30844d78c4090fb172440687bb103f1f7c4588607097a1e346a0480d8f1a2d1201cc767082a09d41fe8643002202bc05480cd0046227c01c48038eca28ca3f2c3870e711d96017841128ca00bc3b28d9b11c11d963bf802f0eca366c5bb47658efe00bc3b28a1b1b3600ba092c20d0b9204dc20581248ecb366c10685ed0af21d945a48be523562d3c6734765841a17b42e487651726181a3edc0d3185e1a543588053188a377c0f780cd1bb51d9645887df14ca22bca0a94ad0fb634743b286cf0c8629fc7a395d68fb7366c5768ce68f77299450f8c0a8ecb22bc45894150fbe52b45328ca08e331c64543820914dd1c66109820d160d0b162048243058915de1708271081a123c360881e875f084c0d0402f875e1c646af8765075e1c6401784310aee1d2a3cec3f314fe1abc1578f4705551d9601783af0e3210c42bb87518426083458a471993e20ebc01787190426104ca328b268e3327c438c802e8e9729ec1048a8e8e3308344704511943e1314b06402f805e31f42e485108cbb1e246484511805e12441d78d5f0a22167621885779d6a2b52288caa9152e2c8c5ca8511097a320a288c5ed0c0e37944578c59282a46ac4fd44918efe324a017c491005e23fc44483af15aa00bc2e485cd16b912462e5802e852b1a6c59942738f12313a118c69f1bb100be01782310f123672118c02f15ca1d441d78d5f17b217b4206899d04622d74a32840f185610c468180f906d604e454542318ea200bc4ce83af1abe2f642f6840d15ca08c44cd82732356340c09c837f151509ce5728ccb14ca1f74a0a85951b1908c61f9888913c217846658c370eee03fc532871519461f820f6c43d15d104962f681250992339468d80ff046104962f68a051bca04e4650402f805e0ebc3a883f3024a537450441c5897a13246d94125805e284c3a88767075e17b420681250342071c6928d790f7630aca2880f9012207144448803121a04dc3858139000a1d5c54541c5985603e405d85790bda08c409b840f28c906863c48b74824b10342f68a13024a22248d5890d026e04e450284c91332371209bc7891a3504962f681e9142602ec53287dd282a165409289211bc9049626489cc81771e24672402f875e1d446af802f151e2a9405c8b8d01762c5469294510d2a2f7c04d85eb18e502ee6af8a1f013a1f8c3f0881110e220a444780bb174622245f38101024a21f42ce859b094629d434a8aaa824b357c25e8bde81770f9c1f980ff01762f9c2f0945b0d2a35b205dc7212b5d02e66af8a8f0a22278453f86af162a2f9c38a80b917be17ac25e89eb0136285a05ccb15151e2f9c0808ba3025a29941f1838b146a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a7c57f8ae90be2366c25f85771551250626c894093c7538c25a45a1889215bc2d08cbe893f127c56845ad963e143c3b9449f8b5a2be40ec849f0c8e12b24f0c4d30e0d127e24f895b0959127e24f8a8e927b17bc67a49378b9e279a24fc20714f50ec62e7848f0976127a1aecae903db12fc2f9857683b307b457c835d126e53940ec8ae485930ec416441d9969a0fbc9fa84d32a5e55dc1e28a7b14422bfc2eb87eb07d61f7c0ec809b25d124de1ae8af903da2b9449b941d07da366c3078aff153e29ec55c869f127924de572893709a6278231bc637151d278654f8aa915860b741218c7f245201f4ade80e6926f103c8d59457085e51941ec893713c22a7c55482710d3e0b7460149e1881e519453d49cd8e0219947e7868093971ecc4b84937954e2a7455b8a7904e20b7449b49c3953e2bfc55c8a7b2af62bc24dec1ef05590d761ae8ad0895712ec4f1435d95f207b4255835c935f54ac22e44ab8f024fd457f435d95f207b4255835c844f1c9c11344ab95ca12ac568481f903e11b2255c4ab153d20feaba929d0e0912ae255883e9147089ca2d483f895a29ec50f87dd282a2bd4547840709a6177457485f303ee02dc451883f1571228e1fc877728b61cac393822b044e1c0c33582d4907f2bd4547840707a512ae25584ad8f022bfa0f2c3f715c2044c2ae81e489572bd4269858d120254046bc8c2b0bea1c5407c85530bce2a3c5788ae915ee070c20385cf091e136427d888b282a20fc0fb8edb016e12b425580e71dd6228c76a4883870a1f2a1aec35d0f022b421aecaf903da0d743238afe86bb2be40f68ae511062bfc2ee895b151e2ae455489af07f2516c34a8a7b06ba2a7a441caff12b62a3c441838515a1220e5548883135f2a445358a1f0fba50542ca8ac692b7134c4a8c9010b1a18542fa858a927b027473e4937845e1fc604e8ebf143d042e0f1810a83db2be42ce85ad15fa1fc4a72952f03d9240e94486e7248107b60f68ae48fe32bf45728d9b07e61fc45548a7b12b62a7a3f8c637283a07b45518a8715be1fc454a41ed83da2a3a46fc5d72b9d16b62d68afc91670ff43bd8e4b1e9d22b618e8f4e91430ff4358864b0ef521f69d893e9090e420a431d485066654c23b2c3a70eca0e9240fca0b0e311fe69dd93c90a5a47a23ddc275082a240a3d4d05f2696121c9b2475194d62b240838aac8e73121c9e247198cde542c16a460787121ce22e3c6c115d116b63c58ad08b3b2bfc2c9c77d15f907b60f68aa88af3272c1e589fc8adb1e34698455b82760c2a264c37106170c2c53243af875e2992248c5930f5110ae09e813b17510e5605c8349072a167405c89f480731d9ca6689c300710e561ca80b9069202e46af89f4872b0e5405c8719069227d41f98b5d17b210ac4448d93118624dc681442b827615846658a69075f03fc1c58efe872b00bc05c8d9486f7105c68d42d987060f6c21340b98f1a02e214ed417041b0f74202893c838b0e0c5e540b9838a02e407141c5824a450c05c83af005e02e416c820d0b9222f413981a10bd2287c3ef88b1038a181a106d52f024907ce247883e824b02e4092829d01c607cc1068a0883e700bc50d88bd1af21c542f282d92bf217240f984c917e62eac09d8d9b01f2324420688df151637144d2838b017507ce0178a1b117a34946bc86510d6e0b64afc85c90c0e22bca0a8a09115a07cc200840d016e198c32e429d8172286ca668125805e02e450d82d92bf20a7445e837b099218145f98d5716ea0fcc092437b8b921d4430388b10fbe068450f8272853b02e4504802f0172286c16c829d01c600bc50d84c90c0a22f41fe82d916ea049609d837b026e049446188891b890dee20791ab085602ec1b58a69061703fc77f42d98ac222f214ed5f9117a28242e4820d0276181c50288af081a102ca0a81f3016e04dc008865c8533156c3a788de84ff12f462f4115913a2284063830b10c604541dd80ad0aba0584a93411984fe181a05cc0b9005e17f414e81191af20a646af85791aa230aca50899d0e92292c7838cf0853300bc05c829d023235e42fe8299041a180c615887d29425194207816b0e922fb45ab8bb0853300bcafc80b902320dec43e80b9121e00bc6a88579053a046414c8cb111120b646a58d790e2a3a0c2e342999af21c542e482d907160f8409d822f05310dee017859d05390a663038a0511620eb47b94119805e02e414e81190532084c6af8b448533046401780b9053a0a642f48561103e00bc6af829c8533357c6a841198ea200bc05c829d05321584afc881f005e02e414e8299053a17f408c8889235616241ca874906f62c545b488c316690dee2b085c906f6287c3ee87e1282a1f64447849117ce2ec4080891c892304ec5cc92031a221d3c74e437b971a31044618c1482330a74afc837b097a2d8c1bd84bd0b921eec3f087d91052223c2488ccf07e603fc1c587f9139a2f9c2f081190eed12465c68c0b01fe0e2c4e6437b8ac2172430388b111661f7c3ec837b0f7604ec595838b033e01fc5a942998b9226bc6a88c4916de2fb41f38a1f013a1f743f187e1282a204441489511a2a0e4c8d58cdd045e03fc566831707621c5414c86952c150a762fe89110c76158414e85e9082651942fe89110826001c2b6429d8c7615842fe8911169257e4470820d0276) (ReplayFast.packedGroup 6 0xa1414382832142494c1a29214847f312c182823f19c238241d08a3d1aa5187e96e8d78860b28746a983050c3e1a7657c863784222dc230fc3050b3e00e430f43058c6e0e9c7508c4b15f233841828b708c6f08fc1d38ea11896511c670461f893e12461058bee848b1784122430b81fe0674248830a8bc72114a0a8ee88b3f167c6ea45c7a9de2e6c06f44f186e213c22cfce291b3638a46af8bef189632346d781ed1b3115de72b8c8c8a8f32341218d16892312443ea432b8ba60bdc469832b01f21c5450a44f1871632721dbc13906fe23da189c567114d0c3e7418a8a83a7100c1ee8427108e070407f82f303a50c1607f822f076e455a0ebc9d52ae227f20e9c8270fbe075c0e9830f0626165c148828906090ede8e6921486f30e444834311842207041ee80ff076d0beeaae8368847f0ffc2f29595047d0bd6670829717dd0b1e040826d191a081c20383df1b5e1174a0a88450aed0a5e1cb84170bc507e629a94a903f109ee4bd920e84930c0c0ec808107fa38a4357827b1eae290c2f0826d052e345c6e0824917de225c416809b10e60abc4ea83c52396372a14bca7f0e2a290c2f086af040e0a5c642886918c50a5e10383db052e34346d1845d0fd61f7c41388df15363f4a14bc20710d23dac4d78d068527209c3cd826f107909ee714808103b209b452185a711722fbc52185e114fe081c38a8dc1020e3dac6c087e10ade112444784fc84db53345b8415187860f2c17d8dda81fb4e940838f5c8103312c0ec808101fa05442a3826d19c2345c1bc8d17013a2fbc0a38cc90832259417387491e7605240a783cb04f64d0c863810f004606ac46c917f00924db46e084f126a509b60ec854719c2081c50f809d11121f8c43882459b8204160828dae82a3312c12283031eae0e7c0a88d1717de051c1738fb882a307a40a842498c6e345a122c3031eae2dc41cf830307fe36fc51e4151a9fa2fbc10383d281fb0764714808101fa1beca7e8c4b17de081c51c40fd98962dc42f283ff2822514462e885910ba020c066824901ce0b5437b82e71d65020664681d9010203f46708c4b18ba2dc404e85d703820fe413882df07ba345c20283790f96081c5f78243111237040a88245241e02dc6d782c3103221b4082424584e2372c2ac84d9048a202c44582970d2a1dd438a84f708923602122cdaf091e24f20a8c151241e56f478841519e761d247218f3514620932082c3b11b0103f6625808103b203f468b836d05e6101413882df013a07041ed810506b6202c1178292820b0c0c1cf822f1c4e53bc77c40fd87b62dc468b85e52b160ffca0894511b8203e404d859f011b09c416f882b1022380c14b408183b20c440408c4b19c20bdc1cb808d17de105c0a8408d8b8e36ba040cc4b080a0b7c441820717de36bc24792c7016e293c04e827105be0f7c2eb8405070a08bc149880b101e204c40b808d101220a43d28843058e0b0c0ed86c30d8a091408280fd05ea1e5434e87ad094609b425d808086230c440ec854796e23174670431198962dc41ed85e507fe5044a2880f901360e146928d790d2a1c5467c880f1052151a14ec29d0b290bd63e8861f0e3e0bd418843ab84ea278a055c0b112560eac0a780aa906f045c0f040b3815207bc059808303750ede2eb809d2bfa1f8441487a506da0bcc18783b70f950d0e39f837d027e14d441b834293fb0f8c7da49fb87c64de43908fca93eb4de4a8789d493d709bc16949e38df610644b249dd93ba109470749dda486108c9a049c38106008a44bc63728a64de241ec3fd13d518de083859e8b8f081c79c845c821f043c08e80228b3f1c845d745938bca509cac588968aef0b8c1c7842683eb167c0fa449d89b215644dc435da9ca1ae20ecc49f15f207641ae849d09a617d430985df0b1a2ca42c9952f15ea15dc572459389a62ca441f829b15ca17d42c68b2909a6164ca728af115fe2934574871b09764edc2ced5292a06271a2c9c4d30bea184c2ef858d165215dcacf89c289d7103c1d1449d95f20d74269849f093a55a42ed86dd0b16528a24ec49f09d6127457244eb88620dacabb94e515ee2a3c5748aa9081e02f4561813f0e7e07e43f68835068512760ec8af9093e0d74275849d0c1e507457f8ae9153e29ec1f6848f013a2ae438e89f4893b076457c849f06ba127454784eb15fe134c2bb85d50bb6184c14d8af715d22a7c5548a7b0bce12ec230848f0d3e027405e89e30945127657c849f0c6e519457b8a9f093a2aa22bbcaa915fe2a7c34f82dd0b3913ae6cd93f528ae2aa454f8af7151e1276207816b0e922b0c09f873f05ba47821aec577093e2be41ae8afd1abe164ca978d5f15ea1ae45308a9f15521b5c2e382e126ed0d761ae8b4d14f62b9457e8a8f15d2175c24784bf0be627ec57f849d10f253942f98aa9017a277224ec3eb0d2e1d8c2eb81c110da236c41e849d1de213ac5948af093f72ba42f984bf091e366c2678aa90d2a2ca42e380bd149a12dca71956c86bb0d7457e49f5902a12ec14d435d95ca27d46cd8a8f153e0d74554459d8baa2bc454f8aa914f61c6c1388ef28aef127c2bb952f15fa27d45478af715fa366ca2b8aa90dae103c2e3816b15861d2409f873f241915de24f85771abe16724fac77d15fd15de24f857715c9164e3be8ae28aef164c57e8a8f15ee)) (q (ReplayFast.packedGroup 6 0x4740e98153010a06da187cc13143d0116022803f01bd0c16102873a86030bcc20491c515a50bd62069506858f173c142828714e620ac416887110e6168215fc3f11b7d0a8611c920b0541016604281ad00b10a8640e91bf0df90a4e0a58fc684a70bcc1218b99027e3c6a11fc41710a9058e0b192f6842f0e7c950420382c242320fac039122107c61dd86c6830b0eec07b4171801e002c0b84163a66a096c84a416190fa120c244907282bb01bca4b84ec820b457c8a081851fe90386026845881a72e1c1178b9e81a300345134081ab7a31c4070403980720ff43b381f1020a07240408275042e033c20c82531bbe110416880d3015e07bc33880751122034445685a72bbd020608280392a5e00e408294cd03e202040b983fd0ece3a844448e290d5e29fc521831d0b52169c1368161074a07d411f8203078a0abc054816301ee0572101c1c90e2e080c13b8162847f08fc68b420381ee24ac10141f5a13252c482782aa82c309b45fb827703ea0582136c0af1869058613b84170b4e16a40b089e90196080a0fac41721320ab4057816103e908fe0b987491e761624149939a83eb0bdc192812b100a07d41b0410583e200e41fe8767020a08fc13a95d708221f6a11fc23f010205cc56081f1047e00e444494cd01020afc5f78d170272477c5b88dc10a8e04042b988f7033a0ea474a87d4820b00e40f881051c52089674882750d5e190c53f8a430e4e16ac11586930dfa1c04112866b01b20b5211fc1f1007207548d5810483eb005c45d41d58ece004446880cd0d9904160f8808102e600e44448105118e38a452185c516e207d404d81d517dd07d60fa8d9883ab05cc750823f18d2351469e8a5d03a908fea7e83df2b9e1f7c423842705c632320fac1f100725754357808102e60ab429e858f15b249fc92d849b214d07c60f8803929ca08fa0f8cce1010209b42788039047e53346468b711b32345c76285d72a5e0bcc5b883e302e620c45f78a6502721f74a0a81f503e10a4e0b9831284db00e411f840f07fa10ba124c00b0251091613c85c2847f354c04081050c6e33841ed8e29020a00e40408173148617142f08d9916e2370427f87e1111e24bc6c0420d8c42510c6f6419b80ea06ea061c5e11165020604080c31abe354a061c0810072030c6a980fd886210d43ce40c38186076471490f500722fbc07e80a9013653345b88d990bae477c6ea8d17292a0ff467083e305e60dcc4fd8dc10bc2066c3bd8daf1c2a083464685770dae02f4ad088771b9621e42bf87df0526076c73880f91c460352106c2751e9d066e01c94cd16e233841b9809b05e627ec6e085e107c636642eb8dd507fa1a541508daf13ce21b443a88330fce34a40ed8dcb01f215fc26e892d0a3903f687a8039265a03f413a841103361c5c00789190602511434340fd807237541fe8c8d085e15dc36b8547078a0b9415490dd260d030e01c81d901020ff455e8d52810300e404080c3083a38a40ec86af1b320eac1248ce101fa02a405781cd1485074e90782191255073615985a90b4e07fc0fe83c3019624ac22f80f681fb00e41d58c8d1a2e0ff415682af04660f1413b85470566472c17181fb0e923cecade930a8103107401c8e29299a03f45f78d990102175c16386430136573c3f18871048a290a061c0c303d210740ec86fb03a63662061c0fd039e10747148d99039a020406141cd883a0b1c10640c380720ff43b386cf0022190c0e684151f1a032406b80c3004108360ec841d17a6074e12482f4820b533401c40fd84da00e2040cd5316e2081c5f74039989603f401c8c0921ea07648d58d5f11122fbc6e08d17057e08fc5b840399aa602040b980fd11120f740e981051c1200e47e18dc11a2e2dc4108820d05be3234067841911ee04d409e8ed91b9500e60e78038820b03f4444859f133a2dc46cc8dc1013a084450f87e310e2041201cc17301fa167c6cc8b710072078c4d28d170e92372c79d8dc10b121efc9e08d8083a7074c6a942839ade06d20e9c28301fa127c0e98e09060a231c1ee888917de345c5b889091b810c160e98e09093e12446f580fd11122fbc68b8dc1027215cc70a830e83a7127c0e988c729fa36645b883912b21074e0e9849f01fa35e439587271d42167c07e94fd07ba2fbc646820b067208ac17382d5084e385405b8e0083a7074c24f420d9b322dc41c887ca83a72fbc1c8820b041903f66258ce101fa17840e983051abe0fcc218941d157a565c1b583e11a2e2fbc646854705e609c4579822f05ba3bd43d843118bc21dcc38087290e4a08aa17ec2fd0222549a106c5e3041903f60e98311060a0fcc2188abd06d633845b883e11a2e37046cc82f3045e03f21a2c20709390c462f283ff1856514407c809b060a56fca0e8d790d2a1c546708c8d07c256bcac48d6c860b074c141c1730103354c0408d98847f0f9c1db41d383a60c1455741d3989633846a9823f0d3a0a0c11f830515f20e841c18d170d86033c5b881d301fe070420c8403068a3b6409a831105e60ed42cb882511821d3c1b1434585e61d2479d8dcb1ee224741a287d68d870e0c5b881d305be32321a2c3e1104e568c3cd431196e20c446cc4283847e231c1828e0907421cd4182823f118e38241d08ecb246e0a0c6f5949507c2345c179835b0fba2dc450f8d988507) (q (ReplayFast.packedGroup 6 0x4ae212fc10704be0cf6ae489f084bf27c4083843106d605242938b27165a2e2c12f88e10412094c19c425f820e2cb45a4822f0a4e1d245c585a50542097c579833884bf041c4a784130862149c30195c703f6118496f92d525364aac19e81ab0366097c80642b1845e0b741388794852f2c6c16e8b2284a71034129421585ba074e1219294820f0e544cc878d042a28cc08383491112052415883030bd2149caa88b45052e243c11283ab03a6350413f8bc0852f0d2450f87df042f22c447c42158292085c10a880c842f180c51981070692222418181491a962d140f98297075610ec6a0890f013a0ec469541078f1a041a099c7510aaa28ea083c4031466041c2f08a43121e05245a285e90a4e10d469581330692173428841339466041c2f08a43042e04ca21dc73f19e1085e6958d4108c205245a2890f069202740f985271962178411794af042e42cc21d80dd0df640ec955839f04d24af210bc7bd290e11b4a8f889d0cd2085a21dd0b325ae28c406e95e320764aac12f929a83f7521c8b8807303f504ce51981070bc2290c3028cb1121e08bc0008239103a1884311813283e70824343410782922d140e08d4b09b2149caa88349132e28cc2f485fd0b0a34ac0f98107121d07ce6a58d2b089229fc21d87151efa13dc44581f31a81041e6588d37020e112436c93a48aab03fc0818b3c899304f426443b189b211841d88db12a391296a8f948703d301cc06f414983d20ea40f48149087353342c941e9829234946bc85270bfa07a46af8c0915aa0afe352843883d31e3420182bf03d2052469286a51af2149c2fe84398bf6129215fc78d08061e345e0814918560434ad6892b2b16514442e808318ba35e41ff84391a4a149c2fe92dd01ce16142368d2b0df2178a0a4c1490a4e17f4488914328ca0e5421888e1081e27c41cd8b8b12e60a8c59682bf027e13fc5a4822f0aaa16148e3959b034e3a3a13fc5c904fd13c605e87ac82931e342f284f11a4a1a946bc83950292183c29385fd0bf62b44252d58b18ba12922f2c60f1465129632885e5038e1cdca5a8493002a007425244f18c1e038a0a4c60f029213c23e5c55d16351efe03480e68e2f083c0278a80821309d420a80110e2e0324066822902111eee63680bd1a811ec61cf81bc8f5b34e46978ced1a86123c54c47a7940e119420f89048f4b391406f42a3a8ca0f1415141059c9a04123cec3e329911e561f387f08ba317444a041c5842207122d6c5e10b591e4e2f98a5681830054060477b8ba63a720b0c55302c10c7e2e8831e8eeb243456c473581c638a207dc0af01f50a5e37d82968e670fbc55e41cb83961eea107c303041d04661818118872b05cc1ca472b839623b2060c01d01810eae1d5804e8e53036c722471f828a1532092c12517291bf68e68b9b03790f8680f921104be484a1c4ca3101a90b1e1f081c31b3e34746e3822f0712102c17987211e16489495b883b058e0a6a367c9890ca21cca363c72125a51b1634f89208d87099484146af8d32367a2d1d3ed2762126c8694301838604fc18042fd82960bf22aec22f16550f4e1e98d9c8a2f08bc96b4381870228f21a0c1310396145a180c40905e617a41b9855f0e7e0c041a085a321cd06162bf84dd04f5053e2d8818482931e4c66480cf0b4e16cc0a781490aba030441b80228d3b1cfc59a469385e60dcc0eb46879782085458a464382e228c4a3f80b48c6f28b461b456d8ad615b21a6c4f30c6e551201dc0ed069a214401d463f9bba221a300c601247d092e12589428c6f19d42a64601a45e49f45128257227a48722f5ce4105a9178eaf2885b1095168623f93d68b3f05e44e842d79b4a04045b0427d84fa0b5a2cbd3650b134fec37193f889c313842a440fb84ea0fd407d420f809e083c2c4444d889a077a107c39513e20e541078a8f0412302453d420f951e083c56845898232013c278839513e2222454791ab15e2230c56144f18f1a100a08cc11909e243d41ca8af68adb15d461244ff8efe371a278c11921ea00ba262c085138504965ef86c117e504663c684f10b92131422f804f177617b4092877f1a9e31744448b3f2aa208243d39415115e0462092c125159513c62b684c58f1a1314017845f0bfa13c4300891089e300bc2788209168a17f462e891089e356cc1a485ed1a8212f42ca8d4b282a15ac4ac44c58f1a013c5e0449f8db61994382449181ca503c074445f83a63162161c4c51129074e16190f503a511061048b22876b58d4740404f8f1a013c1da845f0882314a22fced318d911066af877f18ad0ed602782c3872a2aa20e9c78d18d907363168f60809f013c0e68d5f16590736027878d1961014639f8ca0809f1e341da8ed3052e33c402787491aa21cfc2af8d410bd607345a285cd038217f448888891a6e123c6a88d4b09b234ac2c284611f9218fa027cd41081207345a281d300a2483c0428d4b016e34ac12182c3184202bc119804e858709c416e82c3103221b469b809d076110d62af8d22884f344c44c44198e7e342a1edc6c11a810ed63c683b507b6100e1ca8ad087b70fe4a6e43b58bfa37fc48843a9872a284a055d4cb134e1fcc08685ab01550ce63a4800518ca1cfc64440518afe0472027c04f00a10c76624873f18290c4e6da86c11bb10736a138c75015a029c0e6411d83a6) (ReplayFast.packedGroup 6 0xa5e6ec84d317ea081c24e8d9f1b8e160c6c38a451b690a2610a810985120a5c084878b19c90b1e6608ccf0e7e1b049f34109858e042415fc78b1b9d042615f878b003e00e42c18db31b3a2fcc5ba848f040e23ec68d82fd06160424648430b8bde117405e87ef0f46185425c84b508c23612163c2bf0f160b1a0ebc1c117ce2f7c5ec89d50ba6075c247888b076624f2180cb23190e0d145ca42c79b9e2fcc6e2834516e90afe00f8039251e24c415f42c39b9e361468d8db30e7e338a15fc78b056f373c68d8dc50d262dd2084c011094e033404286cd02110ac65f1820716c90a5e144878b189d0a2600f803927ea191ca808583181631245c68c41068a2c6a13fc27f173a1c6c5d0427f8e3a27ba139c27327fa4e843ac940c84e753449ff875f2745093e34d8bb4840707ac06941618406058443e84852775034e00f80d2846b481c89c81eb2511089623c938a842f007c64542158f02339a0c2c7810309084e6ac878b1bb1082600f8ce083e730f434c86971861078600f8c8c8343007c79f41858efa355a0a4c6990d2e30620a3c5590ba104de00f8dae8233007c69e4107877207fa07ec10301fe2da2071c66b06c902ee34e8b6e817301a40b4404f85121e6a017d4ef239a078200fc04f003e038c01780b9017500be05c801f009e038c08c802f009e007c071843101722cb46cd80fd2b9204640a4845f020e302c5778ca0820f007c21880b9009e038c5968d5f1746180c1048107165504660278cdc81c7567c08c40b9817210c400f40b981720ea405c80e30872007c1cc814712ba366c1f98303030a10bc1e284011412068409b865d048607cc10994b3001a002c04280af1305084e09b82f307c617342f681c30cba0aa4155809b0d6221943ee941503ee16541099547294e240c6d94213a4523b0415b41f3860651dc5798272830b02e40718439003e051c4ae8a09041206820a3c04f1179038e50d80b9817200bc05c801f060657240718d9b01fa051c0a4c8b5049e06142bf861e828f052400f80e307e60c0c6cd80fd28ee02e44ae94bb028e2e542f6821303e618042ba8c7883e706cc0f9822f07c1084e4b9820f9af2074e96e9502828f007c07183f3060603f4a3b8149297602e44ae95c915e6051c2f681d303e618042ff856d0bc256fc37c8467152507ce2bf8c37041e2c6a0e9c0fd12e615b408341498c06007c07183f30606366c07e947701722574ae48107030a05242208b94830b31c4ade8a6d04990526181814704120a5c59a87cb03a5051e1d58bb1042a2e32083c3f31b3603f4a3b95c912e635e46928c2b25ba1aac0d681b1049e1a04ab240e3803e02e4ae48b8b05e60dac18185cb020e038c59383e3028e08b48b7879d029213fc07c857f046a0294a72865919be10cc86e862d0d0200820a3c01f2b92041c2e5895d11c217b40718b272b8e051c5a483ef2aee0f14154809b10ca1f7c458894f09821e3a0a3c01f2b92041c5c580e3164e571c179822f0f3a13fc2bf85752439038e00f95c912ba238418180e2820f007c4ae88e10606082459380e392e60a8c1f88dbf0d7a2d243bf82c68173013c1ca8af7003e013c31d8d5f01c60fcc18185fd2b92366c07e9477020e02e4104833915e63122083cd79057e3492071c04f17d902e60278b6e803f1e340278d510bfa244439a83490172007c6588119044a222462e8147121e352c5a28d8303e615ac0718d40803f013c05c83491aa2041c00f8b45042606146c18d410bfa244439a85e11486243c07185751a55084e5a283030b92352c4d6898f13721f7c2cd8216803f013c05c8d51003e360c02780b9069217f44888d252b16514434a8d4b1a56026c1614107809e02e41a48d510bfa244439a860504262d1408391cb030a05941dc83c51a9633c4179837313f6026c04e9463121d084e02780b9069217f44888d791a4a562ca288c2b0e2a1a546a58d2b013603e42248cc70c4e1282107cc3b188230b425e856882933d74b0040b9805e2b2c05c8d3080a30f94158404f8bfa014402787351b36286a071c5cd061d013e3c48051029206840278a13041e02ec50d80e307e6084c5828d1a8427084c2e6827e85630b74158404f8f120144071804f157a0fcc50d404f80a2052429381a10e92346c180804f14120824364430180a2346c0a481a10602282410488fa86030c0c0288c911a36038c50d83f30a4e1d24a9785a504e651dc11782430e7e4a92158c22f04e21d8c20482f306de56743b7883a84ff15842644253877657ea071c05101c5041e34382091689014608380511b360e54129425f87160c2a129c107067a0524083805104a6149c4db8b8a84a70cf4a0e83bd08222c9c104896511c10146083805101fa05240838051072a54bc158830104a61ccc5728ae70aae1ccc2f4852709b609fa129c10704be2cb4083805106020524a9782b10a4e2e2c218833906d6094a180d52f11c10ac6593820911c10146083825f072a014212fd0f5041d014608381490bd2097c6af80512b921d2c158845f0e2e2ac42af827f15650ac63a58ae514f62a7c1588aa880a3097c0838d5f07e6149ca3b874906020ce400280510a4e1d240028af306390c060a4830117460824595430182920c021d5c22f17190c061d5820916462c6c1808b348757149c3a48bb1172a2e3439f822f05ba)))) (q (q (ReplayFast.packedGroup 6 0x37406d893f09890dee5a1843916d90b7e1c594c6842725fc71d408d811a2faa065c2df16ea371404680cb15fa0426080837881970234103849d19ca290468d8397071e1a0c928408d9b8a36142ac84d90196023416f841d0a4e04243c08213029e17741fc8d9d1b661c54a2d869503f102360658bf31b8a2bf404686c7026a04f41bd89ba8873135421c42df839e135416f4439819610e467285e516e910e6293841d06060b7c0eb8a7685bf0b7c21c81d88bcb31dc0ec44d5811a2dd426a8c2b01f20de45f944d5883a0612261c78117e10dde672810316c9023606582df011a105c4e48b74811b0b7c0468d1b16ea0ddc0b985671b8a1cfc2938749083a26941d088f327350b7e3c08dd8819700e42f6408d811a00e43c085e4811b1074046841716ea27240c2408d95ea149c68d878116ea32446ec87490bbe2d34a288c4f01360f7416f808d11aa33940f280cb2a5a01d4648873f0dae18e2245c5dd2a4110a62fa858115d5053e2ee8a62823b00e43be83e0803f122c36e811d0072007c04281a9035e06cc3c18413118a10a40ff814f1255007e39a811d0dba09ec209895d03f6135426180e901ce033c00f86d727a2421c23d93b5196a4fba2b4d09327be11ec9e2448b8dba047401c848b12ba1e0a245c27b023a00e439a841303f657242188a850efa06842458ce30ad11cd636e811d0e69130e26184c70ba104763c5811c8eb31b0468546c98d92363c82e46c990be121c24093448d57417c9ac848126c90476189811d251e0c4c3648af50dba0f6c36b87490d5610ee21d8d50823b160408e474b8986131c696427bab620c4c3a5411d82ca483c0a9811d04f6031c27184c5073e06ea356c683272d045e35685f70bbe217408b892b146d1d2e3c58d2a8e2f424c0c491a28627357c36486dd0e2e1df4189471795ea1b2436e86d70d061c5a399c007155d1c5e17293708df71df46cf46d9aaea262a364c6c91abe2bd43be8c928d931e2c57a8c6c8d8f08441ef89808d5f1df46ac46ab8d06502a352c58102391a762698c1e8d27053408895c4828f03e40a346878bea163232ecc4f0efa31420cdce41033655120f9c1f3187d18de31b8bff0d3e31ea31bc6990d2e2fe20c7c443031e3944805418f831e45148a042318c6e08c434d86ae846308c46ce463b962e1a645ad462794b62e0434c8bd68c3f23fc5ea429596320a545ac4605a48a44740f591dc86e30dc4179872318210f5e32686530e0901c61fa83d7133e01c40578534885b3a1c21645e1aa52540a2e4c441048617222bbd0cd23221fe40e8856a8327064c4e786e9280514d61dd8e6a80b3069c02c44fd81060942216c9c50bc1092e20a8743049501562a983f90eee1c54a2d869509fa015469f8d471a6a353426c81f91a4d109e2e789a283f3123c2e784490976268a02ac55307f2357c02a81d90736570c21684111b8a109c6e78bf31a3637340fc442797ba362c6b48da91a12173c22484d9084e14d227ec55307f21ddc38a945b0d2a17d42c081d90c2612e4a488d3f1a8e34d469385cf089255b4437888f1d9a13f45a180f9058d007e00f85768a8f007c2a34039803e00e20ecc01f03b1134600f84d08c07007c5874601803e2a322ffc01f19a517f600f91de8bf7007c56045ed803e1de210fc01f043d17a600f8bfc8bcb007c6e945e1803e365a2e8c01f1b11173600f8db68b97007c67f45c9803e33ba2c9c01f1a2d161600f8d448aeb007c6e0456d803e310a2b5c01f16d515a600f8dc88ac3007c6e5421d803e08722afc01f17a5155e00f8b9e8a63007c5de4511803e34ca27fc01f1989136e00f8cd88993007c65644c1803e2be225ec01f170d12d600f8c1c8957007c5b8448b803e36b222fc01f16bd117600f8d068883007c634443d803e333221ac01f1afd100e00f8d528803007c5f743f3803e37521f8c01f1b310f8600f8dd687a7007c6254315803e360217ecd7102360bf42c180a7062a13140db43b3a7f64cdc09243b18016005c50143ab803e0764108820515122ed425f8bbe87532d0c1058b10872b0d141a4c3490f022d121a4c21106910dbe3c0878b16e506160c28212869308145e043459ab2082c1088b1281f7003400580fb01a90cf63248b9686731da43b58026863b0ee45e1430b80da11d2180ce6d051a0a3c85842c78bbe2b820fac01f03e90afe3d3829a856f31e46b1843d1ad50a268b894872a3e545c0db421581ba3e920ebc01f03ae085401c87811b9108560eb8215052e191c15f421583ae2dbc5f682070f1636ac6e784d32a02160c6be8dbd1b2a20fc25541d7803e07d4084c10903ae1e2c9478931042a0adc3238781061508565ba87810c8e2dda0ebc109251e1d2457a86ad03ae1b74a4386d719420b1c62c41d799ca191c10a41098f160424144831d03ae2fcc144831d03ae101c10383d283af0e1418095010b06075a180c4d3070a081c24e95010b0635d46d38461053a364c18084bb103e499218ecb752a022d8c2a9858316a62da45ae84610b9e112425d86c71456122a187c073168d0a265958ce5174654041038ccf0aa6160c6608cd708c213641448c59103e0b9c91d4289840e17c414e845d0eae14c43f641098f16042414482978f023742144c01f02121e046eb8781051204245bb82971bb20c2e2fb928f09a6098468e86931b8d) (ReplayFast.packedGroup 6 0x69c06694a32a020d5434186b902e20bec14d80fd004105c6a808af506ba2ca40b8820d08b10316208842f04560ef4a7294570052031426987290d061ae40db85810b06207c13f82fb06bb083422a427f89a61a0ca488af505360d72062c431082208ac30a8583036603a47f080e70b02207c003945729ca08dca328af500522a140628de70f6619ac17d829b12ee4582062c81f0822001c21783bd05a6134423386311c661af4477827f0dfe371c3b7874f01891bfe27a874f0e421c6c42991ef027e336a318c6bd0e7a23ba1aad48329090d2e58d80ff040a2dea0bbc34b02fa05dc8ad434ba36206248a343058dce481a17dc46505f652443b442fb8dda4f749e1847b212108ae20880290e6503f655f8902805b1df45fa402988222bb401682fb28ae0c14ae4946529ca10c4217835506ae0d2c1de83bf07820b4c407866d005217d43a086e10f8e134c34089890e0900a616880c905a62bd40ec89630dfe00a45cd80db0c2a184c1b385a90bb618c435e80fd04560a6c48b827f040a1c743908b66845745548a9825722a100a616982d112c61bfc0ec866d15ea0414014881d0d721bd437989890e8a08ac2a083d709a31da414d94ba80530b4c16889630dfe076408280c90cda2bd43b886dd09a61c1430980e92a7a527c2ed80b5005203f4719829b0f3a38cc8ae84d122b11dc616982d112c61bfc57a886b25d6510c59485410a7211542e1860b0ed21b4414d91608e2305f480346ff825a11c48de46e18c4a589a2aec71d0e42370a182c30508222bb4a328b2a860b104417d842f077a203c2188399039e515c57a8aed19ce2ae4182812d19ae1c6c41840cf805a10440678e671992215c4ca431780720f82016c02d05f700e418b83e0805b1044a2b855d0e221574208945715ea2fd4576843107321044a2b855d0dc2524417d86ff0ee2339ca48841128ae55dca0e823707b2528c2a9820506d603fc3d18c471af608bc03f9151005a407a3d1c13b298e067462883ad0fae08bca40477188620e6420894570aba2bfa37fc1cf29224b8435e812d03b20814002877119aa040437f477181fe1bfe3a791648dc310c42ae841128ae0e6437f86e10e231044a328b768dff1044a2b8afe8dc31044a2b855d15ea1b841028bf48dc3073c218841128ae157436e868307322bb46c3835d0dc24b84096916101fe040466a435da4820d7437692868dc310c436e868324820e6417d92750dd24a245a3926908ee11fc92e8711205d157621883990aba1df4a4882fb01ca22ac073455d95da10c41cc855d1056076406683048bf34dbc370937086bb1044a2b84d306b90bee06687bf05f5156e2ee8038860b53945948af506d617e436e84d3294608dc2a9881f0ee203fc1828bed171a2f7c5e6822f0dfd0c1638e80ff0bb20814182855b0fc2328c62447719746333c66e8cc1040a04ec03f846123621e8c81446ff80fe11848b6802d207517e63be94a319ca373c5f9855301fe04ec1028d90862f10c41cc84c115da10c4104855d0bb20fac1b5883301fe1cec3f087e71052239438e85f9062e1dc41e9822d0d2a1bfa067c0cf077a5072415c55d086220ac416857515da1db42ff86bd039e0e64096810122ca20ce20a8205085e0ef420080cf882a033c4628353132920b64158aed0eda10c435e855d039e0e640968af529ca20b441880ff22ca08143be9491171a08dc4c648318eda1af4418810119ad20c68b28205174520b657a882b0aba2bb43b6827f040a1d3c002482b88620e640ec4813ab0218522aec60f0aba1df45ba455d95da204ca7284d3046e183c58d855d00022d8c5ae84bb16a508de11b94ef008203a2412c43f010d205e0e695029027183c2554203a5de080c94142fb88620e6457695a7019a0bea180c3011e3d20469ce92f304c64dba407c4152a450bee20a82fa901b19a45a8480b8ece06122b9c80514a115562b98d74826704cc2aa8b24900b18bc026941886ef339407f83768ff3465c8cf847923211fce22a957513ed1fc60808d2e833306640c5818d272d06668cf8199230d1f8e9f193f308ee4f222bcc60b0a7d10169bf938908f641aa1d7c403080a0782136c5d7075d08ce1fa826d046615e415447bb8dae0f6c89c87bb17811e0e846876b0b4211f483d45a1891216823b5d08327d212049e646c18ed636721d4c78307521f6c3608b0104162c723c1c783040a084454486c1171d12fe5dc8211161506460c88b0704222ed21d5c3ab07521f6c25f8b0704162ce23edcb0904162cea3eac175240d0f6e1ed8d568f1b1f54092820b07b61e323eac7d5033205fc90047d5a73206048f347d18b5233ca3d6d1e502ea461a0bdce4702f655923d3d17503a242ea294c5290a5648223d1c43f2a091e768db903102ee458a3cac13b1aa11e3e341890486df08441b7478d8f062d0a3c4c3a90f0708441028bbe8323082c0c84329874a0ca20c8c205167105ee0c6819720090416726810502f605dc0c891b282f740b40bd900a8eff032c6dc47798cae11423b5cc7d0d8236323b4ccbb0ed2121423b907a8ed341cc23f93a689871e2c26143db87b631b23afc92b2a591cd605e8bb305e909161e882448d8f06cc30a463983ae254a2f6c9491199149e02d959a8933126424a90cc87ab2e0c1ea93968953052c25444d58b020dea24ec083010a)) (q (ReplayFast.packedGroup 6 0x187433d46ff807215749fa85f50d47282c35146e58c5e00e42ae93f50afa207c35146d1824a04ec3e1462f8c5e02a407446a38d060a6a317c62f01aa01cc2ae829b0d0f00e49fa86828d0b007400b80d48c5f264c01c4443836a07644ab84428ba716e424980f7064e35da2cdc0af292603422aec55d0ac3156c1fe87768abb195c07480af08b105860b081088aab1e2c3ca8bc08a37131c08444fba7221b949cf44e38202352a065c43b0196373a231c77f1a8d11862a1829a887350ec3bc8458886b16e4271809900450676692819c860b0c148ed440588ca04221ebc65329850ef62308108876f081407f840b02723854b034373ab724a1a1b1c567145104ce0b9813285171d8414590b3051a4342145c28b051e4b621adca6501fe3ada195c393071e0df455d4315880a1a14833847f26f901fe03f810881fb03f408442b787ae116a067c2b7019e0ef4a6e40cf856e033c1ad42b795ea07d214dc76902110a0e2f1810884f7112408441c58af6042621a81091a550676a2e812c8213042423181090536104c19581650e65042618a819d0bb6042413d9568833b04241b98d5f038904261b9819d02121a1c5a982b70506175c5328cc0856f0adc21c831485bf03fc16f42b786e604243438b53056e1cec53285d71ac10ade660819d86562b745e682b7033a0716084868716a607146c342b7862a17746cd91ab0ac255fc15b9490838b24546ba419da3560d8c2b04109821206746af8bcc833b0c5408480090e2a1f8444787dd282a0cac3438b53038a222456e8d750aaa04042e984fb0b3652b40ce41c5838a33020ced1ab19f504260ce8109062906760ce8373038a1a1c5a98bcd1b0e33046ba83eb23560edc67d419d86e61f843ec83150bee146c30986150bb6154c18a8645026a0cac3438b530b16059467d837f033a04046ba451b862a09ee13d949086e70cac0ec436396520c520e2c31502120c54181832b0d0e04b40e283630eda1af438e916486c70d8c20794571b0d0d8e3518cfb05e61a1c5a983e306061f84414831506560dcc4348363038a15746b943638d4633ec18a83030fc220a43ec832b0d0e2d4c2ed81d901fe0d8c48e8715001235ec2fa857d0c5e1374a0c88050ae6193428d85490252188c2ac8ec90e551a8e67d87e110520cac3438b530e3a0d8c56e432ba1ea0cac4ae829b062a10a459486a30d7a1cf4341928a8d470c5421883990da21584351829a8da3270418a46a3882617dc710950082132ca40844687886a1a8c14d9143062a1a1c4f08d268d4710d46958687062a52442ef94652afe103c2b046938dda4902343c43504f60a6cad28d2b179a366c15b44358f1610d45a581090d0e361221ac039086915662ac875b0e9e4ffa2acd40d0eaa4ff221ac781086913663a791a688732ca450e856086f3160ca80428399663dac6ae41c581f25014368410989b234ac5a58d7d05062b7421c8b5309b234ac2318379021227146b141098ab233041bc831502122f342b387e10fb2071448e81351c5633ea2acc379062a17741ef83f911121ddc6ba87150ba63974756437981fe04042ac41098f020de40848d8701fe15666ba88891981136621c8b531afa0a0c56e856708c60c5426c8cc101fe0f8c1c58559179a04eca638a291b220eb43eb8d87104e157671f80088ab30a0c56e84d919820e2c21c8b5301fe35f42b38463062a357c322855d1b0d136623191ab0ac1118e1418add062a0a6c21c8b53042234ac13d94912ad21a8c30a428385060cae231829b0655118e18a91431abe104c5a98d872aee30b449894411ac635d4abd8cc0865757242b042838dfe361c69583151afa10e45a986930ac24a3c5e6840707be075c17b839707f2118c6ba855909b20cac62a83f9062a17749fa8777185a358c6618a1f05061f7409a89be8dff1e0469546939a560c5414d85f704f61bfc6c24439862a073c6be86930536450c2fb8d2b04f610e437fc58d16951a4e2b083150bbe35f43498d2b22862eac14d8bcd01f2570456e802918f20e4ca604693862a177c6be8b4b07fe16645e6869315ba2d34a1382fd185630b46608d751ac603e439085cf154255c4ad746939d060de22cfc10503b1063e221818f02fe167a318c63123351a3e2d98610871b0e341c384c88c63465c23b919083332eec1028b3e830f06640c342a385464d6213ec4930d1e09f22d0c4592c42115a2b0c749000a35f439f8cfa85474d9423c934a83b70a8c1f7941d03c20fbc55e859307de10bc218839b06d65074a978abd078a0f0c01c84ab080208242a3813707c20fac2ec82f30e3a2bec05e956b0aea15842bf86931c6e076c8879111039a1c2c3aa911283b70f1406881db29ee0c720edc09b03de388c07c8f5503b5157609a8d9089a3157467244678b0206da1aece25291d01c6366807086b710444b24355863a0b42137c2b505c609346fc42418816070c1ad826f04810bee03187ce85870e2c672427f8b2a03fc61c420d8e920b0a0b8c08300b103f63b585a10f050316014841128ca539421783bd0456031407e8111023e129c7868a310f4903f6a72841128ae10c4217822b018a06c4a8086b90d06001c8e681ad077a519457a80290f2e545c3da835505f60a6c4b38b1b180230944348c0c818b10c4208842f04560ef4a72945715ea00a40628f0f0356) (q (ReplayFast.packedGroup 6 0x95c97a419787fa004c025818701e2043c29241118af649f2087c03f01ba020c090811112da251410a40f1830e012c0a889db0072004c1fe818f01b60374046810909722d349fa855b019216cc04c945b036a020c0d6849d021e03c410a81d7078a09d41ed88f50dae0d8469b819708924e0c9a7825d263106d61fe855b0072004c3bb8187009605444ed818f01ba01f40468109169a4fd40ec812d064a0c9ca4986d70f1a0b3c940926108f249b20c3c0390ab654840c3419798ce2ee42788d38830f061c02580130072156c30885b3093a0ff43bb85b1032e052c0d3818f01ba02340848b4d27ea1a0c3a482a30ff208340da800505da10ea0dac749036a07e420f843b279211e49f141f9844a4e020cbc083010a06e44f48058830f00e49fa8683032e07e40ec808d074a061a0cbc1f90072004c0ec804b0ab618442fb80db02124fd400886d70d06065a0fcc0390096156c30885f703ab01a441241b58e9243549ff81d10175065e2bd83b2831f010c21c407180d2393c96681688097012c038818f2a165814ab0418f8ab60ff401c8071031e05bc492810927ea0ca20b7c1bd02de07620c7c04b00e200e4009855b07fa1d9c304945b0eee1a543548053012e170c28594b52596139c07981b5031e0762025c0710072004c5a6855b07fa1d9c2fa81510b0215f4a2d877703b21a5435480530e56025c2bc818f0ff604ac057804b05520f144dd4151891600e2038c55b07fa01c43bb409181e603d413b4071811a00e408493f50ab60ff403881f906360bbc392872d03aa17d42fb945b1122054413a8091053e037c252859b08720ca20a8c5f70bea04245a6892d0a3a012c0cb8017022203bca4381d90bc61eac36487890cca0542025c04b0b3601120cbc5f5125a17dc5a6812903ae0d1c505881f032e355a18dc55b07fa1ac4a2d42ef8ab600e41fe87f300e24fd40ea85f506364b7419282ef068f0424194c6830bc50c6e084867b08da178a177d17104ef06dc2cf41f98b62075603880c995d600e2038c08d0072004c08493f50ab60ff43b38609141a516c34a86a90d62014c04b850b296a01c439b9553112209d40ea83230552036438c80c90b021d24341878f08ca109421d891e812f27cc249809701bd01c62ad83fd002600e4a2d869500a61824046876700e20f2c1e2827704f20914048850b296a4b2c06f81ff12fa1a1427385810a720da41d241cb951208140fc84be80e3156c1fe80130072516c34a80530d621aa45068609011a4fd43b380710b021cac0e580af01b227cc15281ef114a170c2bc962300f6242c1a3831b0651072e2ad83fd002600e4a2d869500a61aa430487670552037c191890b12be170a038c6d7021201c42528683120a11942b4842507b501c634a805301b227cc03881fd0b86030e28594b5259501c634a8053015227cc2e1850b296a162c2738737002e0e5c20d8070811b00e40098b4d27ea156c1fe9491018a357c26780090862515c36b86b1078a0f1c4968059011a02bc06c89f3018610a41cd81970c12160c68c41978d0604242f19171032e1b9c3d441978d06042436b90930e720eca061d457081e0f1c0048d5f0212076406186110bea05ac08283250252005ca4387ab0d9205463738151032e060480c4151a40205f484740c3801204243b386090a16162cb11868308ca1b9c2b4408d87fa004c01c80090862515c1e28059018a357c15480df0646034456b405981ba10cc15440138072004c06180590d8e10c202cc05900724fd43418109011a054417686d707b61d2c9f741518dae4d7c9b884c70d81016600980c300724fd4341855b119a547c22183fd0fe604240418085011a007c5a680c502a200740e587490fc610ec05d81d7136a01640d4953f019716c430940598d06042404187d105de016410383d48187114423082750ece0ff41d080c30d2a014c3b2803903b22d349fa88890fca1a0c065925088c3114401c83a103b202349fa86d711121f941d3868309f511461d083ab8862515c44484ea8743156c4098038859f1b44167438f801e005c043415183de129c07240cb83b2033c13a876507560e4c9c8408d811a05441d0858b150600e2046c0390ab6184c01c93f50742004c0a881b3086215843fe86830212156c466951f01964a3c5a684d50352020c0d7808507fa16c44f4956328b607bc1548f8300aa02341c79250811b081c04640cb8e92032c3f143a188861a1c1d04443ab6e00e21d0c1d900724b840098b4d27ea156c1fe87770c2a2224a84851319ca0424a8f863101fe2dd21a0c4e316890b3e1ed87c3024a57d43f687d9033f159c1c8819e8027004c0a8c6150071004e00980e6819b19dc335829a81931ac41fe801102a20ca2009c55d00724fd42ad89b3002623343514013802618bc06680c900720314067855d0046072c16783a112ae110c0b58543062b0c5408442cf8c5e033406480230dfe1b9436683fd04ea156c3b3899f136a0b3c1a0872b0b150d0631781cb0dca032413a80cf0aba00e49fa83fd0c4618ac354845105562eb42e9816b0cfa1182009c6ff0dca18bc06686cd019209d40678039169a156c1fe8767068204b407d89b50046004caed85c309261a2c22885d305550d0637f86e50c5e0334064855d00722d349fa855b0ece233408780e9141602bc14d83411142) (ReplayFast.packedGroup 6 0x119609286d716f24da2230c5db2b1d0d3625388008517106c2248be0832717d40c994d6839b4d2c9ac83b326c905c6052815f835a177ca0883bb11ae06cc06e80a70fa205c2069c0a5034e06cc0d685f703fe0f0ca96808501b624ac3e880f6814b02941cc81f4814b06cc01c81f503b60e6c5cd815f014a1af42ff80d327fa20bc23040d38892106c2e640a582be07d41cd81db034e06cc0d68973039a0294145951f099a034a145c1ad036602940428e410c421162069cb9b0f922e6ca5d828b04060f3450080db135223141a680d308361e9c2b5434da39242dc97992b10a560a3c2b640d381a6095c20d95b921820a442b64203a6b24c7c12b92d6839b057c0fa839b03b62e6c01c80830366073440b8e4108ea1f24101828b81ba035c5008061079a4d6412b931e840707d40ed839b173600e40e68e41102e52ec0d987c902be522c041847512e602140d381ad2a92016c2bb856d09b60ecc28b415f83ea0e6c0ed8b9b0072020c0d381b3035a0d34101828b08ca057c0e68469290a196a234c1cd29ce018c2a644658d7a17fc9b9897525ed0a2e5cd8039102e11942ff82cf051611e2232c4cd01490a2e3418b9b00721af42ff8461030e0ecc23286f929120a2c1e94465828a4f4a230d2ef265e095c9b542038366020c0d3834d03ea25741cd81db173600e404281ad01ba035c232846908ee11845cd8985014a17fc97d820327a6061c9ec4203876604448fc8203225911de0d981f503b60e6c5cd8083034e0d3406e81ad010a1194234803908f6261423b80a50bfe4edc1e693be88f706cc0fa81db07362e6c04181a7069a03740d6808508ca11842344479a5a24d4412b931a88ef261405285ff25f64eb2234c7c91402061c22844659fc2116432b815f89ba147c2d3815e88c3069c0d9871e88a34c5c9a58257259d04262468108889b121c084444b89760422224c56f0211110e24281088873112c08444338aca042220dc56302110ff6240810887ab11fc08443cd88fa04221e5c47b02110ece23c8108822311dc084405b8222016a1d8c5810bd90e862f9873487071a7425a437787f60ec21b4c1330ea10d867f086d8868f0fdc226433d82e61f9208bc10d022d0cbe20e81d686534b1c1e643278de60cf218dc55b0e610c4e2c6803885df240401c42d7aa0200e2167c64d29850aa6189811c829f053c01c42a38c8e00e213cc55b2bbd02ce05780b284930f943c342258212089469b82d51a8212ec3fb8c6c844b0b540848215044a1fdc25d82458f02367a112c781192508563c08db4841b177c46b803f115107e600886b68397547cb028160836b005c1244197871e3d9a0c9c5db04ce1374a0c86730a3a52140059548831f0424364929d0d55061e241810882f30b9c17185e882a315c40844129a8b611a43b9406f80de305a088c52923fe14bc9ff410f8f1630841178cb081e307642c1929c811b1224084406b823a0fca02dd1f327ae14b49f140598c4e187a02ad16f065e38c4283872f08b2275ca0f404b832617e44e740138536440c38140118072156c02580112a3e17d430880390026012c00880630c4218b4a8f806d01ba4cb42ad83fd0ece14dc2c0857d0eee09e439b8e49010d00461fe80390026012c2ad876700d61824a2d87770d6201642c180110106021410a8737048a13944a2401180722d34009808d0096037406d806b021e01640d981af03524fd43418011267e49448f29121219207ac2128b02802301ac1fe855b002600e49fa804b00b21a0c0d4858303661604087945b0d621aa40c780db011a015421180f1002210ec3a4805b241103c6009803900d60ff42ad93f500960164341808d031e516c35486b10366160c0d480550846043c06d87ba80b72e0c0f5912308460df44d040558eee1c9c920925d236a108402a89030d4e249c1b289b1000901661fe855b007201ac3bb804b169a01642898f2f0a4901663b383fd0ab600e49fa80130096037403586090eee516c354868303b24cb406d805b0a06142c2be82450926016400e807102a204a202dc76707fa156c01c93f50026012c03586090eee516c3548683021e1a542a9808d169a03c439887270b16044402d81d9030e05460a8916102f246d202dc0390026156c1fe806b28b61aa430487670e564fd402580dd0d06043c99692cb1cde1514122805b1fd1061e0ec871501b604240948059048a1b5c26b818703221e241d481cb046a4dc41768b02830f4a248b090ef24d2240c25882d6822300e4009855b07fa01aca2d86a90c121d9c2c5872b27ea012c3bb868303b2043c06d808d04ea004402c8e6f065604a2078c3fd0ab600e49fa8013009603743bb945b0d061ac406d80f104ea0aa4446874d05a903c6088803903b2043c0468b4d27ea03c20a8c18b02fe452a094c7ad24a1044604683a681e31b5c08880f1267d044636b81112512062c8d141118dae0f6c1d4838312063392087c3fd002600e403586090096037406d910703fa0f146b282a881e3461c9cf86e706ed01ae009804b01b6037401c818702a201ac2fb9107082e266a035c1510096061c01f803900260ff40c780db01ba02340848b4d27ea276c078810f03b2065c00b806b02521a0c72581b50552501c0888011065607e49cb41118dae1e3408841b582121a0c1518275053e1b5c08883a92666))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c58d8211040a093a289d3912702110c837450ba8a21ae21d6c44324b90d8e8fd844323d10b7e2ef81e484bf081409d85f10ace0b7c07f838b06c6097c1d687d70e9e436a283c6af177d13ee3c58bc089e30a0ca1d84da89d71b842ac44e389c6306c20d956489c7138cab2822f25ae0ff482042cb89d6448a10ec1eb05961fd410e44eb9fda0f2c89344e5a3d247cc1e5901489c7339434d8ca487bf0f7c9e9908907964eda270d3ed0886424209fc13f0e7e48220dfc5f509e606fc33f44dba1224fe41fe93dc86db136c1b688e289b7346c52a8d010d32303a256d091278611349fc424f96fa093c5df408d888602349de448d821a235a1afc35f2785117e47e822901a50f7e1ef93ad07aa41da1efc44308bd0f7602c820704890da61b4812d12a6462a1e7c3cf1b9d0a563118492848b0a5458d869b0c7505266ac8149048a307a1a0c79d068206240ba901686831c448a642458d321b146ce422587be0f7458d4171848a34da037d1ab02ca05c40ec84ad0ab60e5403740fb97ce08141058b3c80df01bc24685db098e182c25d91ab02e20764256855b01f6495c92c83d5204e136c8ac8341048a112c10a40fb891a131c30585db00de46ac0b881d9095a156c07d9265079640ac26d915d0682091413d87811b8d03ee24684c70bb601bc8d5817103b212b42ad8443022240a426d915b01f649ac24a82450fe211f207dc4c700de123430585db097612d42ad91ab02ca169c2d483270c92221c34085510cd61ecca8280fb0449136e0b8848d0bb612b479787fe80df131c2a1848d0c1605940b8806f00da021c006803d09b60392037c4c70a861504246860b02ca169c2d480e901ce01bc04784db90c6092e12580d489ab2a243ed44c7891a46ac2ad8615097f134c0c244bb9fc223f40744171891a16040ac839702e206ea25ad27524ba044493444ad8bbe12362ad91ab1221122e2c2827b0a210d7e1d993dc835b175c50f8bc9035909ce1af827289130aa40b542e985d208bc0334487902a1c741044485871a2862241d143080112062568ad088ff105413a8ea2860f0c1c8ce447d967a09ec59c4355942209d41aa447ba266449c1d9912288f354a413943e184121c741f04477aaee0fbc1e289d288cb41e4088908088c34ee49ea83cb21150cb6196902e88bf41fc0889088844f089c0a74367807a010429a40f186ce03c218fc31f1a710f3e39f8d1a865b49741e59268863f09ec69642c181a21162033c067255e0b0481a83fd089a4ac418f92aa8583019c95782c125560ecc95884cd25510b060318669256103c63de836480cf4ac416092ab01e240d419683cf0002044495482cf0086160c2be806100ce021a1e7c32d070f134c341432d81e240d416092ab065a4aa408880010d061bdc37c80dd01b64ad495990af21ee126c25885d0865b03c4266903481e30b0495583cb255214848b580f10312484a078c1d901e20b0495583cb255232d4857852122d6484c0e8929d0afe4b942b583bd08bd03c616092ab07964aa4290916b2426062407842c1828a40d4160832d00010b0634184d3028a0b040009035065b110c18fd54325510b0634187c50dee4ad487b950b252a0b5416081e085f71e2c69b42e5aa3e282c07342df840a0b7a081c3e9045e0e1c08187232a2a0c7a15ec2e505f60af415c91d285f7438415d90e485cb473c8ee82c121c50a2e34f85d505162d540d6415182a201fc6ad428b87ce56ea0a1c14310fe31c414d423b919221fca7841ad813a1a7c25141a78b020cba05dc1b3034e029411d805b150a029402d83cf0d0606b4a0281a70c8a0e640d982fb051602ec0029209234e0b9406e80db21b244ec0e881eb16190b963e893f301a6061c9e440bb8d06501432280bb1b9e2fb46ca851b05ca4904196917a85cb0b941a6c0c519110cb606e80d706590a2e93e93ff233e02ec5f681d1266e035c86a4251878a3e9418e405b879e1a0c0d980a50c2a0a2c021805b014a06cc0d6808301ba23f422c916f055e18842dc84df098a0d3412894ba85170a2c1e7868285170a2c02d81b32a3e10d6934927d076649721e7c7af01490ec6a4781718b52252497d867e821f46440e890cc81a7010c157845680b705c405281a7036606b404280d305160cbc02d810f09a61f44a8f82af0c7223f435e82d785ae0ec49db83b327d50ec61e68111277d0b5e9ec93ad030e4f4a157c5db079d043e0d981a702e20214069828b065e061402dc2d700221a0c5cd951f055e016c370845906ba3084117810f19c90d7697692d707664b3a157cb9b0d060abc65542fbaa3e016a157cd4d289e306a069c39702e202940d380d305161d2415784d301b61a0c17d820701760dec176937485f71d2421d913b03d64822157c1b30c2a0292148c3f5055d0a2e0d981a7014a08ee2fa823b25f60d7211dc1b3034e02940c9c949291d034e1cb8083010a034c05281a7036606b414585f5043213141d884d301ba036c3418193086a406c2a682fb093a0d3478086210cc2119411d812516f22dfc95a93770522430a21ad2fb0a9213842dc84350cda0d340928b7926e10ec62fa87d111d20ec2145d51f072e1d2406980a5034e06cc14587d109a61a0c02d8bec8517021406980a5034e06cc0d6953f098a118414595010c2a0374234834d093a1192234c5ab0d1d) (ReplayFast.packedGroup 6 0x1dd4075905d2b261be44fc407582f2134c01c81cb005e02c409181d900fe134c0848075208a0b8c264812706c2122c8244075805e02c449d84b909a6048c0ec802f005601d408480b100fe05e40f1812706c2041c82b407585c6046403a853083c700ac0ec807f09a612e421e80eb0aae01d47f54109805e00ac058812302f20c0c06f80eb87f602c40688685140501d62f982e30a22123c05e807f057612dc3c983a110f60604433951b09160422017c4d3007205e409181e300ea00bc2698546805f00bc1f784d3024612ac0ec807f20420814a6e8400805f134c0bc812303b201fc0f1803900ea17ec255802f042217241d29046805f134c0bc812303b201fc0f1803900ea408c017902080eb076403f80ad00ea08248d588c720460b8c201407581d602b425581d9118e0ebc03a840283c7134c0bc81e083bb17cc10281391cfe52b20e5c217088105e60bc80db01ba0d520bcd4e502f2033c269812303b20084ab0860301620fec401889f27ca077a0bcc6f90dee512c16a80d9063904be13a893505a1048e26981db03e9047620f8928822b045418b411789a607d208ac4ab080208241db8592820f15d413d83f081db076c2c740c781ba077a056c1f5235602ae06781e1023a0fcca9782a107a60b740f2407581fe10b43ef884705b20b8c0f0405f92964cea017c2e30b9100ae015812f0bee177c08b88d7282202b405382b3020d00ae097802b22860b1c3c8811302460b7c0f1892b0ebe01c403a80e709a600bc1d286831cc900be01582c70246044c49581e30ebe01c416f8077134a162c0c7402b80be00ac0ec9143015600bc24240ab80be00ac05880cf005e05e4076402f816253bc05680cf2286177c2c8802f073a08ea02fc02b03b2450c06780ab00be0e340768179143102aea2888d70bbe17dc51b80c723520ee431e803f01d2134c8a181848057450c09785f70bbe00aca2891a911ae28dc1dc80c70c7a00fc25f80e8805704bc2ef80ad0b2200ac017c0d701ba0804a9688dd282100ae09780ad228616441ce8115019e02ac2ef802f03b20cf40e595bd0055072e8a181d9025e0cf41ce8115019e02ac2ef802f2a5a566c01541958396083a0c4c3a70a25045609785df022a16648d494110312037406b88dd2a5906268a1812f022a16641ce81d90bbe50448d4818901ce1ad40ca905502fa47520cac19502fe403a0c4c12f0bbe0454a0891a9014e02b431e83c9078a450c2cc839d019e02ac01781c901b254b4293832b1cd10456067812f0bbe02ac0179143077208044dd8115073a56f40ee8189116e036c73441158402031c1dc89bb07fe033c08a878502b602b410688d701d2526426981d90d721b5c03f8fe720ae4184831849b0d8107761ff85df005e0e74ade81d90312036c2698e690d7206541b69060831307640fd80e903ba06240ca818b1ff1062682a818922ed07ee06b88dd11ad07960858066825f00e48a1891082170f4c117820881db450c20140bf913a0ca40f280c70b4e0d1c056823e81572d3402fc3fb2a36532c4d380b10156169c2e281d9021604bc85e805f023a0fcc20b8165047e003c01f804d12da03a437c858703f60a0a02fc10b019e02ac05894cb2a36450c18b812f049a0e741c680f90b26017c2c284c90b921c8c1f28371262a1a544f2405f84de078202ec3fd0766408c92084cd247100d63cf8035207a0d7c02e936f266206a403493cb04ae4bca02ec035207a0d7c0d48671111a42d44084035a07a036c02e8671250e44dc902803502e602ec27e8e4113ba0ad419a821c806b036c89b80dd21ae4dbc44692f303b200d40bf91a10cbe4e7202ec0dd01b60d7c02e80bf035e4dbc998825d04ae4e743ff92f30642171c1bb819680bb017402f913680bb44a402e9320817f4f0c9b790d7226e4cc490291a1006e022415c822301da1e64a7f92872b7202fa10cd3c3141e4fb2031c0630c42547c0368041221608f404382190b0211a424e4381a7864f7408893ec86bf0d7c9fc420384064962154c2a9268d0de69a6935b07664d9a1a6c76f1ab10c3e9ae934f07664da216bcff1226a1134892420f841e4eca154d05b07964d5214bc42f101505060a08038841f4f3c1e59084840740ac1e5926483db409c1ea92568397072c08883d520e9072e9d4844320f9043622881110405016e2ef89a71892043402d82a91b2a36ac5f681ed069904366a8878b00b704346e784d300b605cc4d2858b0c29043602d817315aa354407bc2971b9e134c02d817312a1032e381830f0535016e0ec8dcf0bca032c02d80ad06f2016c05385df134e03dc0e58c97021a134c2ef89a7041e336c35e8dbb0e42147a02dc5df134e00bc02d41cb8bbe269c05381cb005e04320e5c4d302bf004c073410d8bbe269c0af84c5086204346158d59188e0e0466d40f789a6177c4d3951912c2016c687870480b7134c2ef89a7117e51440748d59188e336c02d83808197134c2f285df134e1db4065810d0236212435e851d014e131428f40cb89a6235c05680cb0b061f4415740cb8bbe50441dd88d7014e1db426985e510921af429084c50976072c0d480cb01ed072e0e582d68a43134c2ef89a70a3f039c25d83df00e60c3c40684748a3b046c07481af2a3e12ec16b41998332082c1088b0c852b03842848621052a0054a4245178322)) (q (ReplayFast.packedGroup 6 0x76e2fa80208397182401041c38afa00820e0c583004106e62c08020836f176c01041ad8bee00820d0c6130041064e3088020830f183401041798c1600820b3c5df004105661c38020826f18540104113889234e2076c021017603b40898261271212ec0c3937c822700842698683271503b6010805d01760f341d980ed09a6036c06e81130d064e02089c02111fa26a4266916f1ae20c0489082ad163643240d1952d2c2647940f5852b170903b601080bb04c212ec9bf405d81760214089805d249603b4927405d8042044c02e9267026e098493984bb0222496a09bc02109a60564266927c80bb0084089813709a601740ac84cd24d1017601084d300ba0564266916f04c6487a0acc683086904de0108261097604dc93283b324b104de1e6818724ad044e0a280210c2a0084a858063297503b61d992492aae4942063c1b9017606da05bc66100221f3204bc68b012d02b69e4909708864fca055cb290041029694390a909364972040c3c900560a5a035cb4d004101a6aa0802080cf2ed434b8bbe80bf19bc028d48500da07a2027c06901bd00e61f6833080430084035402985ce017a010c1f500a243d4010804f018e00a40fa80510042013c25585930156100418b90f5098204e42fe80390d7e04dc70a94ad0fd61fbc3f687df103620d4411809b265a03b40f080bd04860b2419f404f87da2f6a010c02907a607d402890f507da164c01c85fb004253640f0954704860b7497e402180520c5c1e981f500a2164c01c86bf0042567c0f082c51032236c4d583f0804300a41e981f500a243d4015804f0642019cb0f80c70056019cacf80e9010244f401040678b8237a4382404f8e2a00a42c980ab080207d402890f5098204e401c802b014a013c25594650c1e55cc0f095470226090c0d091cf1cde039a027c715014a019c01481f500a243d42fd85930156100418b84c102720fb4102804f05e20cc407c875b1b21013e01481f500a243d42fd831707d2130405584010bfa070c2c980390d7e1d8c02781e1058a09c4882404f840a0c5c1f485fd038607d43b18411048238543ee94ad1046013c3f540a580520c5c1f48593015610040fa805121ea130409c83ed0bfa070c3b182dd03c2183c25580c71c2a52b4b0387eb01f21f7c198882305e20a143cd4051805202ac20085fd0386164c0fa8317005608241798051095617641db84c10862076c1b583d3046e08bc033871d07ca1d8c41d8287049101461048029015610040e1859303ea0c5c30781e1014a076c02883d2814b00a40ac40398052164c0558401062e0294260813903ea00ac381870102b20fb40bc87332b3e0f140f0887f015a03940738065057a170403480c702ce51c401c8ba4815b07d439983c5098205642fd85930156100434a80b70342064c38a8323007212ac06383eb0bb21fa4056403980722694222854e8343164c260815903ea567c0f082430e660f14055840102720c844b491cf235a0b74063844507a5064eacf81e104861304ab9822d0b82587c07480c700fa02b413588090fd905e621881f482b32abc0fa40a5805202ac20085fd0386164c0fa802b0e021a5438183170ec643d421881db041202941e980e701d20f941798f6d0136014411781e1110210444f54127893e1c02014c1f5235607d4207802903c20824a3295c909560c5c26080c70e761f7409b9415024d031e26084ab0156031a093c0ab0b2a1002091c02b0e0a039c0748b1f01950466334886280431c14010957d297502ae08c80ab03e904666ff81f4822f5464075c04301d50456a798f890e09042e0168bf2818303042624109822a05640158683021217d42c08b291266523c0c983b108ce1e5c26387432a2e042a08ad55b0211038e340888701c5042ea428282821300e4ae48910820f17c471d40eb809203a2058c4b1251102b62058bfa80eb1774451402b89a600e4488807509a600ac08b80eb026e164c05695c9081e46ac0ec9465041212ac07f80b1040a09fa075c117021201d4269802b097203ac0ec813707e2175434f848f0216100409c811505ea12ac3f5886d094655b404d8be9020d042e20991430956001c04e848681d7102419a827107d21d8c01c843121ea0dac10480eb05e612ac4b984830bfe070c085883a822f042403a84d3007212e408b81d921ea078409b860f09560fc41f0848f2b19045e25c84d300ea042408b81e1019e100208bc11707e2123c09b411783c2183c25583f1022b08140d6410989a600ac1e940eb8382042407584ff00a2172a075c48f01d5042622e8051087903ae13882dd051502c62af84bd0e3a186203ac4d3062d00be06d85ea8057045c01584d3005e02b403a402f805e0fbc26981db021202c430781df01d60ddc29280de8213076c0ec83ef160a0452076c3ef04ea575c2088319292500be269802b2a1600ba03ac0cf0b4900be8d581db03b20fbca7294dd000e21fcade8c71078a037c49680b1065a031c255402b89a605e401780db01ba00ac255811703b60fbc0ec807529ba001c18e86f503c20194063c205080101d608b83ef005e0374128842e805700bc06e84d300720fec063802b12aa546c4d3803f089e021c2d485a700da0ddc48880ed23561dd42a4874903421804901402f82f2134c09181d900fe00bc058802b00ea2fa4076961f01be) (q (ReplayFast.packedGroup 6 0x4dc0e081d9077a49942258bd90722492c09d95f523621fb443087d9000a067c3a7844324de143c92b41a38896175c92c926507960d6a0cdc1c1042a2f7c008888911e608940c4cdab16c6333c12f81d882bb03140ae81d501cd061e0d68137034206dc2c541638c0e062202cc059040a091205cc1a90b8614fc07a80b882c330ac0f386b882b7355c108837a817301c449580b8807f276c36a803f02af105c0ad853282a74fc49e3811127c1029e00e80a704190536172829a820308140928be70202468a090c121205d05269a59365089a417a098c43f04ed04be035850a818f031c1ae818d03164e5c12b90b52655048693e844d24b9047e075943a8227544c44280e682130164105814881a702f416b40c7818e467a064c309060d007e0ed81b9003d031e8c883b3232d02a6156835912ce30da048c1b9022606e41908325072e02ec14585a9037e55943ad8162808b06e40ed801f01a609d4022407b8c6e323a022c1b9006604240159485016e01140558153029a00cc03b8055015200ac03d950b290a188405b823d0472011c06f831d025e034203dc1db0056521431080b708aa26f4256802b019208c2022c11f0066015406381bb00f652143398091008a0e7c11f80c501a1047e0ab80c700f6545a07ec14907ba52ea03dc0550066031c0dd80fd09e60484055846d103e4b8c31093e500560e7c03d81e8823702ac52f40fd8066015407380e902c201cc047822909750246144813103b602442a540d383c202a625d816081330ac46a3404d89b6165c37193df07fa424a019c0550506034c0198011009a357c6cd95c3042e0acc08d8adb018d013601980550506004407e802b013213c426d800d12f2012402680b72aea194c53380df037a42d435b868d11120e7c0fa834f05a613b204cc055050600cc00880d30d2a026406381bd0152392c21b827881530a0c8b780fd00560e7c0848353065e138a04cc519028100ce02a8283006605bc0dd80e10a3218844b78273033501ee2cb86d708361f0c9b88e2d25e900ce0c3803300aa0a0c1b0826f0b6206dc07e802b09e2136c08f8049244608cc90c403380aa0a0c0c3836104de16c48b780fd00561a54156803301b2553c02480a90cae510c157809928d6069403d88390ab1061e02a828322de03f401586b909b60614015839b03d2238c174865c8237213432180de81a701541418223050a046c4b982870f61015602a813681832de410382e71635026611482ae80c700441fc8f1680ab007c2d985a700aa037406d82f1018101560ac80630176007c218802b0106076ca4385a71aae075c02a8435084a0732031c02b0d06018a033c30f0dbe0de2031c0bb003e10c406e808501b600ac04181db035a16dc2da85b30b62018c05b947900ce034cb08863522163e0c389829f093a0264254953e81a700ac05b802f082a198ca3586b680cf194427540638176007c21880dd010a036c015808303b6521c0d685b30b4e16c403181cd11fa116402a80d305be35c4a21832f034620041ed86051781018e05d801f0862037404280db0056020c0ed9487035a16cc2d385b100ba23f48b7845900aa034c16f8d71055a510c19781a310022de41ed823480bb1bb41af401f8176020c00f805d2912542c031863480bb007c02e81870ab6098405d88630ce611e202ec145003f09bc09b80dd0056019c02e80bb11fa1ab410f80110862514434181cd21aa107c00f8d9d070602745a1401f8176019c09b802b11fa1ab402e821f0d06073420f80dd21aa036c23d94510862004400f93bb08fa07440f9919f27f6068ca2193371852093c9fc421f8176019c09b802b0d5a10c447e806702264eec02e88fd0226073420f8067026e037486a80db08f600ac0b980ed003e0a3c179821f11d62ed2179c49b06be3f7c17940ed81da351a147c06702264fec02e88fd039a107c09b80dd21aa036c23d802b003e16240f986b903a201ac23e41f3a7ae467c25881a3266e2eda089c159026d03b613d8d9c80cf019c076805d017609bc218842302260ef42248d4306fa0424676406781060214076813701ba027c0ac935900ce00ac05b89a904ba0bcc98f8655168101d613d93aa80cf03b402e813702b24d6406e80db005601d423d835f04de019c17980bb0dfa442c31086230cb224e49d390cf27c20a3c27781f280cf107c05d801100d62f1418e8d590402019c0f591f303464e9c867919703a211f2179c26306b901d613788fc804301d401042f1891a0082031c063004106fe0df802085c7517c01042df88be008207bc0f70041016e02d802085b3239c01042d192b600820d3c1a700410b263528020855f0abc01040d381a60082106c20d004101c60388020858f55bc01042c588d2008215ec5a100410aee2b98020818b031401042b9aafe0082159c42900410a862f28020852f1d7c010428ba91e0082130c26100410a1e17e8020850b1e84010427f9322008213ac933004109c6383802084cf099c010426fa5760082135c5bf004109464658020849337ec0104241a80a008211fc6450041002600480208477588c010422f930e0082116cc230041088e63b8020842f133c010420fa7ea0082104d1a900410806883802083f7253401041f5a51e00820f4d49100410796a96802083c7235c01041e1a5c200820efc2010041) (ReplayFast.packedGroup 6 0xac37681e9012710946ab407f81ba009404b8efd02b2500c9b786e703d2037401280971dfa0564a01936f084a01fc01583da80ff037404b8efd13b21a4404980d90056504c13e83b928b6061202bc129030900b612a8200804b056401281810b7a16ec07780dd01b200ac02b81d9032600b4196846f0a6e542c236948725c6207c316801700ca139c23883410d263242016c19300ae076401281810b7a16ec06e80d901da02ac11d853f03ca01fc1a0819d01e607a41b9802c81e703640f280ef01ba00ac07940ed8326015c012818101f603d40768773020204f2084c02b021201ac0c887890d2e0d12080c0d9086207a41178489069e05a4a32842f07de28c2076c5bd0b7603b207dc19300ae0764012818101ba01fc1a085050b1501fe06e807f01b2079401586ed03d21e240358d25021101fe82f817d23b5015e0128181032605cc07780dd01b200ac0dc80570c5a1c34387822d0ee60cb40c29445083a10c406281e9045e57240d5810080af06e40e080ef01ba036401592cb09ce079400b9487065a015c03f80f381e60b2c0f584e481e7130c283407f801e00740088d250169015e06e80ef065a03640f281b902e600ac20e80c503d2085cae4874901e61b5c07d4025830203bc06e80d9005602dc0c9815900fe107421880c503d208bca9a80250d720fbc217840f00ae05cc145822d03560924196810181e603ee11a810a81e71f0c092813f059613943ac821c80af00ac35c80af00d602dc06280d9045e07a40ac80ef01ba076435c83ef085e103c90b95350e8e015c055848908da0cb40858305040a04ec09c8b3080af485c2de85bb0c364b2c2c595db04760cb4182817502fa136480440258302064c0ac807f005602dc062953501b208bc0f484310b7a03bc06e801128ae00242078503296a1944aa9805703f605841cd8a3103b20934a42832d0202009458d40998c6607e490b407f805601fc008818480ff064c0c085bd01ba036401586b90186026461588f31af203cca5a86512aa6139c0dc81d900fe0e4c83740c3832616f42dd81df03fa030c3bb40ed8a061f0204cc0dd01de00ac05b8a31290a0cb40c981810b7a16ec04c80ab04de11c426f81d902d2047c0bb907a813306042dd8695032600ac35c80b71462521406e80ef065a16f426b80d9013612e407d828b0132061c18f813301d9061e15f81a7072e0be41fc831b2a8a1a2434682d52be504ce34a847d026609ec69883bd13ea32949ac86e706361a249ef413397ce34bc6a185d7077a3e7464d409981ba03bc196802b269606240c3809905da34e459e85d7026506266ce8c3705d634c469683bd274d061e2a9809b097212842e7886f111e13dc38a814f065e04cc69d8b3b13aa329a099c0dd01de036404d84b9091e3e1416593a71f0212bc42040fb8aa603bc04d802b097207642c584d501f606443c4853f0b9e09ec4f3848f10de109c447871509f2053c1a5813302ea0bac8eb40758056076407d811f03220ea403a418182ba014c34a815d077e516c1e3816b885e04f6015818481df553c7f0916f00922c7c31181b713b203bc0e58501027a05762e183c1010104f60e383bf07a204f4265411b805607a440585c30392071c3c440ef81ba32d408d8fe12a9e188c4ec80f703b201fc83d902f211a38147038433031a060480290150a1203bc0d681db02d605a402d811f235606d208dc11b1fc104f61558a3081ef070401940bd826e070407b83ab03c204f46d581e1026e07040c381b70342179c07b81d9027a2fb402d843106d603142a98b6f1912374410280bd081a07dc3f587df10461cec04d8cdd01d246ac03e81dd1a2904f60f081370382061c09e8bdf03c204dc0e080f703b204ec09e815d2356103c217946507b206220aec1e1026e07040c380f702ba0b943a4841923ee078409b81c1030e03dc0ae91fd07aa04440f081370382061c07b815d018a10c490491ef203a066c341413d83c204dc0e0818701ee05740ec82e5077a04f409d91b123e2081422581970e9247dc39f8d02832f078409b82e50382061c07b815d2356103c217946507de08dc3e591c2827b04dc1de81e10382061c07b815d03b20b940cb9465081e04f20cbc137077a07840e0818701ee057406282e5033e076409e91ab033247640be817520b2065c8bc413d8e922ec409e873f23ed066620795770331067e09b83bd03c207040c380f702ba076406282e524ca48ec8d8844b033255dc207842a83332e3416e8b9481ef068c09b88f3111200440f080f70382061c172855303b2067c69d8199167e34c460d8cab0bae112c04e838b06b6499485283cb0b5a49620cfc13703820764479888903c203dc0c38553033e13545db8b3b1a5a329c09d826c833f04dc47981c103b2222400881e101ee0b941de819f034a112c60c8b39194a0f9c12f41a5a4ca08145a241a3826e07040ec81e101ee35640d1818705ca35040b883bd089649941a4806b134a05c46108cb10d3e1c749e786cf27a5068e0f080f71aa1067e07b81370382061c5e0419b81d604dc123953d002a18ac2488b1f024d047e0cc83bd09a903de09b81c1030e07643c080f7041608445fa88f3162903de09b81c103b2061c1c887810f160b942a9819b033e03dc6e78dd116de2fb400888891892337414e8c890622047c0d18d94833f)))) (q (q (ReplayFast.packedGroup 6 0x19443a79408807f1b9c9ba936f0ca21d3c9b940339b1a09ec6d340318dbe1bb49b8401980ae00aca2186230c42189400b8025003200fc31086250e8a00ac31286210d0600c40198193009e0efc31180250a720574048895f0926037c00a808680670ee401594430c42005c2d4855b02ce05e402284350506073401986550d72036c0ec83ef07ea506ca35804d025a031c2a4403f83b61d1200cd57508ae00fc00780190121013e0dc87448063013c018816a80af1884028404f805600c44ef840f030900c631186210ab600c2026c01700ea240a022c03f00ba019a01fd29d11fa01340c740198a72139a00bc045002e00ac00c80432886116200cc04522de00fc03b8017004a00ac06f8963009e283402b86d308aa036400c4057804a037c00b802b008a45bc02b804f119e00fc50681411ace078c016807d03b20ab40f480cf01fa1e24943404f804a037c00b88cf00ae00b4022807d03b245bc0bd801700560114a2180e0808b005c01592eb007e00ac0128d9d00ee0114052842508464cfa022c017005600946ce8077007e0114016804f00ca06cc0ec805f0149019601580cf0dad017e00b803f005601dc016804f006a07a40848789002253b2027d2eb009d015e3cf8016808b005c022805f019e1e7c02b405f802e00ac36b4045805a005a01fc017005600be05b9478805b009402f4017805607a46ab802d0056056401f8051002e01f40ec916f03d23674012802f036e02ac0c981ad030a0044a28888906f61e246728c4f01fe259c04e8adb213500be8b7843711fa063caba8425003100b60158159007e014400b807d03b245bc01281791ace28340f1802d015655d4511836f003100b601280171ace078c50681cb02f200ac0ac803f00a201f40ec916f03d2162c1bd85010422006434a89a900a6025c0ae4019855a259c0a087811899005e01f805102b207a40158d9d00f601dc027801703b203dc0dc81b308c609ec4a3401782b200fc0288077009e036c00c807b039605e4012802b005e005c51b802d04222dd2017c15900ee07a4012802b005e10943c4812f28a204249b7402f82b200fc0288077009e036c00c82b52c22019200cc03f00a205640f4802b008a07a40158d5701b600fc028802b003201fc6d94019812600fc028807b02b2025401781b30032076204ac42308424902017d251084a4cfa00cc0d301b60b540b9888d0056367421c80cf007e05640f480250cbe42d401781e3082a1e24a3590ef243e42a48da91c10162088400c409381a6036c16a80cf007e014403d815903d20094015894b125206cc32f81d903c61e24934407f80fe109488a934509624d3a03fd26124ae12c4876404f865a1094202402d805a019200bc00b002e0a5c495804e80fb009401980f70372115422b86250c46003c273809080f705640f48025005610d4019828303b2036c02b807b1aad015e015803303b210d40f48025012a04bc3c44051804a014201fc02b03d202dc01f817900fa1884316805680fb00ac01281e9007e05e40e5807f0aa602dc31581591b3a07040e181d9012601f406d80b30926007403881e501da1e241bd85d7030a0b8c67282c306b503b6a288184816700fc05980d9805607040ec81c3039605e40f48025023614140f1815a8167056401f802b004a07a40bc81cb00fe02dc0528d9c812700940e184a5005607a4022c32d0126101201fc0450cea542c01580b70c420564019803f012a1154070845904a2010c0984095805600cc0ec81e9004a10d4077835e807f00ac022950b02b200cc0ec86750c4207a40128d57007e1154141843501b601ee10881df04122dd201fd50b0066094401f828301c2116413b8a7d02dd00fe0db81ad01b607f401f8071001e1164478404582b201ec15a804503b2025406d80b2812b00ac0ac807b056a01140ec80b70c42009406f809503920b0407940958c56009406f895f02b201ec15a80450c42025433c828308aa038422c80c104ee05bc1ab816c812b18ac01280df12be00ac0ac807b056a01140ec862103d2129404a80c108aa024c0a440c183b606dc26e815c812b07145294045805602dc31081e9004a05cc0198055094a11ac06f804505920a8406880d508b2025409081490522030403b407b82b207a403d8025006612942358045005602dc171818480f700ac05b862102b2076406c80db00f6033c07680f383d2009401584ad024203be3c49451021101ee06d802b016e18840f4802518d603bc256812104222c84035945100f503be06d80ed81c245bc0bd40dd838a076206cc2d501a700ac64840b3838a4462048c1cb02f200340058493013e057203fc62b0c42115422c8501001a002c4058493258501de0f4802b1aad00960158683004a072c0ed81ad01de037406c802b02920a0c090842508da4b8c40f80b7095a1bb40f48bbf1a7e31ac1ed80d2804b03bc06e802b004a05e403b8683024101de012815902f206dc0b3855b01de0374015828300fe02dc35c846d290a02bc00b807704ee04aca8b8091016501fe077817901ba12b40768148804b037406c802b004a276404b8efd0c66188c31582c500fe11bc403846d045a079413381d902521a0c0798185021607a4182817d03d63fb2079c02b120607a40c2407f81ba03bc015807f0d060cb203fc0dd01de0564202807f01db) (q (ReplayFast.packedGroup 6 0x111c0238a5907be13d46c94027805206c408880530372070401b80570042110c2238027186e004403580510bc20b6a014c057005100860d981a900423aa48ec91e304c609748e187b923a100860d98431035e07040dc817300be1894310864b1e460174032802122b649bc01d924a804306cc2188683010a06a40d78083038206e4a88817306ca094caf1806900420ad420a832f0c72087414984a72255019664c89a119fa0e14390938c80bb0cd44178ddd00b9017e34180090d961a0202ec05d06760cdc991405d8a464c3a02bc1b90382014c01b8111092a125c13d800b24d643440d480d723ea079489481eb17cd014e08881c10372014c28d844b04f6015c0d98083035210c4231805900ba1924071831f1a0a0dd4494405d88624d64934811d063d01660049513168e1c0a02bc447037200240738057022601cc23a80cb016d015e223804508860444814842500120a6c324805304f6112c0e081b9063e3684ae48887083200ba029c1b9088e110c02c800901ce014c089804501d2044422186490b821a0481d866b00ad016608881b90366021402e805900120044ad582e526b24b5c131938a80bb06cc014c431022206e4004811300b2004461b80291a6d0166218817080af095c82540538012417c06586f11b39014600481b9029a002c24a81a70886044400480e9013606e40898053042e10c402881b11ffd014e23e8d311a5e27d465240518d7a246c1ef404f8012059c0d0404d8e9e00ba025c04b0222110c834404ba0ce0f549be4045808a04442219058808b415c1ea93448087011400480430096039c881829b0012010c02586dd01d6510c22d4045809a01140048043070240f4025404d808a0b3c02686f126dd013600493ec808b1bac0048045059e1bb49af40458012010c02580450dde4d2c088903d26b1011602186ed0039010e36e8682807f002405e400b807e002c0048195017a045a01fc009001642449f683d527b9002e004803f09c2002a01fc0092a1619a4005803f08864c9c12d86810c9e000201fcc271fde440c380868280170134022808b00164f0cb02882100124ecc01f808c8017297c0ed8043057a003400594851246188422a8515057501367e68f8b0c9a18a201fc1b9007e0762022d0752a864242021c2950f2d00fe8f5925f02fa41d201bc00905c900d68cb8111232100c6230802f88ca110c1ea93ae805b002405e84ba803b00249af40198d06002405e9443001e007414d86570032050415c81850b16002414d8657017a00ac3108625001e013c38495c909a20f3ca06402b8a7a193c14d4027a0b241f4146903a804b08546a04019836e3f8200bc0091e021c0a007c1370013006400b80250056003c004814500a2129481e801f016e070c06e85968013003c00b802b0012133402189a908b2510c00e4009805e0024015803f002d00260158683005a014c00c80ab001e036c0db80f7001206b40ef8201082e07f40c9808102da320459b80b88013005c0178903006200ac00c80f703b2009409780b7005a014c055800f01b6047c0628009008a0ce4013868b036e00d437393c507664fec0e5847102ba468c02b87d4806b07349b881cb0da2057402b830480634f7c3739358805f00b4007802b005e00d2016c00f01b600642748017004a00ac34a802d00ca00c407b869303b21bb49a590c122361904044849b006e114c42787b70146028414081cf0a2e085c02c40318f3e00b600b802b0d0600c2007c159004a037c026800f005a0a0a026c019004a0144252896b0c56257c060402d801e00b400c81b7002e00940e581c10386007401881d9094a025c029832d080a057437385050e2d003e0168017001e1934329801c801f00b400b802b08b200340078b37007f1a0c00e400f804a1164005809f001e038400c802b0182297c01f868304ee00640db80f704d605a201fc1b7039614040ae402d804a037c00c802b005a258c34188cf01ee0764026916f00ba038401f845903c60ab4005809f01821b5c06780c5087e04141a0850f028203f202ec02b28850136015802d0d0600bc00b80670809011601580988033056400b8045003200b400ec05f00624dba00cc0450032115400b801d00ba073200ec0450032115400b801d00be0134033c6ed21224f0c1e593dc80bf00c43739402809b007400c8455008a005c3768034803b006422a8045002e00949b790c1269610149ac92410062126c06d80652236007402b91db03d62f6200ec0db2236005c022936f0062019401290c1003211549a5849b24823d2c0e5817902ba572c9568091003a54148ed81eb179e0ef45e881b9014e04ac8bd8b06808b006422a801700561a5405b803f00a601149b8934b00a210149ac81cd2482036c0bc81cb223612c4026805702ba1a2c0fc86b280af06a429d80f500e1013618281e503d62f9c13d8bce808b00ac05b80510d2a014c00c803f08aa005c01586e727be4f141d983cb27f6424c0bc81cb01b6011400892170d661a2c0ae92cb046a07945f3827b17b1011600b86e7003200fc9ef8455278a0f2c84980db07664fec0e581791206109434a805300561adc35c86330d16057406192cb046a2f9c13d8bb5170203141708b90807f00ac5cb80111851002632a86510012185c35c4019802e00aca2181590062006401f94032816) (ReplayFast.packedGroup 6 0x2d8c1f18151040a10c470b8bde806f0c0c0128013159e00fc6d3801303b20094abb94571876040c6da4031801200fc41f4025804a083c018801303b200246a08d8d16c630ec1088a1f05461f743f08bdf282a223cafa8dab03c2369c0198ecd09661c540a78cce8063004c0ec800902ce09c40128d411b1a2f7c105803105de30ac15c8da701f2016c2e782988063101c5ef402b8b16003a010c009057100767169040802700240098136803700ac1014013838206e40048003006206cc0d481af010a10c4009855b003a045410d8ab52a22074c071803700350076004820f00c60b8c02e82f72b56000410d80090862006c335825880371d249ca924d13fe10ea009c1b9006200840e08009097606cc2188003003a006c0099511006e4e4c3a79394806f1d743ab93f68027004c3ae8152803b070400484bb006206cc2188085035e000c0dc86bd022a007400080530d7a544401b93950eba4fda01bc6bd006e339c9c9878112a500de3a9826326c5007621880370d7a002425a801d0026054c20f8952803706a40d98003001207040dc95290bc20c2ca7c84b5003a004c9f9841f0876006c27e8364806300240dc81c10976048c089803907be011caaf803080731c5401c814f00bd00e60e08009097606e40918113008a000c3ae874f062a00c40d8953b00720004132830d205641c421284f51952572431f405f837200240e084bb0246044c02f83970e9e18fc01840478372070400484bb0246039c074808f05ca000c030820f0eae0c540d88c2b016a011c032805d019a27b2032c1c103a501860e085e080bf0a6c18a875d0bc20f7a02ec22705c500f60b382b8806b00f40ba803480b31b0c9af404b809640ba02bc513030605fc817403da3f600f48f4405381925852028c41702ae07fa01ec11123e500e68c7900107964652008c0150012031407280110c9e170434186810c56049a008c009002a039c072803d002201ac1f784310176002409b80bd085e091c2f08f2f081e55cc1d14015802a25c400a94e500121a0c09386230d010056a72801501a2023c4be80d701aa014433280390d0600243804039802201ac1f782a5086210bc01f839b07861784797803880a300241f78f89001e10c4217840f0746000c4f64015818a0344004849101d2005400782470861012601f858a8033003444d803f01d2012422d8051163e012415b801880a3150caf8862108a9003602881a908e6113c02081d9001a033c237803500a612d2006c1a908e600f401f81d50a860074006844f006a0e3c7378473008200f425a820d00ad003600680c50921015e02b8a012bc2086a02bc05700260d4c0864057883e062c1318a6b03a242da029c18b0026378c0868a00806b00d48cd405188de0a6a026c3632029012e1d692748027004c9c84045801200a602282a8803b00a400e40438012039c072806d115500ae0f68111088640a2014d34b02224d62013c0230012537c1a887048047002438189cb0e010086036805880274e04088938a800b002404393cb007a02a2001c0090372070401080130006008c08b8431004e06bc417863f000a251c21d40058012045c9c3802926a6107c0024029886200a4333931d04ba4d4a014c6812a06193c0158f230085009e00980090372008c08981c1022e000c0258757004d008e00180130382008c04180290a7a530c31095450c6900a60dc8037002610c40018021037200249a584b5009a1d2421d93c8804700240dc814d0382004c001800901ce11543108de72ac1000e0118013005200840e081b90012014422a8053035e06a4042934b2702015c2d485af0ab6558c382870300f21aec00182cd112619b41b240578372070422a8053035202140d7800900ae16c42db95630e0a1c0c00188930e820d92001c00905fe43ac20a84a70006098c030405780120682029c1b900120532028c0230052004c0108009038212ec9a59381001258a413192ce809b107c9c04023802610c401081c10372002408b8023035e06a4071864b1e46193c0158043034e01a4a8882528087254c968938504c64d42015c55b1569008e00481b90226070408b801300420114025802301c600ac02140238012070408b80210372044c0228013009603a4073808f02aa052c0118047008709a4131903880531a0c00984310382002425d8028805f070400484ba805307d419a8013004206e40b98009005206bc0d480f1269612d401780d703c64e049d3810f083e2cfc1de8b3a805f4e048f49123083e07ac489821c805306e4004829b0f7a1a82009c0130382002425d81b3037200a2013c749005d004e0d981c1001212ec0dc81230226011401081ed0026010c1cb8425009a19244438026809b002400582e30bc20d341ef40438026070400484bb035606cc01081b90226074c0f6804507be010c0058141084a0d32021c39f0c92221c34084250cd6254c0f882c68027070400484bb0366039c0d581b103720e6c1208399047e00ec009811303a60f7c0218649110e0132021c00901ce004c06280e9011e11dc1c4403b8382002425d80e703721a0c14d807308ea02dc3398043079e02b2014c6830299009e21d802e8043015c0dc8053006e0444223800900420e049ac86ef0e0a3672010c05703720704029803708860444004802101d200a40d88fff004e))) (q (ReplayFast.packedGroup 5 0x3400d8003009e1c040ec8023002602bc15383150066537400a400d80120464000c01f001e002400c803f005a001c001804d01ce0a6c0259103001a07640be805702ea000413f9083200a417c8498ac50dd2425426891ab064213cc00e4001801200b40078019009a000c0ec805700020a6c07480e7011e058c1d28165005d0036004802d02bd001e00181db00550016010801f002e002401287010cca00c4008800f0006004c05e81170b1600340ed804f0d02188c00381270896033c1ca924d06b200141d2847f146100960048017003e009415c85a903b6003402781e10c920044007800300260e3c2f08681110e009c77286690aa254146b2800706ce553422583a706d24cf4212924c8063004400184808023007c00b800f0006002405e858b03b60c4c008401f801202f40018017001e162c01e838f1dca23f40ec80190e0600c48818042802f003c001800903b2009401f838f0d06076c00c804f1dca00dc218827f003e23f400b80310086035c01a4037830a00862ad8003004200aa00fc00f007e0f5c001838f004a076c0278ee500121a0c00c81d904fe00c430d86b9006e01b400f81ef0a6a5532019c003074a00cc1ca403780060e9c1d1840f085e515c1f786b8806b168c24c821880275664009800303b1004e1c5837f072233c4658801303b6002403781a0802700d444c87d310da0e441bf8cf1071632c43ae836b006e18b4319831b0026061201bcd51006e06146ab82e311121a546a5877b168a0b6417d8d41013624da01bcd5105ee05cc01f8d4b0ef62d141fb82d11a9635640a38e12806b0e446a8837f19e20e2c658875d0eae0dac00981851aae053c39388891a9600e405f8037168a04d401a85ef1a8100e627d8555020d00de20b83b50a1900d6109877a8027004c015c03f005500ce0d68050806300d425a401f80da010400f402f866601cc1254025801e00060008048803f000c0434017801a1bec6ce400d801a05c40048025001e02f4008858b10c611ac00b400d82e20094004800f045602f42c5883f0572076c2d48011138e1c0c0068e9e8023007c19380232a5e004200fc02504562732001c00f0003000400986828003002400181b905ca070400f829b0a7a0164000401f803e015400181b3005e00240098683017a009401889ff05ca4ec49e6831f077a3542018c00924e90096007801308620e6405d803a800f009401f8da7006e333c8d58d0b006236ac003959f0826320c1a18bde806300c40ed8025006e333c8d58d0b007e369c004827f2b3e00cc6da8c830b3a050c38d8243263500de01f8da700260764012800906060e2c01b8dab007a) (q (ReplayFast.packedGroup 1 0xfc00080070d060c4c2f0802d0006002400d802907be003c33286f30d02002c3b784250c46356411586da801f002407380e90002001c3418313005a) (ReplayFast.packedGroup 0 0x5001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36481 : (runProg 6 (evenMask 217) (s36481,get4 s36481 0) p36481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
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
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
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
  have Z6443 := (m.poolC false [18, 58] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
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
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h20 h52 h60 h63 h64 h72 h80 h88 h100 h102 h103 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36481 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z6756,(R u1 Z4 1)⟩,⟨(R Z774 u80 80),(R Z4571 u100 100),Z7379,(R Z774 u80 80)⟩,⟨Z1553,(R Z5433 u100 100),Z7825,Z1553⟩,⟨Z2453,Z5998,Z2453,Z2453⟩⟩,⟨⟨(R Z163 u8 8),Z3689,Z6854,(R Z163 u8 8)⟩,⟨Z1095,Z4924,(R Z7470 u80 80),Z1095⟩,⟨Z1827,(R Z5560 u103 103),Z1827,Z1827⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z6186 u88 88),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z472,(R Z4088 u102 102),Z7088,Z472⟩,⟨Z1304,Z5059,(R Z7570 u88 88),Z1304⟩,⟨Z2164,(R Z5678 u102 102),Z2164,Z2164⟩,⟨(R (R Z2890 u88 88) u128 128),Z6370,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z572,(R Z4333 u102 102),Z7238,Z572⟩,⟨(R u20 Z1424 20),(R Z5213 u102 102),(R Z7691 u52 52),(R u20 Z1424 20)⟩,⟨Z2275,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2275,Z2275⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z6545 u52 52),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R Z6780 u80 80),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4619 u63 63) u102 102) u127 127),(R Z7406 u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1624 64),(R (R Z5463 u63 63) u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2506 113),Z6050,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3724,(R Z6935 u80 80),(R Z269 u8 8)⟩,⟨Z1131,(R Z4969 u100 100),(R Z7495 u52 52),Z1131⟩,⟨Z1947,(R (R Z5597 u63 63) u127 127),Z1947,Z1947⟩,⟨Z2757,Z6250,Z2757,Z2757⟩⟩,⟨⟨Z501,(R Z4151 u100 100),(R Z7122 u52 52),Z501⟩,⟨Z1347,Z5111,Z7600,Z1347⟩,⟨Z2186,(R (R Z5709 u100 100) u103 103),Z2186,Z2186⟩,⟨(R u60 Z2962 60),Z6420,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z591,Z4378,(R Z7278 u52 52),Z591⟩,⟨(R Z1462 u124 124),Z5245,(R Z7720 u52 52),(R Z1462 u124 124)⟩,⟨(R u45 Z2306 45),(R Z5817 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3333,Z6582,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,(R Z6800 u52 52),(R u65 Z64 65)⟩,⟨Z936,(R (R Z4672 u63 63) u127 127),(R (R (R Z7428 u52 52) u80 80) u88 88),Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5493 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6090,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z322 u8 8),Z3816,(R (R Z6976 u52 52) u88 88),(R Z322 u8 8)⟩,⟨Z1167,Z4997,Z7515,Z1167⟩,⟨Z2035,(R (R (R Z5616 u63 63) u100 100) u127 127),Z2035,Z2035⟩,⟨Z2797,(R Z6299 u80 80),Z2797,Z2797⟩⟩,⟨⟨Z533,(R (R Z4186 u63 63) u127 127),(R Z7173 u80 80),Z533⟩,⟨Z1383,Z5143,(R Z7638 u88 88),Z1383⟩,⟨Z2223,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2223,Z2223⟩,⟨(R Z3025 u63 63),(R Z6460 u88 88),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4462,Z7310,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),(R (R Z5267 u63 63) u127 127),Z7752,(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),(R (R Z5846 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3385,Z6624,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,(R Z6824 u88 88),(R u1 Z102 1)⟩,⟨(R u20 Z997 20),(R (R Z4731 u63 63) u127 127),(R Z7449 u80 80),(R u20 Z997 20)⟩,⟨Z1770,Z5526,Z1770,Z1770⟩,⟨(R u49 Z2589 49),Z6138,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3877,Z7055,(R (R u72 Z401 72) u80 80)⟩,⟨Z1205,(R Z5025 u102 102),Z7539,Z1205⟩,⟨(R u109 Z2121 109),(R (R Z5646 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2843,(R (R Z6326 u52 52) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z555,Z4232,(R (R Z7196 u52 52) u80 80),Z555⟩,⟨Z1407,(R Z5168 u103 103),(R Z7663 u88 88),Z1407⟩,⟨Z2249,(R (R Z5759 u100 100) u102 102),Z2249,Z2249⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6502,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4528,(R Z7341 u88 88),(R Z719 u80 80)⟩,⟨(R u29 Z1505 29),Z5292,(R Z7784 u52 52),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),Z5956,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3454,Z6682,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3510,Z6761,(R u1 Z18 1)⟩,⟨Z781,(R (R (R Z4587 u63 63) u100 100) u127 127),(R Z7386 u52 52),Z781⟩,⟨(R u29 Z1564 29),Z5441,(R Z7837 u52 52),(R u29 Z1564 29)⟩,⟨Z2466,Z6010,Z2466,Z2466⟩⟩,⟨⟨(R u1 Z195 1),Z3706,Z6860,(R u1 Z195 1)⟩,⟨Z1101,(R Z4929 u103 103),(R (R Z7475 u52 52) u80 80),Z1101⟩,⟨Z1836,(R (R Z5576 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u113 Z2708 113),Z6200,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z481,Z4114,Z7092,Z481⟩,⟨Z1322,(R Z5065 u103 103),(R Z7575 u88 88),Z1322⟩,⟨Z2171,(R Z5683 u103 103),Z2171,Z2171⟩,⟨(R u49 Z2895 49),Z6386,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z576,(R Z4340 u103 103),Z7243,Z576⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5218,Z7697,(R u60 (R u20 Z1428 20) 60)⟩,⟨(R Z2291 u124 124),(R (R Z5791 u102 102) u103 103),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z6550,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R Z6784 u80 80),Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4643 u103 103),(R (R Z7411 u80 80) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5468 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),Z6062,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3738,(R (R Z6940 u52 52) u80 80),(R u72 Z276 72)⟩,⟨(R Z1142 u88 88),(R (R Z4978 u63 63) u127 127),(R Z7502 u88 88),(R Z1142 u88 88)⟩,⟨Z1983,Z5601,Z1983,Z1983⟩,⟨Z2769,Z6258,Z2769,Z2769⟩⟩,⟨⟨Z506,(R Z4158 u103 103),Z7140,Z506⟩,⟨Z1354,Z5123,Z7608,Z1354⟩,⟨Z2197,(R Z5715 u100 100),Z2197,Z2197⟩,⟨Z2989,(R Z6428 u52 52),Z2989,Z2989⟩⟩,⟨⟨Z600,(R Z4392 u103 103),Z7285,Z600⟩,⟨(R u29 Z1469 29),(R Z5249 u102 102),Z7736,(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),(R Z5824 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3341,Z6592,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z6808,(R u65 Z68 65)⟩,⟨Z979,(R (R Z4692 u63 63) u127 127),(R Z7434 u80 80),Z979⟩,⟨Z1723,(R (R Z5498 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z6114,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3824,(R Z6986 u52 52),(R u72 Z329 72)⟩,⟨Z1174,Z5005,Z7522,Z1174⟩,⟨Z2044,(R Z5623 u102 102),Z2044,Z2044⟩,⟨Z2810,(R Z6306 u80 80),Z2810,Z2810⟩⟩,⟨⟨Z539,Z4195,Z7181,Z539⟩,⟨Z1389,(R Z5150 u100 100),(R Z7645 u88 88),Z1389⟩,⟨Z2237,Z5736,Z2237,Z2237⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6468 u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4476 u100 100),(R Z7314 u52 52),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5273 u100 100),(R Z7757 u52 52),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z5855,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3412,Z6647,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,Z6830,(R u65 Z116 65)⟩,⟨(R u20 Z1006 20),Z4907,(R (R Z7455 u52 52) u80 80),(R u20 Z1006 20)⟩,⟨Z1791,Z5537,Z1791,Z1791⟩,⟨(R u113 Z2604 113),(R Z6148 u52 52),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3902,(R Z7069 u80 80),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u20 Z1214 20),(R (R (R Z5035 u63 63) u103 103) u127 127),Z7543,(R u20 Z1214 20)⟩,⟨Z2136,(R Z5653 u100 100),Z2136,Z2136⟩,⟨Z2850,(R Z6334 u80 80),Z2850,Z2850⟩⟩,⟨⟨Z560,Z4247,Z7202,Z560⟩,⟨Z1412,(R (R Z5177 u63 63) u127 127),(R Z7669 u88 88),Z1412⟩,⟨Z2253,(R (R Z5764 u100 100) u103 103),Z2253,Z2253⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6512 u52 52),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z724,Z4539,(R Z7356 u52 52),Z724⟩,⟨(R u29 Z1509 29),Z5298,(R Z7797 u52 52),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),(R Z5970 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3460,(R Z6725 u52 52),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,Z6768,(R u65 Z22 65)⟩,⟨Z789,(R Z4594 u102 102),(R Z7398 u80 80),Z789⟩,⟨(R u93 Z1581 93),Z5450,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6020,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3712,(R Z6869 u52 52),(R u65 Z226 65)⟩,⟨Z1114,Z4955,(R Z7484 u80 80),Z1114⟩,⟨(R u45 Z1879 45),(R (R Z5583 u63 63) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2726 113),(R Z6210 u52 52),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z489,Z4124,Z7104,Z489⟩,⟨Z1329,Z5069,(R Z7582 u52 52),Z1329⟩,⟨Z2177,(R (R Z5692 u63 63) u127 127),Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R Z6403 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z580,Z4354,(R Z7251 u52 52),Z580⟩,⟨(R u60 Z1432 60),(R Z5226 u102 102),(R Z7706 u52 52),(R u60 Z1432 60)⟩,⟨(R u45 Z2297 45),(R Z5800 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3317,Z6560,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R Z6788 u80 80),(R u1 Z39 1)⟩,⟨Z908,Z4652,(R (R Z7417 u52 52) u80 80),Z908⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5474 u102 102),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2514 113),Z6070,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3759,Z6948,(R u72 Z287 72)⟩,⟨Z1146,(R Z4982 u102 102),(R (R Z7506 u52 52) u88 88),Z1146⟩,⟨Z1996,(R (R Z5607 u63 63) u127 127),Z1996,Z1996⟩,⟨Z2778,(R Z6272 u52 52),Z2778,Z2778⟩⟩,⟨⟨Z510,Z4164,Z7148,Z510⟩,⟨Z1358,Z5132,(R Z7618 u52 52),Z1358⟩,⟨Z2210,(R Z5719 u102 102),Z2210,Z2210⟩,⟨(R Z2993 u124 124),Z6436,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z607,(R (R Z4419 u63 63) u127 127),(R Z7298 u80 80),Z607⟩,⟨(R u29 Z1477 29),(R (R Z5257 u63 63) u127 127),(R Z7742 u52 52),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R Z5833 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3361,(R Z6606 u52 52),Z3361,Z3361⟩⟩⟩,⟨⟨⟨Z87,Z3637,(R Z6812 u52 52),Z87⟩,⟨(R Z985 u84 84),(R (R Z4706 u63 63) u127 127),(R (R Z7438 u52 52) u80 80),(R Z985 u84 84)⟩,⟨Z1736,(R (R Z5508 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2553 113),(R Z6124 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z340,Z3857,Z7004,Z340⟩,⟨(R Z1195 u88 88),(R (R Z5011 u63 63) u127 127),Z7528,(R Z1195 u88 88)⟩,⟨(R Z2056 u8 8),Z5632,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6312 u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z544,Z4212,(R Z7188 u80 80),Z544⟩,⟨Z1393,(R Z5155 u100 100),(R Z7649 u88 88),Z1393⟩,⟨Z2241,(R (R Z5742 u63 63) u127 127),Z2241,Z2241⟩,⟨(R u60 Z3055 60),(R Z6476 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z682,(R (R Z4510 u63 63) u127 127),Z7323,Z682⟩,⟨(R u93 Z1496 93),(R Z5279 u102 102),Z7772,(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),(R (R Z5862 u63 63) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3424,(R Z6660 u52 52),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,Z6840,(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R Z4913 u103 103),(R Z7459 u80 80),(R u29 Z1044 29)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5543 u100 100) u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2614 113),Z6155,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4054,(R Z7078 u80 80),(R u65 Z440 65)⟩,⟨Z1254,(R (R Z5041 u63 63) u127 127),Z7550,Z1254⟩,⟨Z2151,(R (R Z5662 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u64 Z2860 64),Z6350,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z564,Z4314,(R Z7209 u52 52),Z564⟩,⟨Z1416,(R (R Z5186 u63 63) u127 127),(R (R Z7674 u52 52) u88 88),Z1416⟩,⟨Z2257,(R Z5770 u100 100),Z2257,Z2257⟩,⟨Z3183,Z6527,Z3183,Z3183⟩⟩,⟨⟨Z745,(R (R Z4551 u63 63) u127 127),Z7362,Z745⟩,⟨(R u93 Z1529 93),Z5308,(R Z7805 u52 52),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),(R Z5982 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3465,Z6744,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3538,Z6775,(R u65 Z26 65)⟩,⟨(R Z798 u8 8),(R Z4608 u102 102),(R Z7402 u80 80),(R Z798 u8 8)⟩,⟨(R u93 Z1593 93),(R Z5455 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),Z6034,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3718,Z6876,Z244⟩,⟨Z1120,Z4961,Z7491,Z1120⟩,⟨Z1940,(R Z5589 u102 102),Z1940,Z1940⟩,⟨Z2749,(R Z6235 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z497,Z4138,(R Z7111 u88 88),Z497⟩,⟨Z1335,Z5098,Z7593,Z1335⟩,⟨Z2182,Z5703,Z2182,Z2182⟩,⟨(R u60 Z2950 60),Z6412,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z584,Z4364,Z7262,Z584⟩,⟨Z1445,(R Z5237 u100 100),Z7714,Z1445⟩,⟨(R u45 Z2301 45),(R (R (R Z5810 u63 63) u102 102) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3321,Z6576,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,Z6796,(R u1 Z43 1)⟩,⟨(R Z931 u84 84),Z4666,(R (R Z7424 u80 80) u88 88),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5484 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6080 u52 52),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z314,Z3765,Z6956,Z314⟩,⟨Z1154,(R (R Z4990 u63 63) u127 127),(R Z7510 u88 88),Z1154⟩,⟨Z2030,(R Z5611 u100 100),Z2030,Z2030⟩,⟨(R Z2784 u102 102),Z6286,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z518,Z4174,(R Z7159 u52 52),Z518⟩,⟨Z1369,(R Z5139 u102 102),(R Z7633 u88 88),Z1369⟩,⟨Z2218,(R Z5725 u103 103),Z2218,Z2218⟩,⟨(R Z2998 u124 124),(R Z6450 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4442,(R Z7305 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1484 93),Z5261,Z7746,(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z5839,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3376,Z6614,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z6820 u88 88),(R u1 Z92 1)⟩,⟨(R u20 Z991 20),(R (R Z4718 u63 63) u127 127),(R Z7445 u80 80),(R u20 Z991 20)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5520 u63 63) u127 127),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2557 113),Z6131,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3873,(R Z7025 u52 52),(R u72 Z383 72)⟩,⟨(R Z1199 u88 88),(R Z5016 u100 100),Z7534,(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),Z5638,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6318 u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z548,(R Z4220 u102 102),(R Z7192 u80 80),Z548⟩,⟨Z1400,(R Z5161 u102 102),(R (R Z7654 u52 52) u88 88),Z1400⟩,⟨(R u60 Z2245 60),(R (R Z5752 u63 63) u127 127),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3062 60),Z6494,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z695,(R Z4520 u102 102),(R Z7334 u88 88),Z695⟩,⟨Z1500,(R (R (R Z5284 u63 63) u102 102) u127 127),Z7779,Z1500⟩,⟨(R u45 Z2339 45),(R (R Z5871 u63 63) u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3434,(R Z6668 u52 52),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,Z6846,(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z4919,(R Z7464 u80 80),(R u93 Z1077 93)⟩,⟨Z1820,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1820,Z1820⟩,⟨Z2626,Z6170,Z2626,Z2626⟩⟩,⟨⟨Z459,Z4078,Z7084,Z459⟩,⟨(R u93 Z1286 93),(R (R Z5050 u63 63) u127 127),(R Z7555 u52 52),(R u93 Z1286 93)⟩,⟨Z2158,(R Z5668 u100 100),Z2158,Z2158⟩,⟨Z2878,Z6359,Z2878,Z2878⟩⟩,⟨⟨Z568,Z4326,(R Z7229 u88 88),Z568⟩,⟨(R u60 Z1420 60),Z5208,(R Z7680 u88 88),(R u60 Z1420 60)⟩,⟨(R u60 Z2261 60),(R Z5775 u100 100),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3208 u128 128),Z6538,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z750,(R (R Z4558 u100 100) u103 103),Z7370,Z750⟩,⟨(R u93 Z1533 93),(R Z5422 u102 102),(R Z7818 u52 52),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),Z5990,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3495,(R Z6752 u88 88),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z6757,(R u1 Z5 1)⟩,⟨Z776,(R Z4572 u100 100),Z7381,Z776⟩,⟨(R u29 Z1554 29),(R Z5434 u102 102),(R Z7833 u52 52),(R u29 Z1554 29)⟩,⟨(R u64 Z2454 64),Z6000,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R u72 Z172 72),Z3690,(R Z6857 u52 52),(R u72 Z172 72)⟩,⟨Z1096,Z4926,(R Z7471 u80 80),Z1096⟩,⟨Z1829,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1829,Z1829⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z6194,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z475,Z4103,(R Z7089 u52 52),Z475⟩,⟨Z1307,Z5062,(R Z7571 u88 88),Z1307⟩,⟨Z2165,(R (R (R Z5679 u63 63) u102 102) u127 127),Z2165,Z2165⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6378 u52 52),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z573,(R Z4334 u102 102),Z7240,Z573⟩,⟨Z1425,Z5215,Z7693,Z1425⟩,⟨Z2281,(R Z5784 u100 100),Z2281,Z2281⟩,⟨(R u64 Z3278 64),(R Z6546 u52 52),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3551,(R (R Z6781 u80 80) u88 88),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4620 u63 63) u102 102) u127 127),(R Z7407 u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1625 64),(R (R Z5464 u100 100) u102 102),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2507 113),(R Z6054 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3733,(R Z6936 u80 80),(R Z270 u8 8)⟩,⟨Z1139,(R Z4970 u102 102),Z7498,Z1139⟩,⟨Z1948,(R Z5598 u100 100),Z1948,Z1948⟩,⟨Z2760,Z6254,Z2760,Z2760⟩⟩,⟨⟨Z502,(R Z4152 u100 100),(R Z7131 u52 52),Z502⟩,⟨Z1348,(R (R Z5114 u63 63) u127 127),Z7603,Z1348⟩,⟨Z2187,(R Z5711 u100 100),Z2187,Z2187⟩,⟨Z2965,Z6422,Z2965,Z2965⟩⟩,⟨⟨Z593,(R Z4383 u100 100),(R Z7279 u52 52),Z593⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5246 u63 63) u127 127),(R Z7721 u52 52),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2307 45),(R Z5818 u103 103),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3335,Z6584,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,Z6803,(R u65 Z65 65)⟩,⟨(R u20 Z941 20),Z4676,(R (R Z7429 u80 80) u88 88),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5494,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z6095,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3817,(R Z6978 u88 88),(R Z323 u8 8)⟩,⟨Z1169,(R (R Z5001 u63 63) u127 127),(R Z7516 u52 52),Z1169⟩,⟨Z2036,(R Z5618 u102 102),Z2036,Z2036⟩,⟨Z2803,(R Z6300 u80 80),Z2803,Z2803⟩⟩,⟨⟨Z534,(R (R Z4187 u63 63) u127 127),Z7174,Z534⟩,⟨Z1384,Z5144,(R Z7641 u88 88),Z1384⟩,⟨Z2224,Z5732,Z2224,Z2224⟩,⟨Z3045,(R Z6462 u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4463,Z7311,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R (R Z5269 u100 100) u103 103),(R Z7754 u52 52),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z5848,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3386,(R Z6630 u52 52),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3652,(R Z6825 u88 88),(R u1 Z103 1)⟩,⟨(R u20 Z1000 20),(R (R Z4732 u63 63) u127 127),(R Z7451 u80 80),(R u20 Z1000 20)⟩,⟨Z1787,Z5527,Z1787,Z1787⟩,⟨(R u49 Z2591 49),Z6140,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3878,(R Z7056 u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u20 Z1206 20),(R Z5027 u102 102),(R Z7540 u52 52),(R u20 Z1206 20)⟩,⟨(R u109 Z2122 109),Z5648,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2844,(R (R Z6328 u52 52) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z556,Z4235,(R Z7197 u80 80),Z556⟩,⟨Z1409,(R (R (R Z5171 u63 63) u103 103) u127 127),(R Z7664 u88 88),Z1409⟩,⟨(R u60 Z2250 60),(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6504,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z720 u80 80),Z4532,Z7344,(R Z720 u80 80)⟩,⟨(R u29 Z1506 29),Z5294,(R Z7785 u52 52),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),Z5958,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3455,Z6684,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,(R Z6764 u80 80),(R u65 Z19 65)⟩,⟨Z783,(R (R (R Z4588 u63 63) u100 100) u127 127),Z7390,Z783⟩,⟨(R u29 Z1565 29),(R (R Z5442 u63 63) u127 127),(R Z7838 u52 52),(R u29 Z1565 29)⟩,⟨Z2472,Z6012,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z201 1),Z3707,Z6861,(R u1 Z201 1)⟩,⟨Z1107,Z4931,(R (R Z7476 u52 52) u80 80),Z1107⟩,⟨(R Z1839 u52 52),Z5579,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2713 113),Z6202,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z483,(R (R Z4118 u63 63) u127 127),Z7093,Z483⟩,⟨Z1323,Z5066,(R Z7576 u88 88),Z1323⟩,⟨Z2174,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2174,Z2174⟩,⟨(R u113 Z2921 113),Z6391,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z577,Z4343,Z7245,Z577⟩,⟨(R u60 Z1429 60),Z5220,(R Z7699 u52 52),(R u60 Z1429 60)⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z5792 u102 102) u103 103),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z6552,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3568,(R Z6785 u80 80),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4646 u63 63) u103 103) u127 127),(R Z7412 u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5469 u100 100),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2511 113),Z6064,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z281,Z3739,(R Z6941 u80 80),Z281⟩,⟨(R Z1143 u88 88),Z4979,(R Z7503 u88 88),(R Z1143 u88 88)⟩,⟨Z1984,Z5602,Z1984,Z1984⟩,⟨Z2771,Z6260,Z2771,Z2771⟩⟩,⟨⟨Z507,(R Z4159 u103 103),Z7142,Z507⟩,⟨Z1355,(R (R Z5126 u63 63) u127 127),(R Z7612 u52 52),Z1355⟩,⟨Z2198,(R (R (R Z5716 u63 63) u100 100) u127 127),Z2198,Z2198⟩,⟨Z2990,Z6430,Z2990,Z2990⟩⟩,⟨⟨Z601,Z4396,(R Z7293 u80 80),Z601⟩,⟨(R u29 Z1472 29),(R Z5250 u103 103),Z7737,(R u29 Z1472 29)⟩,⟨(R u109 Z2315 109),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,Z6594,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,Z6809,(R u65 Z69 65)⟩,⟨Z980,Z4702,(R Z7435 u80 80),Z980⟩,⟨Z1725,(R (R Z5502 u63 63) u127 127),Z1725,Z1725⟩,⟨(R u113 Z2550 113),Z6118,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3825,Z6987,(R u72 Z331 72)⟩,⟨Z1186,Z5006,Z7523,Z1186⟩,⟨(R Z2053 u8 8),(R (R (R Z5624 u63 63) u102 102) u127 127),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2812 u63 63),(R Z6307 u80 80),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z541,Z4196,(R Z7182 u52 52),Z541⟩,⟨Z1390,(R Z5151 u100 100),(R (R Z7646 u52 52) u88 88),Z1390⟩,⟨Z2238,(R (R Z5737 u63 63) u127 127),Z2238,Z2238⟩,⟨(R Z3049 u124 124),(R (R Z6470 u52 52) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4487,Z7317,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5275 u100 100),Z7761,(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),(R (R Z5856 u63 63) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3413,(R Z6654 u52 52),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,Z6831,(R u65 Z117 65)⟩,⟨(R (R u20 Z1013 20) u52 52),Z4910,(R Z7456 u80 80),(R (R u20 Z1013 20) u52 52)⟩,⟨Z1811,Z5538,Z1811,Z1811⟩,⟨(R u113 Z2605 113),Z6150,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z406,Z3946,(R (R Z7070 u80 80) u88 88),Z406⟩,⟨Z1216,Z5036,Z7544,Z1216⟩,⟨Z2144,(R Z5654 u102 102),Z2144,Z2144⟩,⟨(R u64 Z2854 64),(R Z6335 u80 80),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z561,(R (R Z4250 u63 63) u127 127),(R Z7203 u88 88),Z561⟩,⟨Z1413,Z5178,(R Z7670 u88 88),Z1413⟩,⟨(R u60 Z2254 60),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6514,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z729,Z4547,Z7357,Z729⟩,⟨(R u29 Z1510 29),Z5299,Z7800,(R u29 Z1510 29)⟩,⟨(R u45 Z2384 45),Z5974,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3462,(R Z6736 u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3533,Z6772,(R u65 Z23 65)⟩,⟨Z790,(R Z4595 u102 102),(R (R Z7399 u80 80) u88 88),Z790⟩,⟨(R u93 Z1582 93),Z5452,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6022,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3713,(R Z6870 u52 52),(R u65 Z227 65)⟩,⟨Z1116,(R Z4956 u100 100),(R Z7486 u80 80),Z1116⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5586 u63 63) u127 127),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2731,(R Z6212 u52 52),Z2731,Z2731⟩⟩,⟨⟨Z491,Z4130,Z7105,Z491⟩,⟨Z1330,Z5071,Z7583,Z1330⟩,⟨Z2178,Z5693,Z2178,Z2178⟩,⟨Z2942,Z6406,Z2942,Z2942⟩⟩,⟨⟨Z581,Z4356,Z7254,Z581⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5227 u103 103),Z7709,(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2298 45),(R (R (R Z5801 u63 63) u102 102) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3318,Z6564,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R Z6791 u80 80),(R u1 Z40 1)⟩,⟨Z926,Z4655,(R Z7419 u80 80),Z926⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5475 u102 102),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2515 113),Z6072,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z290,Z3760,Z6950,Z290⟩,⟨(R Z1147 u88 88),(R Z4983 u103 103),(R Z7507 u88 88),(R Z1147 u88 88)⟩,⟨Z1998,(R (R Z5608 u100 100) u102 102),Z1998,Z1998⟩,⟨(R Z2781 u102 102),Z6274,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z511,Z4168,(R Z7152 u52 52),Z511⟩,⟨Z1359,Z5134,(R Z7619 u52 52),Z1359⟩,⟨Z2211,(R Z5720 u102 102),Z2211,Z2211⟩,⟨(R Z2994 u124 124),Z6438,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z611,Z4427,(R Z7300 u80 80),Z611⟩,⟨(R u29 Z1479 29),(R Z5258 u100 100),Z7743,(R u29 Z1479 29)⟩,⟨(R u109 Z2319 109),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3372,(R Z6608 u52 52),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z6815,Z88⟩,⟨(R Z986 u84 84),(R (R Z4707 u63 63) u127 127),(R Z7439 u80 80),(R Z986 u84 84)⟩,⟨Z1737,Z5510,Z1737,Z1737⟩,⟨(R u113 Z2554 113),Z6126,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z343,Z3861,(R Z7010 u52 52),Z343⟩,⟨(R Z1196 u88 88),(R (R Z5013 u100 100) u103 103),Z7531,(R Z1196 u88 88)⟩,⟨(R u72 Z2076 72),Z5633,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R Z2835 u127 127),(R Z6314 u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z545,(R Z4215 u100 100),(R Z7189 u80 80),Z545⟩,⟨Z1394,(R (R (R Z5156 u63 63) u100 100) u127 127),(R Z7650 u88 88),Z1394⟩,⟨Z2242,(R (R Z5746 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u60 Z3056 60),(R Z6480 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z692,(R (R Z4511 u63 63) u127 127),Z7328,Z692⟩,⟨(R u93 Z1497 93),(R Z5280 u102 102),Z7773,(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),Z5864,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3427,(R Z6662 u52 52),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,(R Z6842 u52 52),(R u65 Z127 65)⟩,⟨(R u29 Z1057 29),Z4915,(R Z7461 u80 80),(R u29 Z1057 29)⟩,⟨(R Z1815 u100 100),(R Z5544 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2615 113),Z6156,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4056,(R Z7080 u80 80),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),Z5042,(R Z7552 u52 52),(R u29 Z1255 29)⟩,⟨Z2152,(R (R Z5664 u100 100) u103 103),Z2152,Z2152⟩,⟨Z2867,(R Z6354 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z565,Z4316,Z7212,Z565⟩,⟨(R u60 Z1417 60),Z5188,(R (R Z7675 u52 52) u88 88),(R u60 Z1417 60)⟩,⟨(R u60 Z2258 60),(R Z5772 u100 100),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z3205 u128 128),Z6534,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z746,(R (R Z4552 u63 63) u127 127),(R Z7364 u52 52),Z746⟩,⟨(R u93 Z1530 93),(R (R Z5309 u63 63) u127 127),(R Z7806 u52 52),(R u93 Z1530 93)⟩,⟨(R u45 Z2397 45),(R Z5984 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3467,Z6748,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,Z6776,(R u65 Z27 65)⟩,⟨(R Z799 u8 8),(R Z4615 u102 102),(R Z7403 u80 80),(R Z799 u8 8)⟩,⟨(R Z1604 u127 127),Z5458,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2498 49),(R Z6042 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z247,Z3719,(R Z6902 u80 80),Z247⟩,⟨Z1121,Z4962,Z7492,Z1121⟩,⟨Z1943,(R Z5590 u103 103),Z1943,Z1943⟩,⟨Z2750,Z6238,Z2750,Z2750⟩⟩,⟨⟨Z498,Z4140,(R (R Z7112 u52 52) u88 88),Z498⟩,⟨Z1337,(R (R Z5101 u63 63) u127 127),Z7594,Z1337⟩,⟨Z2183,(R (R Z5704 u63 63) u127 127),Z2183,Z2183⟩,⟨(R u60 Z2958 60),Z6414,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z585,(R (R Z4366 u63 63) u127 127),(R Z7266 u52 52),Z585⟩,⟨Z1451,(R Z5239 u103 103),Z7716,Z1451⟩,⟨(R u45 Z2302 45),(R Z5812 u102 102),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3323,(R Z6578 u52 52),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,Z6797,(R u1 Z44 1)⟩,⟨(R Z932 u84 84),Z4667,(R (R Z7425 u80 80) u88 88),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6082,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z317,Z3774,(R Z6965 u52 52),Z317⟩,⟨Z1155,Z4991,Z7512,Z1155⟩,⟨Z2031,(R Z5612 u100 100),Z2031,Z2031⟩,⟨(R Z2785 u102 102),(R Z6294 u80 80),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z519,Z4176,(R Z7161 u52 52),Z519⟩,⟨Z1370,(R Z5140 u103 103),(R Z7634 u88 88),Z1370⟩,⟨Z2219,(R Z5726 u103 103),Z2219,Z2219⟩,⟨Z2999,(R Z6454 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z616 u80 80),Z4450,Z7307,(R Z616 u80 80)⟩,⟨(R u93 Z1485 93),Z5262,(R Z7748 u52 52),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z5841,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3378,Z6616,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3645,(R Z6821 u88 88),(R u1 Z99 1)⟩,⟨(R u20 Z992 20),(R (R Z4719 u63 63) u127 127),(R Z7446 u80 80),(R u20 Z992 20)⟩,⟨(R Z1762 u100 100),Z5521,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2558 113),Z6132,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3874,Z7029,(R u72 Z386 72)⟩,⟨Z1200,(R Z5017 u100 100),Z7535,Z1200⟩,⟨Z2107,Z5641,Z2107,Z2107⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6319 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z550,(R Z4222 u103 103),(R Z7193 u80 80),Z550⟩,⟨Z1401,(R Z5163 u102 102),(R Z7655 u88 88),Z1401⟩,⟨Z2246,(R (R (R Z5753 u100 100) u102 102) u103 103),Z2246,Z2246⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6496,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z696,(R Z4522 u103 103),(R (R Z7337 u52 52) u88 88),Z696⟩,⟨(R u29 Z1501 29),(R Z5286 u103 103),Z7780,(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z5875,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3439,Z6674,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z139,Z3683,(R Z6850 u52 52),Z139⟩,⟨(R u93 Z1082 93),(R (R Z4920 u63 63) u127 127),(R Z7466 u80 80),(R u93 Z1082 93)⟩,⟨Z1822,(R Z5555 u102 102),Z1822,Z1822⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z6174 u80 80),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z462,Z4080,Z7085,Z462⟩,⟨(R u93 Z1287 93),Z5052,Z7559,(R u93 Z1287 93)⟩,⟨Z2159,(R (R (R Z5671 u63 63) u100 100) u127 127),Z2159,Z2159⟩,⟨(R Z2887 u128 128),Z6362,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z569,Z4327,(R (R Z7232 u52 52) u88 88),Z569⟩,⟨(R u20 Z1421 20),Z5209,(R Z7683 u88 88),(R u20 Z1421 20)⟩,⟨(R u60 Z2262 60),(R Z5777 u100 100),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3209,Z6540,Z3209,Z3209⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4559 u100 100) u103 103),(R Z7371 u52 52),(R Z771 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5423 u103 103),(R Z7819 u52 52),(R u93 Z1534 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z5992,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3496,Z6753,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R Z6758 u52 52),(R u1 Z8 1)⟩,⟨Z778,(R Z4576 u100 100),(R Z7383 u52 52),Z778⟩,⟨(R u29 Z1555 29),Z5436,(R Z7834 u52 52),(R u29 Z1555 29)⟩,⟨(R u64 Z2455 64),(R Z6006 u52 52),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R u72 Z178 72),Z3691,Z6858,(R u72 Z178 72)⟩,⟨Z1098,(R Z4927 u100 100),(R Z7472 u80 80),Z1098⟩,⟨Z1831,Z5567,Z1831,Z1831⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z6196,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z476,Z4104,Z7090,Z476⟩,⟨Z1316,(R Z5063 u100 100),(R (R Z7572 u52 52) u88 88),Z1316⟩,⟨Z2166,(R Z5680 u103 103),Z2166,Z2166⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z6380 u52 52),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z574,(R Z4336 u102 102),Z7241,Z574⟩,⟨(R u60 Z1426 60),Z5216,Z7694,(R u60 Z1426 60)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R (R Z5785 u63 63) u100 100) u127 127),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u64 Z3279 64),(R Z6547 u52 52),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,(R Z6782 u80 80),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4624 u103 103),(R Z7408 u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1626 64),(R Z5466 u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2508 113),Z6058,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3735,(R Z6938 u80 80),(R Z273 u8 8)⟩,⟨Z1140,(R Z4971 u103 103),Z7499,Z1140⟩,⟨Z1949,(R Z5599 u102 102),Z1949,Z1949⟩,⟨Z2762,Z6255,Z2762,Z2762⟩⟩,⟨⟨Z503,(R Z4155 u102 102),Z7133,Z503⟩,⟨Z1349,Z5116,(R Z7606 u52 52),Z1349⟩,⟨Z2188,(R Z5712 u100 100),Z2188,Z2188⟩,⟨Z2978,Z6424,Z2978,Z2978⟩⟩,⟨⟨Z594,(R Z4388 u102 102),(R Z7280 u52 52),Z594⟩,⟨(R (R Z1464 u84 84) u124 124),Z5247,Z7725,(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2312 45),(R Z5819 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3337,Z6586,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R Z6806 u88 88),(R u65 Z66 65)⟩,⟨(R u20 Z942 20),(R (R Z4690 u63 63) u127 127),(R (R Z7430 u80 80) u88 88),(R u20 Z942 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5495,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z6106,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3821,(R Z6979 u88 88),(R Z325 u8 8)⟩,⟨Z1170,(R Z5002 u100 100),Z7517,Z1170⟩,⟨Z2041,(R Z5620 u102 102),Z2041,Z2041⟩,⟨Z2806,(R (R Z6302 u80 80) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z536,(R (R Z4188 u63 63) u127 127),Z7177,Z536⟩,⟨Z1385,(R (R Z5147 u63 63) u127 127),(R Z7643 u88 88),Z1385⟩,⟨Z2225,Z5733,Z2225,Z2225⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6464 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4466 u63 63) u127 127),Z7312,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1490 93),(R Z5270 u100 100),(R Z7755 u52 52),(R u93 Z1490 93)⟩,⟨Z2329,(R (R Z5849 u63 63) u127 127),Z2329,Z2329⟩,⟨Z3388,(R Z6632 u52 52),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3653,(R Z6826 u88 88),(R u1 Z104 1)⟩,⟨(R u20 Z1001 20),Z4904,(R Z7453 u80 80),(R u20 Z1001 20)⟩,⟨Z1788,(R (R Z5531 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u113 Z2602 113),Z6142,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3879,Z7064,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u20 Z1208 20),(R (R (R Z5028 u63 63) u102 102) u127 127),Z7541,(R u20 Z1208 20)⟩,⟨(R u109 Z2128 109),(R (R Z5649 u63 63) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2848 64),(R Z6330 u80 80),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z557,Z4236,(R Z7199 u80 80),Z557⟩,⟨Z1410,Z5174,(R (R Z7667 u52 52) u88 88),Z1410⟩,⟨Z2251,(R (R Z5762 u100 100) u103 103),Z2251,Z2251⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6508,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z721 u80 80),Z4535,(R Z7347 u52 52),(R Z721 u80 80)⟩,⟨(R u29 Z1507 29),Z5296,Z7789,(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),Z5964,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3456,Z6694,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,Z6765,(R u65 Z20 65)⟩,⟨Z784,(R (R Z4590 u102 102) u103 103),Z7393,Z784⟩,⟨(R u29 Z1567 29),(R Z5444 u100 100),(R Z7840 u52 52),(R u29 Z1567 29)⟩,⟨(R Z2482 u128 128),Z6014,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z218,Z3708,(R Z6863 u52 52),Z218⟩,⟨Z1108,Z4932,(R (R Z7477 u52 52) u80 80),Z1108⟩,⟨(R Z1844 u52 52),(R (R Z5580 u63 63) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2714 113),Z6204,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z486,(R (R Z4119 u63 63) u127 127),Z7099,Z486⟩,⟨Z1327,Z5067,Z7578,Z1327⟩,⟨Z2175,Z5688,Z2175,Z2175⟩,⟨(R u113 Z2927 113),Z6394,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z578,Z4350,Z7248,Z578⟩,⟨(R u20 Z1430 20),(R (R Z5221 u63 63) u127 127),Z7702,(R u20 Z1430 20)⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z6554,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,(R Z6786 u80 80),(R u1 Z37 1)⟩,⟨Z883,(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7415 u80 80),Z883⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z5472 u63 63) u100 100) u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),Z6066,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3756,(R Z6944 u80 80),(R u72 Z284 72)⟩,⟨(R Z1144 u88 88),Z4980,(R Z7504 u88 88),(R Z1144 u88 88)⟩,⟨Z1987,Z5603,Z1987,Z1987⟩,⟨Z2773,Z6266,Z2773,Z2773⟩⟩,⟨⟨Z508,(R Z4160 u103 103),Z7145,Z508⟩,⟨Z1356,Z5127,Z7614,Z1356⟩,⟨Z2199,(R (R Z5717 u102 102) u103 103),Z2199,Z2199⟩,⟨Z2991,Z6432,Z2991,Z2991⟩⟩,⟨⟨Z605,Z4403,(R Z7294 u80 80),Z605⟩,⟨(R u29 Z1473 29),Z5252,Z7738,(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),(R Z5830 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3352,Z6596,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,Z6810,(R u65 Z70 65)⟩,⟨(R Z983 u84 84),Z4703,(R Z7436 u80 80),(R Z983 u84 84)⟩,⟨Z1734,Z5504,Z1734,Z1734⟩,⟨(R u113 Z2551 113),Z6120,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3830,(R Z6995 u52 52),(R u72 Z332 72)⟩,⟨Z1193,Z5007,Z7524,Z1193⟩,⟨(R Z2054 u8 8),(R Z5627 u103 103),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2817,(R Z6310 u80 80),Z2817,Z2817⟩⟩,⟨⟨Z542,Z4210,Z7183,Z542⟩,⟨Z1391,(R Z5152 u100 100),(R Z7647 u88 88),Z1391⟩,⟨Z2239,Z5739,Z2239,Z2239⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6472 u52 52) u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4495,Z7318,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R (R (R Z5276 u63 63) u100 100) u127 127),(R Z7770 u52 52),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),Z5858,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3417,(R Z6656 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,Z6832,(R u65 Z118 65)⟩,⟨(R (R u20 Z1015 20) u52 52),(R Z4911 u100 100),(R Z7457 u80 80),(R (R u20 Z1015 20) u52 52)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5541 u63 63) u127 127),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2612 113),Z6152,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4050,(R Z7072 u80 80),(R u1 Z408 1)⟩,⟨(R u20 Z1219 20),Z5037,(R Z7546 u52 52),(R u20 Z1219 20)⟩,⟨Z2145,Z5656,Z2145,Z2145⟩,⟨(R u64 Z2855 64),(R Z6336 u80 80),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z562,(R (R Z4251 u63 63) u127 127),Z7206,Z562⟩,⟨Z1414,Z5179,(R Z7671 u88 88),Z1414⟩,⟨Z2255,(R Z5768 u100 100),Z2255,Z2255⟩,⟨Z3158,Z6518,Z3158,Z3158⟩⟩,⟨⟨Z741,Z4548,Z7359,Z741⟩,⟨(R u93 Z1527 93),(R (R Z5302 u63 63) u127 127),(R Z7803 u52 52),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z5978,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3463,(R Z6742 u52 52),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3534,(R Z6773 u52 52),(R u65 Z24 65)⟩,⟨Z793,(R Z4596 u102 102),(R Z7400 u80 80),Z793⟩,⟨(R u93 Z1590 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6024,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3715,(R Z6871 u52 52),(R u65 Z232 65)⟩,⟨Z1117,(R Z4957 u102 102),(R Z7489 u88 88),Z1117⟩,⟨Z1936,Z5587,Z1936,Z1936⟩,⟨Z2734,Z6214,Z2734,Z2734⟩⟩,⟨⟨Z492,Z4132,(R Z7108 u88 88),Z492⟩,⟨Z1332,(R (R Z5072 u63 63) u127 127),Z7585,Z1332⟩,⟨Z2179,(R (R Z5697 u63 63) u127 127),Z2179,Z2179⟩,⟨Z2946,Z6408,Z2946,Z2946⟩⟩,⟨⟨Z582,Z4362,Z7257,Z582⟩,⟨Z1440,(R (R Z5234 u63 63) u127 127),Z7710,Z1440⟩,⟨(R u45 Z2299 45),(R (R (R Z5806 u63 63) u102 102) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3319,Z6572,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R Z6794 u88 88),(R u1 Z41 1)⟩,⟨Z929,Z4656,(R Z7421 u80 80),Z929⟩,⟨Z1659,(R Z5477 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2516 113),Z6074,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3761,Z6951,(R Z298 u102 102)⟩,⟨Z1148,Z4987,(R Z7508 u88 88),Z1148⟩,⟨Z1999,(R (R Z5609 u100 100) u103 103),Z1999,Z1999⟩,⟨Z2782,Z6278,Z2782,Z2782⟩⟩,⟨⟨Z512,Z4171,Z7154,Z512⟩,⟨Z1360,(R (R Z5137 u63 63) u127 127),(R Z7620 u52 52),Z1360⟩,⟨Z2212,(R Z5721 u102 102),Z2212,Z2212⟩,⟨(R Z2995 u124 124),Z6443,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4432 u100 100),(R (R Z7301 u52 52) u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1481 29),(R Z5259 u102 102),Z7744,(R u29 Z1481 29)⟩,⟨(R u109 Z2320 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,Z6610,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R Z6818 u88 88),(R u1 Z89 1)⟩,⟨Z988,(R (R Z4708 u63 63) u127 127),(R Z7442 u80 80),Z988⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5511 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2555 113),Z6128,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3866,(R Z7016 u52 52),(R Z352 u103 103)⟩,⟨(R Z1197 u88 88),(R Z5014 u100 100),Z7532,(R Z1197 u88 88)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),Z5636,(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R Z2836 u103 103),(R Z6315 u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z546,(R Z4216 u100 100),(R (R Z7190 u80 80) u88 88),Z546⟩,⟨Z1395,(R (R Z5157 u102 102) u103 103),(R Z7652 u88 88),Z1395⟩,⟨Z2243,Z5748,Z2243,Z2243⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6482 u88 88),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z693,(R (R Z4512 u63 63) u127 127),(R Z7332 u88 88),Z693⟩,⟨(R u93 Z1498 93),(R Z5281 u102 102),Z7774,(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),(R (R Z5865 u63 63) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3432,(R Z6664 u52 52),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3679,Z6843,(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z4916,(R (R Z7462 u52 52) u80 80),(R u93 Z1070 93)⟩,⟨(R Z1817 u103 103),(R Z5545 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),Z6162,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4064,Z7082,(R u65 Z447 65)⟩,⟨(R u29 Z1261 29),Z5043,(R Z7553 u52 52),(R u29 Z1261 29)⟩,⟨Z2156,(R Z5665 u100 100),Z2156,Z2156⟩,⟨Z2869,(R Z6355 u88 88),Z2869,Z2869⟩⟩,⟨⟨Z566,Z4318,(R Z7221 u52 52),Z566⟩,⟨(R u20 Z1418 20),(R (R Z5189 u63 63) u127 127),(R (R Z7676 u52 52) u88 88),(R u20 Z1418 20)⟩,⟨(R u60 Z2259 60),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3206 u128 128),Z6535,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z747,(R (R Z4555 u100 100) u102 102),Z7365,Z747⟩,⟨(R u93 Z1531 93),(R (R Z5312 u63 63) u127 127),Z7810,(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z5986,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3469,(R Z6749 u80 80),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3542,Z6777,(R u65 Z28 65)⟩,⟨(R Z802 u8 8),(R Z4616 u102 102),(R Z7404 u80 80),(R Z802 u8 8)⟩,⟨Z1606,Z5459,Z1606,Z1606⟩,⟨(R u49 Z2499 49),(R Z6043 u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z267,Z3721,(R Z6932 u80 80),Z267⟩,⟨Z1127,Z4964,Z7493,Z1127⟩,⟨Z1945,Z5593,Z1945,Z1945⟩,⟨Z2753,Z6242,Z2753,Z2753⟩⟩,⟨⟨Z499,Z4146,(R Z7114 u88 88),Z499⟩,⟨Z1342,Z5104,Z7595,Z1342⟩,⟨Z2184,(R (R Z5707 u63 63) u127 127),Z2184,Z2184⟩,⟨(R u60 Z2959 60),Z6416,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z588,(R (R Z4367 u63 63) u127 127),Z7269,Z588⟩,⟨(R Z1460 u84 84),Z5240,(R Z7718 u52 52),(R Z1460 u84 84)⟩,⟨(R u45 Z2303 45),(R (R (R Z5813 u63 63) u102 102) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3327,(R Z6579 u52 52),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3593,Z6798,(R u65 Z62 65)⟩,⟨(R Z933 u84 84),Z4668,(R (R Z7426 u80 80) u88 88),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5490,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6086,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z320,Z3810,(R Z6971 u88 88),Z320⟩,⟨Z1158,(R Z4992 u100 100),Z7513,Z1158⟩,⟨Z2032,(R Z5613 u100 100),Z2032,Z2032⟩,⟨(R Z2786 u102 102),(R Z6295 u80 80),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z522,Z4182,Z7165,Z522⟩,⟨Z1380,Z5141,(R Z7635 u88 88),Z1380⟩,⟨Z2220,(R Z5727 u103 103),Z2220,Z2220⟩,⟨(R u60 Z3002 60),(R Z6456 u88 88),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4451,(R Z7308 u88 88),(R Z617 u80 80)⟩,⟨(R u93 Z1486 93),Z5263,Z7749,(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3382,Z6618,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3647,(R Z6822 u88 88),(R u1 Z100 1)⟩,⟨(R u20 Z994 20),(R (R Z4720 u63 63) u127 127),(R (R Z7447 u52 52) u80 80),(R u20 Z994 20)⟩,⟨(R Z1763 u102 102),(R Z5522 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2575,Z6134,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z392 72),Z3875,Z7039,(R u72 Z392 72)⟩,⟨(R u20 Z1202 20),(R (R (R Z5020 u63 63) u100 100) u127 127),Z7536,(R u20 Z1202 20)⟩,⟨(R u109 Z2110 109),(R (R Z5642 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,(R Z6322 u80 80),Z2840,Z2840⟩⟩,⟨⟨Z551,(R Z4224 u103 103),(R Z7194 u80 80),Z551⟩,⟨Z1403,(R (R (R Z5164 u63 63) u102 102) u127 127),(R Z7656 u88 88),Z1403⟩,⟨Z2247,(R (R Z5754 u100 100) u102 102),Z2247,Z2247⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6498,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z714,(R Z4524 u103 103),(R Z7339 u88 88),Z714⟩,⟨(R u29 Z1502 29),(R Z5288 u103 103),(R Z7782 u52 52),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z5919,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3451,Z6676,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z6851,Z141⟩,⟨(R u93 Z1083 93),Z4922,(R (R Z7468 u52 52) u80 80),(R u93 Z1083 93)⟩,⟨Z1823,(R (R (R Z5558 u63 63) u102 102) u127 127),Z1823,Z1823⟩,⟨(R (R Z2676 u84 84) u124 124),Z6178,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z465,(R Z4084 u100 100),Z7086,Z465⟩,⟨(R u93 Z1292 93),(R (R Z5053 u63 63) u127 127),(R Z7567 u88 88),(R u93 Z1292 93)⟩,⟨Z2160,(R Z5673 u102 102),Z2160,Z2160⟩,⟨(R (R Z2888 u88 88) u128 128),Z6366,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z570,(R Z4330 u100 100),(R Z7233 u88 88),Z570⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5211,Z7688,(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2269,(R (R (R Z5778 u63 63) u100 100) u127 127),Z2269,Z2269⟩,⟨(R u64 (R u60 Z3275 60) 64),Z6543,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4560 u100 100) u103 103),Z7375,(R Z772 u80 80)⟩,⟨(R u93 Z1535 93),Z5426,(R Z7820 u52 52),(R u93 Z1535 93)⟩,⟨Z2435,Z5994,Z2435,Z2435⟩,⟨Z3498,Z6754,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3506,Z6759,(R u1 Z12 1)⟩,⟨Z780,(R Z4584 u100 100),(R Z7384 u52 52),Z780⟩,⟨(R u29 Z1556 29),Z5439,(R Z7835 u52 52),(R u29 Z1556 29)⟩,⟨Z2457,(R Z6008 u52 52),Z2457,Z2457⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3696,Z6859,(R (R Z191 u84 84) u100 100)⟩,⟨Z1099,(R Z4928 u102 102),(R (R Z7474 u52 52) u80 80),Z1099⟩,⟨Z1833,(R (R Z5571 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u49 Z2682 49),Z6198,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z478,Z4106,Z7091,Z478⟩,⟨Z1321,(R Z5064 u102 102),(R Z7574 u88 88),Z1321⟩,⟨Z2170,(R Z5682 u103 103),Z2170,Z2170⟩,⟨Z2893,Z6382,Z2893,Z2893⟩⟩,⟨⟨Z575,(R Z4338 u103 103),(R Z7242 u52 52),Z575⟩,⟨(R u20 Z1427 20),Z5217,Z7695,(R u20 Z1427 20)⟩,⟨(R Z2290 u100 100),(R (R (R Z5788 u63 63) u100 100) u127 127),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u64 Z3280 64),(R Z6548 u52 52),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R Z6783 u80 80),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4630 u103 103),(R Z7409 u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1627,(R Z5467 u100 100),Z1627,Z1627⟩,⟨(R u113 Z2509 113),Z6059,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3737,(R Z6939 u80 80),(R u72 Z275 72)⟩,⟨Z1141,Z4977,(R Z7501 u88 88),Z1141⟩,⟨Z1950,(R Z5600 u103 103),Z1950,Z1950⟩,⟨Z2764,Z6256,Z2764,Z2764⟩⟩,⟨⟨Z504,(R Z4156 u102 102),(R Z7139 u52 52),Z504⟩,⟨Z1353,(R Z5117 u100 100),Z7607,Z1353⟩,⟨Z2189,(R Z5713 u100 100),Z2189,Z2189⟩,⟨Z2979,(R Z6426 u52 52),Z2979,Z2979⟩⟩,⟨⟨Z599,(R Z4390 u103 103),(R Z7281 u52 52),Z599⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5248 u100 100),(R Z7735 u52 52),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,Z6588,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,Z6807,(R u65 Z67 65)⟩,⟨Z962,(R (R Z4691 u63 63) u127 127),(R (R Z7432 u80 80) u88 88),Z962⟩,⟨Z1712,Z5497,Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R Z6112 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3823,(R Z6980 u88 88),(R u72 Z328 72)⟩,⟨Z1172,(R Z5004 u103 103),Z7519,Z1172⟩,⟨Z2042,(R Z5621 u102 102),Z2042,Z2042⟩,⟨(R Z2809 u63 63),(R (R Z6304 u80 80) u88 88),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z538,Z4194,Z7179,Z538⟩,⟨Z1388,(R (R Z5149 u100 100) u103 103),(R Z7644 u88 88),Z1388⟩,⟨Z2236,Z5734,Z2236,Z2236⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6466 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4467 u63 63) u127 127),Z7313,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5271 u100 100),(R Z7756 u52 52),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),(R (R Z5852 u63 63) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3390,Z6634,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,Z6829,(R u65 Z115 65)⟩,⟨(R u20 Z1003 20),Z4906,(R Z7454 u80 80),(R u20 Z1003 20)⟩,⟨Z1789,Z5535,Z1789,Z1789⟩,⟨(R u113 Z2603 113),(R Z6146 u52 52),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3881,(R Z7068 u80 80),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u20 Z1212 20),(R Z5034 u103 103),Z7542,(R u20 Z1212 20)⟩,⟨Z2133,(R (R Z5652 u63 63) u127 127),Z2133,Z2133⟩,⟨(R u64 Z2849 64),(R Z6331 u80 80),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z559,Z4246,(R Z7200 u80 80),Z559⟩,⟨Z1411,Z5176,(R Z7668 u88 88),Z1411⟩,⟨(R u60 Z2252 60),(R (R Z5763 u100 100) u103 103),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6510 u52 52),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z722,Z4536,Z7349,Z722⟩,⟨(R u29 Z1508 29),(R (R Z5297 u63 63) u127 127),Z7792,(R u29 Z1508 29)⟩,⟨Z2382,Z5966,Z2382,Z2382⟩,⟨Z3458,(R Z6719 u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3530,(R Z6767 u88 88),(R u65 Z21 65)⟩,⟨Z787,(R (R Z4592 u102 102) u103 103),Z7395,Z787⟩,⟨(R u93 Z1580 93),(R Z5445 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2483 u80 80),Z6016,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,Z6865,(R u65 Z221 65)⟩,⟨Z1111,(R (R Z4936 u63 63) u127 127),(R Z7481 u80 80),Z1111⟩,⟨(R u45 Z1873 45),Z5582,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2719 113),Z6206,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z488,Z4122,Z7100,Z488⟩,⟨Z1328,Z5068,Z7579,Z1328⟩,⟨Z2176,Z5689,Z2176,Z2176⟩,⟨(R u113 Z2933 113),(R Z6402 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z579,Z4351,Z7249,Z579⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5224,Z7703,(R u60 (R u20 Z1431 20) 60)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5798 u102 102),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R u64 Z3284 64),Z6556,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,(R (R Z6787 u52 52) u80 80),(R u1 Z38 1)⟩,⟨(R u20 Z894 20),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7416 u80 80),(R u20 Z894 20)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5473 u102 102) u103 103),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2513 113),Z6068,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3758,(R Z6947 u88 88),(R u72 Z285 72)⟩,⟨(R Z1145 u88 88),(R Z4981 u100 100),(R Z7505 u88 88),(R Z1145 u88 88)⟩,⟨Z1995,Z5606,Z1995,Z1995⟩,⟨Z2775,(R Z6270 u52 52),Z2775,Z2775⟩⟩,⟨⟨Z509,Z4163,(R Z7146 u52 52),Z509⟩,⟨Z1357,(R Z5128 u100 100),Z7615,Z1357⟩,⟨Z2209,(R Z5718 u102 102),Z2209,Z2209⟩,⟨Z2992,Z6434,Z2992,Z2992⟩⟩,⟨⟨Z606,(R (R Z4418 u63 63) u127 127),(R Z7296 u80 80),Z606⟩,⟨(R u29 Z1476 29),Z5253,Z7739,(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,Z6604,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,Z6811,(R u65 Z71 65)⟩,⟨(R Z984 u84 84),(R (R Z4705 u63 63) u127 127),(R Z7437 u80 80),(R Z984 u84 84)⟩,⟨Z1735,(R (R Z5505 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u113 Z2552 113),(R Z6122 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3854,(R Z7003 u52 52),(R u72 Z334 72)⟩,⟨Z1194,Z5010,(R Z7525 u52 52),Z1194⟩,⟨(R Z2055 u8 8),(R (R (R Z5631 u63 63) u103 103) u127 127),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2820,(R Z6311 u80 80),Z2820,Z2820⟩⟩,⟨⟨Z543,Z4211,Z7185,Z543⟩,⟨Z1392,(R Z5153 u100 100),(R Z7648 u88 88),Z1392⟩,⟨Z2240,Z5741,Z2240,Z2240⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6474 u88 88),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z671,Z4507,(R Z7320 u88 88),Z671⟩,⟨(R u93 Z1495 93),(R (R Z5277 u102 102) u103 103),Z7771,(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),(R (R Z5859 u63 63) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3422,(R Z6658 u52 52),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3674,(R Z6833 u52 52),(R u65 Z125 65)⟩,⟨Z1042,(R Z4912 u102 102),(R Z7458 u80 80),Z1042⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5542 u100 100) u102 102),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2613 113),Z6154,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4052,(R (R Z7076 u52 52) u80 80),(R u65 Z434 65)⟩,⟨(R Z1225 u8 8),Z5038,Z7549,(R Z1225 u8 8)⟩,⟨Z2150,Z5658,Z2150,Z2150⟩,⟨Z2856,(R Z6342 u80 80),Z2856,Z2856⟩⟩,⟨⟨Z563,(R (R Z4252 u63 63) u127 127),Z7207,Z563⟩,⟨(R u20 Z1415 20),(R (R Z5182 u63 63) u127 127),(R (R Z7673 u52 52) u88 88),(R u20 Z1415 20)⟩,⟨(R u60 Z2256 60),(R Z5769 u100 100),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 Z3169 64),Z6520,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z742,(R (R Z4550 u63 63) u127 127),Z7360,Z742⟩,⟨(R u93 Z1528 93),(R (R Z5306 u63 63) u127 127),(R Z7804 u52 52),(R u93 Z1528 93)⟩,⟨(R u45 Z2393 45),Z5980,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3464,Z6743,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,Z6774,(R u65 Z25 65)⟩,⟨Z796,(R Z4603 u102 102),(R Z7401 u80 80),Z796⟩,⟨(R u93 Z1591 93),(R Z5454 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6030,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R Z6872 u52 52),(R u65 Z233 65)⟩,⟨Z1119,Z4960,Z7490,Z1119⟩,⟨Z1937,(R Z5588 u100 100),Z1937,Z1937⟩,⟨Z2748,Z6218,Z2748,Z2748⟩⟩,⟨⟨Z496,Z4136,(R Z7110 u88 88),Z496⟩,⟨Z1333,(R Z5093 u102 102),(R Z7591 u52 52),Z1333⟩,⟨Z2180,(R (R Z5701 u63 63) u127 127),Z2180,Z2180⟩,⟨(R u60 Z2947 60),Z6410,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z583,Z4363,(R Z7259 u52 52),Z583⟩,⟨Z1442,Z5236,(R Z7712 u52 52),Z1442⟩,⟨(R u45 Z2300 45),(R Z5809 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3320,Z6574,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,Z6795,(R u1 Z42 1)⟩,⟨(R Z930 u84 84),Z4660,(R (R Z7423 u80 80) u88 88),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6078 u52 52),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3763,(R Z6953 u52 52),Z300⟩,⟨Z1151,Z4989,(R Z7509 u88 88),Z1151⟩,⟨Z2001,(R Z5610 u100 100),Z2001,Z2001⟩,⟨(R Z2783 u102 102),Z6282,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z513,Z4172,(R Z7158 u52 52),Z513⟩,⟨Z1368,(R Z5138 u100 100),Z7625,Z1368⟩,⟨Z2217,(R (R (R Z5724 u63 63) u102 102) u127 127),Z2217,Z2217⟩,⟨(R Z2996 u124 124),Z6444,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4436 u102 102),(R Z7302 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1483 29),(R Z5260 u103 103),Z7745,(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),Z5838,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,Z6612,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R Z6819 u88 88),(R u1 Z90 1)⟩,⟨(R u20 Z990 20),Z4716,(R Z7444 u80 80),(R u20 Z990 20)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5519,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2556 113),Z6130,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3868,(R Z7022 u52 52),(R u72 Z380 72)⟩,⟨(R Z1198 u88 88),(R Z5015 u100 100),(R Z7533 u52 52),(R Z1198 u88 88)⟩,⟨Z2083,(R (R Z5637 u63 63) u127 127),Z2083,Z2083⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6316 u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z547,(R Z4219 u102 102),(R Z7191 u80 80),Z547⟩,⟨Z1396,(R Z5158 u102 102),(R Z7653 u88 88),Z1396⟩,⟨Z2244,(R (R Z5749 u63 63) u127 127),Z2244,Z2244⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z6486 u88 88),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z694,(R Z4519 u102 102),(R Z7333 u88 88),Z694⟩,⟨(R u93 Z1499 93),(R Z5283 u102 102),(R Z7776 u52 52),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),(R (R Z5868 u63 63) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3433,(R Z6666 u52 52),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,Z6845,(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),Z4917,(R Z7463 u80 80),(R u93 Z1076 93)⟩,⟨Z1819,(R Z5547 u100 100),Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z6164,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,Z4070,(R Z7083 u88 88),Z455⟩,⟨(R u93 Z1281 93),(R (R Z5046 u63 63) u127 127),(R Z7554 u52 52),(R u93 Z1281 93)⟩,⟨Z2157,(R Z5666 u100 100),Z2157,Z2157⟩,⟨Z2872,Z6358,Z2872,Z2872⟩⟩,⟨⟨Z567,Z4320,(R Z7227 u88 88),Z567⟩,⟨Z1419,(R (R Z5192 u63 63) u127 127),(R Z7678 u88 88),Z1419⟩,⟨Z2260,(R Z5774 u100 100),Z2260,Z2260⟩,⟨(R Z3207 u128 128),Z6536,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z748,(R (R Z4556 u100 100) u102 102),Z7368,Z748⟩,⟨(R u93 Z1532 93),Z5418,Z7815,(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),Z5988,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3472,Z6750,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3543,(R Z6779 u80 80),(R u65 Z29 65)⟩,⟨(R Z803 u8 8),(R (R (R Z4618 u63 63) u102 102) u127 127),(R (R Z7405 u52 52) u80 80),(R Z803 u8 8)⟩,⟨Z1623,Z5460,Z1623,Z1623⟩,⟨(R u49 Z2505 49),Z6046,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3722,(R (R Z6934 u80 80) u88 88),(R Z268 u8 8)⟩,⟨Z1128,(R (R Z4965 u63 63) u127 127),Z7494,Z1128⟩,⟨Z1946,Z5596,Z1946,Z1946⟩,⟨Z2754,(R Z6246 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z500,Z4148,(R Z7116 u88 88),Z500⟩,⟨Z1344,(R Z5105 u100 100),(R Z7599 u52 52),Z1344⟩,⟨Z2185,(R (R Z5708 u100 100) u102 102),Z2185,Z2185⟩,⟨(R u60 Z2961 60),Z6418,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z590,(R (R Z4368 u63 63) u127 127),(R Z7272 u52 52),Z590⟩,⟨(R (R Z1461 u84 84) u124 124),Z5242,(R Z7719 u52 52),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2304 45),(R (R (R Z5816 u63 63) u102 102) u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3328,(R Z6580 u52 52),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3594,Z6799,(R u65 Z63 65)⟩,⟨Z934,(R (R Z4671 u63 63) u127 127),(R (R Z7427 u80 80) u88 88),Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5492,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6088,Z2522,Z2522⟩⟩,⟨⟨(R Z321 u8 8),Z3813,(R Z6973 u88 88),(R Z321 u8 8)⟩,⟨Z1160,(R Z4994 u103 103),Z7514,Z1160⟩,⟨Z2033,(R Z5615 u100 100),Z2033,Z2033⟩,⟨Z2787,(R Z6298 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z531,Z4183,Z7168,Z531⟩,⟨Z1381,Z5142,(R (R Z7637 u52 52) u88 88),Z1381⟩,⟨Z2222,(R Z5728 u103 103),Z2222,Z2222⟩,⟨(R u60 Z3009 60),(R Z6458 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z618,Z4454,Z7309,Z618⟩,⟨(R u93 Z1487 93),Z5264,Z7751,(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z5845,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3384,Z6620,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R (R Z6823 u52 52) u88 88),(R u1 Z101 1)⟩,⟨(R u20 Z995 20),(R (R Z4730 u63 63) u127 127),(R Z7448 u80 80),(R u20 Z995 20)⟩,⟨Z1765,(R Z5524 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6136,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3876,Z7054,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1203,(R (R Z5021 u102 102) u103 103),Z7537,Z1203⟩,⟨(R u109 Z2116 109),Z5645,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2842 64),(R Z6323 u80 80),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z554,Z4227,(R Z7195 u80 80),Z554⟩,⟨Z1406,(R Z5167 u103 103),(R (R Z7661 u52 52) u88 88),Z1406⟩,⟨(R u60 Z2248 60),(R (R Z5757 u100 100) u102 102),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3068 60),Z6500,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4527,(R Z7340 u88 88),(R Z718 u80 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z5291 u63 63) u103 103) u127 127),(R Z7783 u52 52),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),Z5954,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3452,Z6678,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3688,Z6853,(R u20 Z161 20)⟩,⟨Z1091,Z4923,(R Z7469 u80 80),Z1091⟩,⟨Z1825,(R Z5559 u103 103),Z1825,Z1825⟩,⟨(R (R Z2677 u84 84) u100 100),Z6182,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z471,(R Z4087 u102 102),Z7087,Z471⟩,⟨(R u93 Z1293 93),(R (R Z5056 u63 63) u127 127),(R Z7568 u88 88),(R u93 Z1293 93)⟩,⟨Z2162,(R Z5675 u102 102),Z2162,Z2162⟩,⟨(R Z2889 u88 88),Z6368,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z571,(R Z4332 u100 100),(R Z7236 u88 88),Z571⟩,⟨(R u60 Z1423 60),(R Z5212 u100 100),Z7689,(R u60 Z1423 60)⟩,⟨Z2272,(R Z5781 u100 100),Z2272,Z2272⟩,⟨(R u64 (R u60 Z3276 60) 64),Z6544,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4564 u100 100),(R Z7377 u52 52),(R Z773 u80 80)⟩,⟨(R u93 Z1536 93),Z5427,(R Z7821 u52 52),(R u93 Z1536 93)⟩,⟨(R u64 Z2452 64),Z5996,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3500,Z6755,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36481 ok36481)
