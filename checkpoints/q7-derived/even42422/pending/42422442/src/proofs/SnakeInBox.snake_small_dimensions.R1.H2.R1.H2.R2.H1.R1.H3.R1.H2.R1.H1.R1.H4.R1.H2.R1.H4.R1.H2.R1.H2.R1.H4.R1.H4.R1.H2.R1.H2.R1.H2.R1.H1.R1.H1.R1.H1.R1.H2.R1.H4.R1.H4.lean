import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s26115 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080959575597277230) (lf 57349) (lf 57349)) (node (lf 11068532865973856059428) (lf 1080959575597350958) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 925793) (lf 1062950676525318200) (lf 925793) (lf 925793)) (lf 140203773452463)) (node (node (lf 7453250302387237781643) (lf 702645109854011416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 139653010145376) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332377) (lf 118760544075846) (lf 53332287332377) (lf 53332287332377)) (lf 140204310388959)) (node (node (lf 10671546515) (lf 8265096193911231774748) (lf 10671546515) (lf 10671546515)) (node (lf 4362575925) (lf 16846258284) (lf 4362575925) (lf 4362575925)) (lf 1827031) (lf 3506497)) (node (node (lf 1466531) (lf 8265042157312772997160) (lf 1466531) (lf 1466531)) (node (lf 12027736550504451858498) (lf 1147016) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 7986798663) (lf 878287699444989976))) (node (node (node (lf 1335443) (lf 1008913531800387648) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 1080962874132234292) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632852) (lf 82473304375316) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507192107241)) (node (node (lf 783713206178758790) (lf 95667712540696) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16577405079) (lf 138005219180662) (lf 16577405079) (lf 16577405079)) (node (lf 1008925627905638600) (lf 140753863966836) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 141304358904001)) (node (node (lf 84122774184073) (lf 7895981169550786134046) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523358271) (lf 1130537657895387172) (lf 8523358271) (lf 8523358271)) (lf 843877) (lf 3408215)) (node (node (lf 8412490009117514285188) (lf 783720898263105580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028807) (lf 15570370664) (lf 7047028807) (lf 7047028807)) (lf 13282128667113555558440) (lf 85767007789084))) (node (node (node (lf 7231862348606289805445) (lf 622659) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 532527) (lf 8855446067257749012544) (lf 532527) (lf 532527)) (node (lf 9002984002601856041108) (lf 107762206408726) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7852433461)) (node (node (lf 99516339626131) (lf 116558433779736) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953443865) (lf 138005084995700) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056415) (lf 8707836088069808390212) (lf 2056415) (lf 2056415)) (lf 3358995)) (node (node (lf 253979) (lf 116558836432926) (lf 253979) (lf 253979)) (node (lf 11806492703664705601592) (lf 1130534360702631992) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1990819) (lf 3228003)) (node (node (lf 57727112241189) (lf 900814488574951468) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874296258756) (lf 1062950676256882744) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 15906726091) (lf 1008895937332641822))) (node (node (node (lf 110511187370119) (lf 1144031961552699459) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466515) (lf 1144030862041055308) (lf 1466515) (lf 1466515)) (node (lf 135804250415255) (lf 135250937036836) (lf 135804250415255) (lf 135804250415255)) (lf 17114783975)) (node (node (lf 7822230220957683957892) (lf 94568469331996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11584834534455200006170) (lf 1130538756333289492) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 761885) (lf 3522847)) (node (node (lf 8117414155484147122316) (lf 94569274638376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 1130531064315183192) (lf 1728707) (lf 1728707)) (lf 15638241477) (lf 3187075)) (node (node (lf 128104447385737) (lf 123156845821996) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040681615) (lf 1098959682335047700) (lf 16040681615) (lf 16040681615)) (lf 130307833233580) (lf 783720904101576748)))) (node (node (node (node (lf 1106053) (lf 864790095440904244) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 117659421818926) (lf 103915460010125) (lf 103915460010125)) (node (lf 16309199059) (lf 972886380559138886) (lf 16309199059) (lf 16309199059)) (lf 1974385)) (node (node (lf 85771370446980) (lf 6346391613663047041048) (lf 85771370446980) (lf 85771370446980)) (node (lf 134702859460757) (lf 1269896) (lf 134702859460757) (lf 134702859460757)) (node (lf 12691760790363645214744) (lf 140750776959046) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 9408965512754617893054)) (node (node (lf 14429642887) (lf 123155772080156) (lf 14429642887) (lf 14429642887)) (node (lf 499765) (lf 16846323828) (lf 499765) (lf 499765)) (lf 1826975) (lf 3195205)) (node (node (lf 88255274378863047984037892) (lf 1080956277062467624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430052551) (lf 1163400) (lf 14430052551) (lf 14430052551)) (lf 15638257863) (lf 10939990040))) (node (node (node (lf 4630683653) (lf 12885450816) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 8265105214304626065460) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530389) (lf 129752305074196) (lf 119311307530389) (lf 119311307530389)) (lf 1153054011731837160)) (node (node (lf 12013707411) (lf 98966247473176) (lf 12013707411) (lf 12013707411)) (node (lf 16577454247) (lf 1269900) (lf 16577454247) (lf 16577454247)) (node (lf 778333) (lf 8560118002699601379364) (lf 778333) (lf 778333)) (lf 141304291786944)) (node (node (lf 119309428007063) (lf 7084333437505344225310) (lf 119309428007063) (lf 119309428007063)) (node (lf 1581247) (lf 1130511269750145062) (lf 1581247) (lf 1581247)) (lf 1925349) (lf 3277145)) (node (node (lf 10847144907794660253730) (lf 95669054717996) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 57730333745221) (lf 17180983424) (lf 57730333745221) (lf 57730333745221)) (lf 132506789404841) (lf 963877533110681628))) (node (node (node (lf 4765048839) (lf 1080980469741125716) (lf 4765048839) (lf 4765048839)) (node (lf 368681) (lf 9372026958916594040896) (lf 368681) (lf 368681)) (node (lf 65426915254343) (lf 134150485868566) (lf 65426915254343) (lf 65426915254343)) (lf 134706416615636)) (node (node (lf 99516339658901) (lf 131951596797976) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622745) (lf 138001058480184) (lf 12416622745) (lf 12416622745)) (node (lf 2056395) (lf 9445705852119044259910) (lf 2056395) (lf 2056395)) (lf 3408153)) (node (node (lf 1269907) (lf 9371954882630858309662) (lf 1269907) (lf 1269907)) (node (lf 1153027620231151800) (lf 1130522266879852612) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7315726437) (lf 3211625)) (node (node (lf 3825541157) (lf 109962706092076) (lf 3825541157) (lf 3825541157)) (node (lf 1044953874296258696) (lf 1098986070345678916) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7315742797) (lf 10603749406))) (node (node (node (lf 110512261111941) (lf 15033172035) (lf 110512261111941) (lf 110512261111941)) (node (lf 31339638464533) (lf 1144037459110920268) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 108863999754296) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056435)) (node (node (lf 47830836371475) (lf 810733699934355484) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548443) (lf 1153059503383511062) (lf 1548443) (lf 1548443)) (lf 123160135106716) (lf 3309861)) (node (node (lf 1288081174635470874) (lf 8855220874082240544808) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 97926681115943860034904130) (lf 1153059507812696152) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 15906676901) (lf 3416479)) (node (node (lf 1044928033423917192) (lf 7379508373079091216430) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 122059348295822) (lf 12349177912) (lf 122059348295822) (lf 122059348295822)) (lf 13503521126143666995246) (lf 900814488306286627)))) (node (node (node (node (lf 1597573) (lf 12080930868) (lf 1597573) (lf 1597573)) (node (lf 846771849111306380) (lf 131953073193006) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8929188018558074372242) (lf 1099008060846669932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7584211049)) (node (node (lf 94568470126724) (lf 9371657641756916432920) (lf 94568470126724) (lf 94568470126724)) (node (lf 9002857885867424759956) (lf 138001058431032) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441764505) (lf 129757942218856) (lf 119311441764505) (lf 119311441764505)) (lf 8658083905)) (node (node (lf 48929945346069) (lf 6346436652957855711262) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559221) (lf 17181925504) (lf 12953559221) (lf 12953559221)) (lf 141302345490649) (lf 3162439)) (node (node (lf 125905692598437) (lf 117659019165736) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503909063) (lf 1098959682066612244) (lf 15503909063) (lf 15503909063)) (lf 16040911015) (lf 1143997876692082712))) (node (node (node (lf 11074084997) (lf 1080973872671359048) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664260750) (lf 139650057355316) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771141) (lf 9002749779680795328532) (lf 134704738771141) (lf 134704738771141)) (lf 140753663525096)) (node (node (lf 46732801122323) (lf 105563317338136) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107989974287270038) (lf 138001058463800) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12765570287955020955674) (lf 7969885243834116915238) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 141303352131776)) (node (node (lf 119309428007049) (lf 810734799445983262) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564847) (lf 1130533259983028262) (lf 1564847) (lf 1564847)) (lf 1925351) (lf 3539291)) (node (node (lf 127005338443943) (lf 8264952087519248678956) (lf 127005338443943) (lf 127005338443943)) (node (lf 110514274869385) (lf 972867688593031204) (lf 110514274869385) (lf 110514274869385)) (lf 132506789159081) (lf 10940022812))) (node (node (node (lf 13355786375) (lf 14227767363) (lf 13355786375) (lf 13355786375)) (node (lf 532521) (lf 13422395464) (lf 532521) (lf 532521)) (node (lf 103366625961301253300994070) (lf 9076626829067826954262) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 134705476960436)) (node (node (lf 99516339626117) (lf 9371657643955939688476) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288703145) (lf 138004548141164) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321749) (lf 8781713156148537688168) (lf 6510321749) (lf 6510321749)) (lf 3440925)) (node (node (lf 10478164998020038606868) (lf 6420241649148895789096) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140750441906360) (lf 1130537660042870852) (lf 140750441906360) (lf 140750441906360)) (lf 7852630117) (lf 3244399)) (node (node (lf 101716168335525) (lf 1080958476085723180) (lf 101716168335525) (lf 101716168335525)) (node (lf 5167996939) (lf 1044953869933412440) (lf 5167996939) (lf 5167996939)) (lf 7315693645) (lf 954870334661230632))) (node (node (node (lf 900812293645844612) (lf 16107462768) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93089501971846011145191444) (lf 123159530176596) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1777753) (lf 135252279214136) (lf 1777753) (lf 1777753)) (lf 1711438234393477180)) (node (node (lf 10268893331) (lf 7822284264148849655836) (lf 10268893331) (lf 10268893331)) (node (lf 2056383) (lf 13153894427) (lf 2056383) (lf 2056383)) (lf 6510338079) (lf 3457325)) (node (node (lf 8191210140077751713934) (lf 8264952085320225423400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377215173) (lf 1153059508886437992) (lf 125908377215173) (lf 125908377215173)) (lf 9003074085041038983332) (lf 3359103)) (node (node (lf 11745468587) (lf 7896071250339426730030) (lf 11745468587) (lf 11745468587)) (node (lf 1071978770662473870) (lf 15570403432) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 132507192058031) (lf 1080958479508570156)))) (node (node (node (node (lf 1597575) (lf 900827140743299136) (lf 1597575) (lf 1597575)) (node (lf 8707709974640019669132) (lf 8265006135112823734324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610133) (lf 15973073006) (lf 64327403610133) (lf 64327403610133)) (lf 7584194665)) (node (node (lf 96217938911367) (lf 774702703892070424) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416606375) (lf 138004279656552) (lf 12416606375) (lf 12416606375)) (node (lf 123709622493385) (lf 134156257230956) (lf 123709622493385) (lf 123709622493385)) (lf 8657969217)) (node (node (lf 1261056275853262868) (lf 92369580261406) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12685058205) (lf 1130522264732368932) (lf 12685058205) (lf 12685058205)) (lf 1153045214564942040) (lf 3375445)) (node (node (lf 125906229502117) (lf 9371954888128416448552) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 12349145144) (lf 4899528773) (lf 4899528773)) (lf 1908841) (lf 810733699330375708))) (node (node (node (lf 13221601413) (lf 116559171977292) (lf 13221601413) (lf 13221601413)) (node (lf 4362461229) (lf 1144019866924712000) (lf 4362461229) (lf 4362461229)) (node (lf 134704470204565) (lf 9002983966861419020308) (lf 134704470204565) (lf 134704470204565)) (lf 16577880275)) (node (node (lf 46732801187861) (lf 1080947480969445400) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 138003205947480) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 9076689898154307928120) (lf 2056413) (lf 2056413)) (lf 3416479)) (node (node (lf 7969822186296669536392) (lf 105563719991326) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114325167) (lf 1130511270958104632) (lf 17114325167) (lf 17114325167)) (lf 1990891) (lf 3490145)) (node (node (lf 8486285992611741450374) (lf 8265006130714777223212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107668906181) (lf 882796795557085222) (lf 128107668906181) (lf 128107668906181)) (lf 1080992019110232232) (lf 864780749256523806))) (node (node (node (lf 11208417415) (lf 1080981571400237142) (lf 11208417415) (lf 11208417415)) (node (lf 3557187603) (lf 131954818023496) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748119) (lf 91270471270436) (lf 119311441748119) (lf 119311441748119)) (lf 1684411689229664342)) (node (node (lf 6641530511650192507012) (lf 8855193845887406506012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 864792845361676440) (lf 1130504671472320532) (lf 864792845361676440) (lf 864792845361676440)) (lf 761941) (lf 3359007)) (node (node (lf 846763051944411276) (lf 774711499985092648) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 680003) (lf 1130531063107223622) (lf 680003) (lf 680003)) (lf 7852564517) (lf 3277173)) (node (node (lf 128105521160359) (lf 8855401020266358947884) (lf 128105521160359) (lf 128105521160359)) (node (lf 7315497035) (lf 1163404) (lf 7315497035) (lf 7315497035)) (lf 132507057823917) (lf 11275624488))) (node (node (node (lf 9597722763) (lf 17046986878) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 131955757547606) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348809) (lf 127556503011396) (lf 53332287348809) (lf 53332287348809)) (lf 14093889002892771967038)) (node (node (lf 118208171548823) (lf 109961632350236) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056363) (lf 13288824902) (lf 2056363) (lf 2056363)) (lf 15101321431) (lf 3391803)) (node (node (lf 417827) (lf 8855301938875533361192) (lf 417827) (lf 417827)) (node (lf 1026930679425286276) (lf 1130538762373087342) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7047274567) (lf 3506559)) (node (node (lf 15772016811) (lf 9371810776238875213870) (lf 15772016811) (lf 15772016811)) (node (lf 794701) (lf 16509927542) (lf 794701) (lf 794701)) (lf 17114718443) (lf 11543273516))))) (node (node (node (node (node (lf 286725) (lf 11678277678) (lf 286725) (lf 286725)) (node (lf 95119232770189) (lf 11677564974) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 891820487754694724) (lf 1728595) (lf 1728595)) (lf 16040911023)) (node (node (lf 95118293049483) (lf 8264843990133075312664) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025317) (lf 139654083887216) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972287513) (lf 127556637229126) (lf 48933972287513) (lf 48933972287513)) (lf 9445881521099734106334)) (node (node (lf 14429642899) (lf 116558702215196) (lf 14429642899) (lf 14429642899)) (node (lf 4362575901) (lf 15973179502) (lf 4362575901) (lf 4362575901)) (lf 17114587351) (lf 3522881)) (node (node (lf 1351717) (lf 8855337967672552390696) (lf 1351717) (lf 1351717)) (node (lf 12027664485213765386246) (lf 108861047504966) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 6912794663) (lf 810737553325326360))) (node (node (node (lf 1597587) (lf 1080969474624847936) (lf 1597587) (lf 1597587)) (node (lf 96218744414351) (lf 12080218164) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726246480931749908) (lf 101165002326036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 141303419363565)) (node (node (lf 1543675923) (lf 7084360455804573614104) (lf 1543675923) (lf 1543675923)) (node (lf 16577355943) (lf 140754333794432) (lf 16577355943) (lf 16577355943)) (node (lf 1008925627905638552) (lf 6789149506826970382372) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 141304358772929)) (node (node (lf 119307280507029) (lf 8264916051025648255006) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228243487) (lf 1130538757407031332) (lf 4228243487) (lf 4228243487)) (lf 942183) (lf 3424599)) (node (node (lf 8412526037914533249156) (lf 7895990184446622285868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333745223) (lf 15838806124) (lf 57730333745223) (lf 57730333745223)) (lf 13282160193960348811304) (lf 107212853313564))) (node (node (node (lf 1105927) (lf 1597516) (lf 1105927) (lf 1105927)) (node (lf 7583834159) (lf 123158187999296) (lf 7583834159) (lf 7583834159)) (node (lf 9003002017000365523092) (lf 108861718052886) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13724904574675183108148)) (node (node (lf 117108525670547) (lf 8855401009271242670104) (lf 117108525670547) (lf 117108525670547)) (node (lf 1405154423310975000) (lf 138005219213430) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1826971) (lf 8781623064364780814404) (lf 1826971) (lf 1826971)) (lf 3277077)) (node (node (lf 221203) (lf 117658348077086) (lf 221203) (lf 221203)) (node (lf 141300197744825) (lf 1130537659237564472) (lf 141300197744825) (lf 141300197744825)) (lf 1597603) (lf 3260771)) (node (node (lf 3825541159) (lf 7822320301741961707564) (lf 3825541159) (lf 3825541159)) (node (lf 972888033719779464) (lf 891820487486259268) (lf 972888033719779464) (lf 972888033719779464)) (lf 15906726059) (lf 1080953531370700830))) (node (node (node (lf 110512261111943) (lf 1080987066810892384) (lf 110512261111943) (lf 110512261111943)) (node (lf 1990835) (lf 1080981565829988428) (lf 1990835) (lf 1990835)) (node (lf 135804116066455) (lf 140748495257636) (lf 135804116066455) (lf 135804116066455)) (lf 17114783959)) (node (node (lf 7822230220957885309060) (lf 8264925057125391384604) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564861) (lf 1153059503249293332) (lf 1564861) (lf 1564861)) (lf 15101305045) (lf 3178789)) (node (node (lf 1302559) (lf 7084333443002902364200) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 1130533263338471512) (lf 46734412161093) (lf 46734412161093)) (lf 15638241445) (lf 3219847)) (node (node (lf 128105521160329) (lf 9371954890327439704108) (lf 128105521160329) (lf 128105521160329)) (node (lf 14966907023) (lf 10067476502) (lf 14966907023) (lf 14966907023)) (lf 131957302001836) (lf 810742501865848876)))) (node (node (node (node (lf 1138821) (lf 98961147199523) (lf 1138821) (lf 1138821)) (node (lf 130304812884133) (lf 8855446057362144362542) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916691) (lf 1044943974597197894) (lf 14295916691) (lf 14295916691)) (lf 62129856946281)) (node (node (lf 94567463469188) (lf 7084261376612771282968) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702322458773) (lf 2056328) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691792317210304249880) (lf 127557845188696) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 2105473)) (node (node (lf 7895918115861830975622) (lf 9371954881531346681884) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094009373) (lf 16510050422) (lf 4094009373) (lf 4094009373)) (lf 17114587295) (lf 3260741)) (node (node (lf 88255274414891845003001860) (lf 11274911784) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503794375) (lf 90169484050468) (lf 15503794375) (lf 15503794375)) (lf 15638257831) (lf 10201096216))) (node (node (node (lf 4630814725) (lf 13087801408) (lf 4630814725) (lf 4630814725)) (node (lf 855780147877691534) (lf 117659824472116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 117112149942421) (lf 134150351650836) (lf 117112149942421) (lf 117112149942421)) (lf 132507124990184)) (node (node (lf 14161207443) (lf 864774696439644184) (lf 14161207443) (lf 14161207443)) (node (lf 16577257623) (lf 2056332) (lf 16577257623) (lf 16577257623)) (node (lf 761931) (lf 9445777891021384646692) (lf 761931) (lf 761931)) (lf 141304291655872)) (node (node (lf 101715094446217) (lf 8264925058224903012382) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575599) (lf 1130512369261789222) (lf 12953575599) (lf 12953575599)) (lf 1990885) (lf 3359067)) (node (node (lf 88859811084653856798556166) (lf 9371729710346070769708) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 747687707224096804) (lf 7047159881) (lf 7047159881)) (lf 132506789388489) (lf 1008913529384468508))) (node (node (node (lf 9597689991) (lf 1080980466318344259) (lf 9597689991) (lf 9597689991)) (node (lf 532525) (lf 139650862661696) (lf 532525) (lf 532525)) (node (lf 48934106488855) (lf 135249997512726) (lf 48934106488855) (lf 48934106488855)) (lf 134706416615604)) (node (node (lf 117108525703317) (lf 139648178307096) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526441) (lf 138001863786564) (lf 12953526441) (lf 12953526441)) (node (lf 1663131) (lf 9076843028238220197958) (lf 1663131) (lf 1663131)) (lf 3424537)) (node (node (lf 1269899) (lf 131951999451166) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 1130531062973005892) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7852597349) (lf 3260777)) (node (node (lf 7046766629) (lf 9371846803936382615596) (lf 7046766629) (lf 7046766629)) (node (lf 1044953874296242312) (lf 972886380290703430) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7315742765) (lf 1144003926154002462))) (node (node (node (lf 110512261243017) (lf 15033983072) (lf 110512261243017) (lf 110512261243017)) (node (lf 64325255864357) (lf 16107044940) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076770979996205891734) (lf 118759604551736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056427)) (node (node (lf 47830836371463) (lf 8264952078723155656732) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056381) (lf 16845668388) (lf 2056381) (lf 2056381)) (lf 1826911) (lf 3326245)) (node (node (lf 855771350710796430) (lf 95668786282536) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926090784102505085681668) (lf 1130533264412213352) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16443547845) (lf 3441021)) (node (node (lf 8560118005452542083208) (lf 98967723868206) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130855441318030) (lf 13154484292) (lf 130855441318030) (lf 130855441318030)) (lf 16175194347) (lf 900814488306475052)))) (node (node (node (node (lf 1138823) (lf 12080144436) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674276) (lf 139649654702126) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1744981) (lf 9933275156) (lf 1744981) (lf 1744981)) (lf 7584211049)) (node (node (lf 96217938911371) (lf 6641584554839210524696) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 138001863737412) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 130857453863016) (lf 123709622509769) (lf 123709622509769)) (lf 70927023743073)) (node (node (lf 48932092846103) (lf 6420223629252828135454) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559213) (lf 1130494776941264932) (lf 12953559213) (lf 12953559213)) (lf 141302345474265) (lf 3211591)) (node (node (lf 99517145063557) (lf 9371909852132142661672) (lf 99517145063557) (lf 99517145063557)) (node (lf 14430036103) (lf 10067443734) (lf 14430036103) (lf 14430036103)) (lf 16577781959) (lf 878288799225069596))) (node (node (node (lf 13221568645) (lf 1080973874818842696) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664227982) (lf 109964048269376) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307415701) (lf 9002758786880050085908) (lf 119311307415701) (lf 119311307415701)) (lf 7986913395)) (node (node (lf 29139004497941) (lf 7822320290746845429784) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986675349635222) (lf 138001863770180) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1827037) (lf 9445777892120896274470) (lf 1827037) (lf 1827037)) (lf 3187075)) (node (node (lf 828746454143238280) (lf 8855247890182446678046) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564831) (lf 1130534359494672422) (lf 1564831) (lf 1564831)) (lf 1990887) (lf 3318163)) (node (node (lf 11342766215) (lf 8855247897879028072492) (lf 11342766215) (lf 11342766215)) (node (lf 128107668906183) (lf 1044925282631090212) (lf 128107668906183) (lf 128107668906183)) (lf 1080992019110461640) (lf 10469531676))) (node (node (node (lf 10134610055) (lf 14228676692) (lf 10134610055) (lf 10134610055)) (node (lf 925737) (lf 7896161336625625464904) (lf 925737) (lf 925737)) (node (lf 103367511432038939215151126) (lf 8560181045397803286550) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023543)) (node (node (lf 117108525670533) (lf 6641584557038233780252) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288703129) (lf 138005085012084) (lf 106115288703129) (lf 106115288703129)) (node (lf 794717) (lf 9445831971600308535400) (lf 794717) (lf 794717)) (lf 3473693)) (node (node (lf 1279072875734867994) (lf 6641602578033813061672) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 565315) (lf 1130538759554515012) (lf 565315) (lf 565315)) (lf 7315693637) (lf 3285391)) (node (node (lf 92919941079177) (lf 11543347244) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925323) (lf 1098997065461956696) (lf 1925323) (lf 1925323)) (lf 7315497005) (lf 1008913530189774888))) (node (node (node (lf 7379454317793297612932) (lf 16107044931) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 93091568025198314593337364) (lf 131955623329876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 140749837434936) (lf 53332287348821) (lf 53332287348821)) (lf 1711431637323710524)) (node (node (lf 118207768879251) (lf 8265006121918684200988) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466539) (lf 13154607172) (lf 1466539) (lf 1466539)) (lf 8523604055) (lf 3424565)) (node (node (lf 303139) (lf 98967321215016) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 1130534364192292972) (lf 117111478853765) (lf 117111478853765)) (lf 1892455) (lf 3383707)) (node (node (lf 11611234443) (lf 8265006131814288850990) (lf 11611234443) (lf 11611234443)) (node (lf 7583932489) (lf 15838838892) (lf 7583932489) (lf 7583932489)) (lf 17114734831) (lf 1080958476085649452)))) (node (node (node (node (lf 1204363) (lf 954868679756505152) (lf 1204363) (lf 1204363)) (node (lf 1062952877763625100) (lf 105565196386356) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 16375726196) (lf 64327135043605) (lf 64327135043605)) (lf 925805)) (node (node (lf 10671480967) (lf 8855211858086892765208) (lf 10671480967) (lf 10671480967)) (node (lf 12819308711) (lf 138004548092012) (lf 12819308711) (lf 12819308711)) (node (lf 123709622493337) (lf 135255768875116) (lf 123709622493337) (lf 123709622493337)) (lf 8657838145)) (node (node (lf 10330573028832560988180) (lf 6420241643651337650206) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12684992669) (lf 1130531060825522212) (lf 12684992669) (lf 12684992669)) (lf 140752589668572) (lf 3424597)) (node (node (lf 125906229436549) (lf 131952670539816) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 13154451524) (lf 48933166964805) (lf 48933166964805)) (lf 13282160193960349040712) (lf 878300893853155356))) (node (node (node (lf 11074183301) (lf 116553870311491) (lf 11074183301) (lf 11074183301)) (node (lf 385069) (lf 116561118134336) (lf 385069) (lf 385069)) (node (lf 9003002018649834406084) (lf 9003074038853966594068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577880243)) (node (node (lf 83418980840614172431630340) (lf 10201169944) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542185) (lf 138004279689320) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810587) (lf 9076770962947600744504) (lf 1810587) (lf 1810587)) (lf 3449251)) (node (node (lf 972878684850667656) (lf 9371810767442782191646) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114325151) (lf 1130522266074546232) (lf 17114325151) (lf 17114325151)) (lf 1925315) (lf 3514795)) (node (node (lf 1384489) (lf 8855301941074556616748) (lf 1384489) (lf 1384489)) (node (lf 119310502109321) (lf 972868788104658982) (lf 119310502109321) (lf 119310502109321)) (lf 1080992018976014504) (lf 86866519416862))) (node (node (node (lf 13355901063) (lf 14362632278) (lf 13355901063) (lf 13355901063)) (node (lf 1482931) (lf 139651399532616) (lf 1482931) (lf 1482931)) (node (lf 122610110881991) (lf 101166076067876) (lf 122610110881991) (lf 122610110881991)) (lf 140204310421719)) (node (node (lf 7822122132367603810436) (lf 92369446043676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516157) (lf 1130533258775068692) (lf 516157) (lf 516157)) (lf 6241820701) (lf 3408159)) (node (node (lf 990878240020267148) (lf 7895981175048344272936) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1614019) (lf 1130533262130511942) (lf 1614019) (lf 1614019)) (lf 6778560549) (lf 3252619)) (node (node (lf 128104447402121) (lf 117659287601196) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315497029) (lf 9933258772) (lf 7315497029) (lf 7315497029)) (lf 131957302051044) (lf 11274838056))) (node (node (node (lf 13624254603) (lf 17046683715) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447589) (lf 139652339056726) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348761) (lf 134153572876356) (lf 53332287348761) (lf 53332287348761)) (lf 14093884494345342271550)) (node (node (lf 10268893319) (lf 954848888547278876) (lf 10268893319) (lf 10268893319)) (node (lf 2056347) (lf 16845946950) (lf 2056347) (lf 2056347)) (lf 1843423) (lf 3350935)) (node (node (lf 1351843) (lf 105564391079976) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 1153055655428358260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047274535) (lf 3539327)) (node (node (lf 8633859947400709554314) (lf 7822320302841473335342) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 925773) (lf 17181016192) (lf 925773) (lf 925773)) (lf 140203773485231) (lf 1144008871808360492))))) (node (node (node (node (node (lf 548871) (lf 11677491246) (lf 548871) (lf 548871)) (node (lf 130303739125925) (lf 116559910174766) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 972885281047511108) (lf 5839167571) (lf 5839167571)) (lf 17114718383)) (node (node (lf 95118293049477) (lf 8855139800492854706200) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025301) (lf 16845471880) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287234073) (lf 134153707094086) (lf 53332287234073) (lf 53332287234073)) (lf 9445881521099733975230)) (node (node (lf 10671546503) (lf 117658213859356) (lf 10671546503) (lf 10671546503)) (node (lf 532541) (lf 16846274670) (lf 532541) (lf 532541)) (lf 14967038111) (lf 3547567)) (node (node (lf 29140078370853) (lf 109962437656616) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736542807803314182) (lf 118756652154968) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040927463) (lf 954852741401444376))) (node (node (node (lf 7158066364012550996100) (lf 1080969471201927232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971431) (lf 8265096207105371308084) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311307530437) (lf 107762072190996) (lf 119311307530437) (lf 119311307530437)) (lf 141303419363561)) (node (node (lf 82814444134824463330082835) (lf 810731500911099928) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16577355927) (lf 137998642544660) (lf 16577355927) (lf 16577355927)) (node (lf 977398781112287384) (lf 8560036937906308562980) (lf 977398781112287384) (lf 977398781112287384)) (lf 141303419248833)) (node (node (lf 101715094462601) (lf 94568603549726) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341871) (lf 1153059504323035172) (lf 8523341871) (lf 8523341871)) (lf 106994141370981130044981282) (lf 3539287)) (node (node (lf 8412526040113556504708) (lf 8264925065921484406828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286981) (lf 16375677044) (lf 5973286981) (lf 5973286981)) (lf 13282160193960214593576) (lf 954852741669879836))) (node (node (node (lf 2617434119) (lf 139646433067075) (lf 2617434119) (lf 2617434119)) (node (lf 925743) (lf 9371954901322555981888) (lf 925743) (lf 925743)) (node (lf 9003002018649834291348) (lf 118757322850326) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 134706483601589)) (node (node (lf 117110136283283) (lf 117657945423896) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 2056334) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 9445705851019532632132) (lf 1728715) (lf 1728715)) (lf 3162391)) (node (node (lf 1286299) (lf 9371909846634584522782) (lf 1286299) (lf 1286299)) (node (lf 141300197728441) (lf 1153059505665212472) (lf 141300197728441) (lf 141300197728441)) (lf 8929278100447367282850) (lf 3309923)) (node (node (lf 7046766631) (lf 8265042159511796252716) (lf 7046766631) (lf 7046766631)) (node (lf 1044945627757707400) (lf 972885280779075652) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9224444023324234301610) (lf 1080971123556745246))) (node (node (node (lf 92919001325701) (lf 1080987068958376032) (lf 92919001325701) (lf 92919001325701)) (node (lf 1482805) (lf 14362001484) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 127554489745446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1144050111280365782)) (node (node (lf 1237015) (lf 95667980976156) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 16845553686) (lf 1548467) (lf 1548467)) (lf 15101304989) (lf 3195173)) (node (node (lf 1288081172555055126) (lf 7379481348182792060968) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 55531042086981) (lf 1130534362850115672) (lf 55531042086981) (lf 55531042086981)) (lf 16443613413) (lf 3375485)) (node (node (lf 828755251310133384) (lf 131952938975276) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040648847) (lf 11007000612) (lf 16040648847) (lf 16040648847)) (lf 1957999) (lf 864785697394393132)))) (node (node (node (node (lf 1204357) (lf 954862087988478004) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 123156980039726) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309215443) (lf 1044953870201847896) (lf 16309215443) (lf 16309215443)) (lf 7584211053)) (node (node (lf 94568470126730) (lf 711652309108768792) (lf 94568470126730) (lf 94568470126730)) (node (lf 6936804533563976614036) (lf 137999716253732) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509781) (lf 134154915053656) (lf 123709622509781) (lf 123709622509781)) (lf 8658083953)) (node (node (lf 1253401) (lf 131951865233436) (lf 1253401) (lf 1253401)) (node (lf 499757) (lf 16846340214) (lf 499757) (lf 499757)) (lf 1843297) (lf 3293509)) (node (node (lf 99517413531813) (lf 1144006672785178664) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512007) (lf 91268995678246) (lf 13490512007) (lf 13490512007)) (lf 16577847527) (lf 13087473688))) (node (node (node (lf 9463472261) (lf 1144019869408149568) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260774) (lf 123157382692916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007239381) (lf 135249863294996) (lf 134705007239381) (lf 134705007239381)) (lf 140753663541484)) (node (node (lf 7748434236364146507923) (lf 7822284261949826400280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855785096216887446) (lf 137999716286500) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 778323) (lf 8560118003799113007142) (lf 778323) (lf 778323)) (lf 1157564758318907584)) (node (node (lf 119307280490633) (lf 95668115193886) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575583) (lf 1130522264866586662) (lf 12953575583) (lf 12953575583)) (lf 1876163) (lf 3391835)) (node (node (lf 10847144904496058220550) (lf 7379508371979579588652) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 119310502125765) (lf 828752500516913188) (lf 119310502125765) (lf 119310502125765)) (lf 132506789388457) (lf 1080949679992627228))) (node (node (node (lf 10134560903) (lf 1080980471888609364) (lf 10134560903) (lf 10134560903)) (node (lf 7583834157) (lf 954873077803089992) (lf 7583834157) (lf 7583834157)) (node (lf 65426915254295) (lf 7305739397988488773654) (lf 65426915254295) (lf 65426915254295)) (lf 134706416484532)) (node (node (lf 99516071190661) (lf 6641539521041959993372) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526425) (lf 138003205963864) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956932425629850) (lf 9076843038133824847960) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375389)) (node (node (lf 1286173) (lf 9372026940224896368670) (lf 1286173) (lf 1286173)) (node (lf 140750441922748) (lf 1130533261996294212) (lf 140750441922748) (lf 140750441922748)) (lf 7047258181) (lf 3309929)) (node (node (lf 57728185999397) (lf 954857684640301100) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 1044943974328762438) (lf 1663051) (lf 1663051)) (lf 7584194637) (lf 774711505823563816))) (node (node (node (lf 756688309476966532) (lf 1144037461594194016) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 64325255864341) (lf 17046683724) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061472918) (lf 127555697705016) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8658002029)) (node (node (lf 10256777027746147745798) (lf 98966515908636) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564851) (lf 16845684774) (lf 1564851) (lf 1564851)) (lf 6510338135) (lf 3162407)) (node (node (lf 999903581552459926) (lf 7379508369780556333096) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 1130534363923857512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547813) (lf 3506557)) (node (node (lf 1044936279962468488) (lf 7379562416274619760686) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130856783528078) (lf 13288702022) (lf 130856783528078) (lf 130856783528078)) (lf 132507192090799) (lf 94568939356204)))) (node (node (node (node (lf 1204359) (lf 13087703092) (lf 1204359) (lf 1204359)) (node (lf 1062944631225090188) (lf 864790089602433076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610181) (lf 11141234726) (lf 64327403610181) (lf 64327403610181)) (lf 925807)) (node (node (lf 10671480971) (lf 92369177608216) (lf 10671480971) (lf 10671480971)) (node (lf 9002857884217955877012) (lf 138001997955142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509721) (lf 134155988795496) (lf 123709622509721) (lf 123709622509721)) (lf 70927023611969)) (node (node (lf 48932092846101) (lf 7084306415907579953182) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953559197) (lf 1130504672546062372) (lf 12953559197) (lf 12953559197)) (lf 1153045214564942040) (lf 3293511)) (node (node (lf 125906229469349) (lf 8855446054063609479208) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 11006967844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577781927) (lf 783712101566103580))) (node (node (node (lf 10000375941) (lf 13422362691) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 954868679756578880) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771093) (lf 9002893894868871446548) (lf 134704738771093) (lf 134704738771093)) (lf 16577896691)) (node (node (lf 46731190542357) (lf 109961363914776) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974287171734) (lf 138001997987910) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1810643) (lf 7969876246530466807864) (lf 1810643) (lf 1810643)) (lf 3293443)) (node (node (lf 972861642219094152) (lf 98966650126366) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2089151) (lf 1130537658029604902) (lf 2089151) (lf 2089151)) (lf 1892547) (lf 3375457)) (node (node (lf 11745419399) (lf 98967589650476) (lf 11745419399) (lf 11745419399)) (node (lf 119310502125705) (lf 1062939681140604964) (lf 119310502125705) (lf 119310502125705)) (lf 1080992019110461608) (lf 13087506460))) (node (node (node (lf 11208351879) (lf 1144030864524427348) (lf 11208351879) (lf 11208351879)) (node (lf 925761) (lf 117661166649416) (lf 925761) (lf 925761)) (node (lf 103367511405016791359471638) (lf 8560262110191096102934) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 69826975260759)) (node (node (lf 117110136348821) (lf 7822176177757792567324) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973658265) (lf 1130493676355878932) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321693) (lf 9445831973799331790956) (lf 6510321693) (lf 6510321693)) (lf 3490077)) (node (node (lf 103914386137229) (lf 7084324435803647606824) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 1153059506470518852) (lf 581699) (lf 581699)) (lf 7315693605) (lf 3342703)) (node (node (lf 128104447402149) (lf 8855392013067104190508) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663115) (lf 1062977064535949416) (lf 1663115) (lf 1663115)) (lf 110016382146554406048989228) (lf 1080956280485314600))) (node (node (node (lf 900812294652502150) (lf 16107724912) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 101716973740197) (lf 139652204838996) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603593) (lf 108864805060676) (lf 48934106603593) (lf 48934106603593)) (lf 2089087)) (node (node (lf 87421443301511) (lf 105563585773596) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056371) (lf 16845930564) (lf 2056371) (lf 2056371)) (lf 6376054815) (lf 3178809)) (node (node (lf 319523) (lf 7379562412976084877352) (lf 319523) (lf 319523)) (node (lf 1026937276696404162) (lf 1130537662727225452) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 7449944167) (lf 3408255)) (node (node (lf 15772000427) (lf 8855301942174068244526) (lf 15772000427) (lf 15772000427)) (node (lf 630857) (lf 15973056622) (lf 630857) (lf 630857)) (lf 140203907735727) (lf 11543085091)))) (node (node (node (node (lf 1335435) (lf 963875879145463872) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 109963242962996) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 16509943926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 925801)) (node (node (lf 11745222791) (lf 94568200896536) (lf 11745222791) (lf 11745222791)) (node (lf 12416508055) (lf 138004682309742) (lf 12416508055) (lf 12416508055)) (node (lf 119311307448473) (lf 135255903092846) (lf 119311307448473) (lf 119311307448473)) (lf 70926084087873)) (node (node (lf 1261056277933662230) (lf 7084324430306089467934) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 1564735) (lf 1130533259848810532) (lf 1564735) (lf 1564735)) (lf 140752589668568) (lf 3539285)) (node (node (lf 6641602578041397330052) (lf 139649252048936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259987013) (lf 13288669254) (lf 57729259987013) (lf 57729259987013)) (lf 13282160193960349040680) (lf 864776894858919964))) (node (node (node (lf 13221666949) (lf 117653516156995) (lf 13221666949) (lf 13221666949)) (node (lf 7583686701) (lf 9371900858127027437632) (lf 7583686701) (lf 7583686701)) (node (lf 8117540287063797563540) (lf 9445831925420820168724) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2007157)) (node (node (lf 86321931657363) (lf 7896161310237346398232) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953542169) (lf 138004548124780) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 9445624786226239815748) (lf 1827027) (lf 1827027)) (lf 3514795)) (node (node (lf 972878684850651272) (lf 109961766567966) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1581121) (lf 1130531062167699512) (lf 1581121) (lf 1581121)) (lf 1925283) (lf 3539297)) (node (node (lf 2751782949) (lf 105564659515436) (lf 2751782949) (lf 2751782949)) (node (lf 128106595131529) (lf 1044926382142717990) (lf 128106595131529) (lf 128106595131529)) (lf 7449976939) (lf 954852741804097566))) (node (node (node (lf 13356032135) (lf 14362001475) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 1080980466318344268) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 127554355527716) (lf 135804250415303) (lf 135804250415303)) (lf 17114783987)) (node (node (lf 7822230220957885309074) (lf 9371702679952213475356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516147) (lf 1130534358286712852) (lf 516147) (lf 516147)) (lf 761933) (lf 3440927)) (node (node (lf 990895282651873428) (lf 8264916056523206393896) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630403) (lf 1130534361642156102) (lf 1630403) (lf 1630403)) (lf 15906709733) (lf 3309943)) (node (node (lf 101716168319113) (lf 9371909854331165917228) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040681671) (lf 882786900220870676) (lf 16040681671) (lf 16040681671)) (lf 1080994218402152620) (lf 13087604776))) (node (node (node (lf 11476787339) (lf 17047249022) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447573) (lf 131956428636256) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106505241) (lf 135253084520516) (lf 48934106505241) (lf 48934106505241)) (lf 141304358953199)) (node (node (lf 118207768879239) (lf 1080949679992700956) (lf 118207768879239) (lf 118207768879239)) (node (lf 9224227824150015983770) (lf 16846094424) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 17114603743) (lf 3375425)) (node (node (lf 1368227) (lf 900812289551695912) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 1153059509691744372) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7986864231) (lf 734172511369134104)) (node (node (lf 1417261) (lf 109962840309806) (lf 1417261) (lf 1417261)) (node (lf 794697) (lf 972867688861466660) (lf 794697) (lf 794697)) (lf 16040943791) (lf 864786796906020910))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144009971319988270) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 9371900848231422787630) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430150867) (lf 1044942875085570116) (lf 14430150867) (lf 14430150867)) (lf 9372026984762366017710)) (node (node (lf 774704907278172292) (lf 85772107743256) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915996881045) (lf 16845488264) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691792317210438565960) (lf 135253218738246) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 9445881521099197104318)) (node (node (lf 14429708439) (lf 8855446047466539712540) (lf 14429708439) (lf 14429708439)) (node (lf 4094074909) (lf 16375832692) (lf 4094074909) (lf 4094074909)) (lf 2089183) (lf 3178821)) (node (node (lf 88255274414894044227608610) (lf 1008898681950797864) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217821732469624815622) (lf 81373391028244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577798375) (lf 1080971123154092056))) (node (node (node (lf 2483200005) (lf 12886237248) (lf 2483200005) (lf 2483200005)) (node (lf 131404458746023) (lf 116560312827956) (lf 131404458746023) (lf 131404458746023)) (node (lf 134704738771155) (lf 118757188632596) (lf 134704738771155) (lf 134704738771155)) (lf 141303419347177)) (node (node (lf 10134659219) (lf 8264952076524132401176) (lf 10134659219) (lf 10134659219)) (node (lf 12819161239) (lf 137998776762390) (lf 12819161239) (lf 12819161239)) (node (lf 1008925627905540248) (lf 9445480653445977653284) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 141304291786976)) (node (node (lf 119307280507017) (lf 9371720695450234617886) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341855) (lf 1130504672680280102) (lf 8523341855) (lf 8523341855)) (lf 1892581) (lf 3178841)) (node (node (lf 1368103) (lf 8855220876281263800364) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 16509894774) (lf 7047028805) (lf 7047028805)) (lf 132506789404873) (lf 954870333855924252))) (node (node (node (lf 4764917767) (lf 963886874261880899) (lf 4764917767) (lf 4764917767)) (node (lf 4362444841) (lf 131954281152576) (lf 4362444841) (lf 4362444841)) (node (lf 1761367) (lf 127553416003606) (lf 1761367) (lf 1761367)) (lf 134705544077493)) (node (node (lf 86321931657349) (lf 123155503644696) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416622761) (lf 137999850520614) (lf 12416622761) (lf 12416622761)) (node (lf 2056403) (lf 8560262136579375169606) (lf 2056403) (lf 2056403)) (lf 3375385)) (node (node (lf 1302683) (lf 123155906297886) (lf 1302683) (lf 1302683)) (node (lf 106115624304824) (lf 1130512371275055172) (lf 106115624304824) (lf 106115624304824)) (lf 1876069) (lf 3178857)) (node (node (lf 57728185999399) (lf 8855337969871575646252) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262138234951729288) (lf 1044942874817134660) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1941613) (lf 10940039198))) (node (node (node (lf 110511187370117) (lf 15033720928) (lf 110511187370117) (lf 110511187370117)) (node (lf 64325255864371) (lf 15033172044) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191327264458147414166) (lf 135251071254566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089211)) (node (node (lf 47830836387863) (lf 7084360458003596869660) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548459) (lf 1130511268676403222) (lf 1548459) (lf 1548459)) (lf 14832803997) (lf 3260709)) (node (node (lf 10551960982613777399830) (lf 8264925063722461151272) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412128261) (lf 1130537661385048152) (lf 46734412128261) (lf 46734412128261)) (lf 15906676933) (lf 3391869)) (node (node (lf 1044936279962468516) (lf 139649520484396) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130856783528134) (lf 11141218342) (lf 130856783528134) (lf 130856783528134)) (lf 69826572574767) (lf 878307491996762156)))) (node (node (node (node (lf 1335429) (lf 954870335466537012) (lf 1335429) (lf 1335429)) (node (lf 130304812884109) (lf 9371954891426951331886) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134419) (lf 1062968268711362648) (lf 14430134419) (lf 14430134419)) (lf 7584211053)) (node (node (lf 774704907278172292) (lf 86871619387416) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424759972) (lf 137999850471462) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441764553) (lf 135254426697816) (lf 119311441764553) (lf 119311441764553)) (lf 8658083937)) (node (node (lf 31337759301653) (lf 139648446742556) (lf 31337759301653) (lf 31337759301653)) (node (lf 499741) (lf 17181139072) (lf 499741) (lf 499741)) (lf 12987084341976450695256) (lf 3342661)) (node (node (lf 95119098552453) (lf 116559507521576) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023060679) (lf 9933226004) (lf 127008023060679) (lf 127008023060679)) (lf 16040911047) (lf 1144003925751349272))) (node (node (node (lf 10000343173) (lf 1144019866924638272) (lf 10000343173) (lf 10000343173)) (node (lf 1071952929991475342) (lf 131953475846196) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510599237781) (lf 140747421515796) (lf 121510599237781) (lf 121510599237781)) (lf 140753663541480)) (node (node (lf 1220629) (lf 8855301930079440338968) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270054) (lf 137999850504230) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 680011) (lf 7969876236634862157862) (lf 680011) (lf 680011)) (lf 1157564758318907584)) (node (node (lf 119309428007061) (lf 7084360459103108497438) (lf 119309428007061) (lf 119309428007061)) (node (lf 17114341567) (lf 1130531060959739942) (lf 17114341567) (lf 17114341567)) (lf 1876131) (lf 3440987)) (node (node (lf 11745435815) (lf 810742496027377708) (lf 11745435815) (lf 11745435815)) (node (lf 128106595147973) (lf 882795696045457444) (lf 128106595147973) (lf 128106595147973)) (lf 128108474212521) (lf 1080971123422527516))) (node (node (node (lf 11208302727) (lf 14228414548) (lf 11208302727) (lf 11208302727)) (node (lf 925741) (lf 1080973869248512072) (lf 925741) (lf 925741)) (node (lf 65426780905495) (lf 7969822184643240591382) (lf 65426780905495) (lf 65426780905495)) (lf 1103514964915290292)) (node (node (lf 117110136316053) (lf 86871887822876) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416524441) (lf 138004279705704) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 9445831962804215513176) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 1279072873654468628) (lf 139648580960286) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 140750441922744) (lf 1130534361507938372) (lf 140750441922744) (lf 140750441922744)) (lf 7047258149) (lf 3195245)) (node (node (lf 7046897705) (lf 963864884029259820) (lf 7046897705) (lf 7046897705)) (node (lf 7181279307) (lf 1098987169857306694) (lf 7181279307) (lf 7181279307)) (lf 7584194605) (lf 900827139132686376))) (node (node (node (lf 900803497552822404) (lf 1144037463741677664) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64324987297813) (lf 117661971955796) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 134152767569976) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1711438234930348092)) (node (node (lf 87421443301523) (lf 864776895462899740) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564843) (lf 16845832248) (lf 1564843) (lf 1564843)) (lf 8523620447) (lf 3326247)) (node (node (lf 999903581552459918) (lf 7822230227550390878248) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115941660810297348) (lf 1130537662458789992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15369543845) (lf 3539325)) (node (node (lf 1044936279962452104) (lf 864786791067549742) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130856783495310) (lf 14496661592) (lf 130856783495310) (lf 130856783495310)) (lf 16175194343) (lf 954857689941966892)))) (node (node (node (node (lf 1335431) (lf 1144013269854871604) (lf 1335431) (lf 1335431)) (node (lf 1062952877763674252) (lf 7822284277342989189172) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972254741) (lf 14496677976) (lf 48933972254741) (lf 48933972254741)) (lf 7584194665)) (node (node (lf 11745222795) (lf 7084324427007554584600) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 138003205914712) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441666201) (lf 135255500439656) (lf 119311441666201) (lf 119311441666201)) (lf 8657969249)) (node (node (lf 1261038683667218452) (lf 8264898036627138740254) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12685058221) (lf 1130511269615927332) (lf 12685058221) (lf 12685058221)) (lf 123709958095064) (lf 3342663)) (node (node (lf 99517413499013) (lf 123156577386536) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 11141185574) (lf 1646665) (lf 1646665)) (lf 15503777959) (lf 810737553593761820))) (node (node (node (lf 11074117765) (lf 13423370312) (lf 11074117765) (lf 11074117765)) (node (lf 3154485289) (lf 12885524544) (lf 3154485289) (lf 3154485289)) (node (lf 121510330671253) (lf 9002902902068126203924) (lf 121510330671253) (lf 121510330671253)) (lf 16443662547)) (node (node (lf 46732801155093) (lf 963853888912982040) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989973884518550) (lf 118757658820696) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1810635) (lf 7969885253729721565240) (lf 1810635) (lf 1810635)) (lf 3350935)) (node (node (lf 972878684850667668) (lf 8265006123018195828766) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819226783) (lf 1153059504457252902) (lf 12819226783) (lf 12819226783)) (lf 1892515) (lf 3408225)) (node (node (lf 15503581351) (lf 864785691555921964) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147913) (lf 828753600028540966) (lf 128106595147913) (lf 128106595147913)) (lf 1049465172316979368) (lf 1144000075715338268))) (node (node (node (lf 13355835527) (lf 1144030862041055299) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 123158724870216) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 9076843001849941131286) (lf 119311441748167) (lf 119311441748167)) (lf 69826975162455)) (node (node (lf 117110136283269) (lf 8264898035527627112476) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288604825) (lf 1130494775867523092) (lf 106115288604825) (lf 106115288604825)) (lf 6241820749) (lf 3522845)) (node (node (lf 121506572181645) (lf 7379472340983537303592) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 1130522267014070342) (lf 614467) (lf 614467)) (lf 7852564549) (lf 3482023)) (node (node (lf 101716168335497) (lf 116559775957036) (lf 101716168335497) (lf 101716168335497)) (node (lf 5167996997) (lf 1099005861554978920) (lf 5167996997) (lf 5167996997)) (lf 132507057873069) (lf 11274616867))) (node (node (node (lf 900812294652502148) (lf 1144046255204073539) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 101716973740181) (lf 123159664394326) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106603545) (lf 118760409858116) (lf 48934106603545) (lf 48934106603545)) (lf 14093889002893308837950)) (node (node (lf 10671562903) (lf 9371810766343270563868) (lf 10671562903) (lf 10671562903)) (node (lf 1400987) (lf 13288128539) (lf 1400987) (lf 1400987)) (lf 8523603999) (lf 3359035)) (node (node (lf 352291) (lf 8265006128515753967656) (lf 352291) (lf 352291)) (node (lf 954873085387358340) (lf 1130537662861443182) (lf 954873085387358340) (lf 954873085387358340)) (lf 7986815079) (lf 3441023)) (node (node (lf 11745452171) (lf 105564793733166) (lf 11745452171) (lf 11745452171)) (node (lf 7584096333) (lf 16375709812) (lf 7584096333) (lf 7584096333)) (lf 16175194287) (lf 11544059948)))) (node (node (node (node (lf 1597579) (lf 1008911880586788928) (lf 1597579) (lf 1597579)) (node (lf 7449468971) (lf 954862082686812212) (lf 7449468971) (lf 7449468971)) (node (lf 102762089264516544363790356) (lf 17181032576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1056881)) (node (node (lf 11745353871) (lf 7084333434206809341976) (lf 11745353871) (lf 11745353871)) (node (lf 16577405095) (lf 138005084962932) (lf 16577405095) (lf 16577405095)) (node (lf 123709622395033) (lf 135256305746036) (lf 123709622395033) (lf 123709622395033)) (lf 141304358904033)) (node (node (lf 1261056277933662228) (lf 7379472335485979164702) (lf 1261056277933662228) (lf 1261056277933662228)) (node (lf 4362592287) (lf 1130534359360454692) (lf 4362592287) (lf 4362592287)) (lf 140752589652184) (lf 3359063)) (node (node (lf 8412526040113757855906) (lf 7084333445201925619756) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5973286983) (lf 14496628824) (lf 5973286983) (lf 5973286983)) (lf 108807456308923179341512744) (lf 900827138327379996))) (node (node (node (lf 13221798021) (lf 1335372) (lf 13221798021) (lf 13221798021)) (node (lf 385065) (lf 117660629778496) (lf 385065) (lf 385065)) (node (lf 9003002018649834406036) (lf 101165136543766) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7852679253)) (node (node (lf 99516071190675) (lf 8265096191712208519192) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638497305) (lf 138004682342510) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827019) (lf 8560262135479863541828) (lf 1827019) (lf 1827019)) (lf 3547567)) (node (node (lf 237595) (lf 10603823134) (lf 237595) (lf 237595)) (node (lf 8657575993) (lf 1130533261190987832) (lf 8657575993) (lf 8657575993)) (lf 1990851) (lf 3195235)) (node (node (lf 31338833174565) (lf 9371810775139363586092) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906121) (lf 1044936277747367992) (lf 128107668906121) (lf 128107668906121)) (lf 16040960235) (lf 954849988058832926))) (node (node (node (lf 92919001325703) (lf 14362894422) (lf 92919001325703) (lf 92919001325703)) (node (lf 16308936883) (lf 14227767372) (lf 16308936883) (lf 16308936883)) (node (lf 119311441649815) (lf 134151425392676) (lf 119311441649815) (lf 119311441649815)) (lf 140204310323415)) (node (node (lf 7822230218758660702340) (lf 774704902915325980) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417835) (lf 1130537656821645332) (lf 417835) (lf 417835)) (lf 6241755165) (lf 3490079)) (node (node (lf 990895282651873420) (lf 8855211866882985787432) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1663171) (lf 1153059506604736582) (lf 1663171) (lf 1663171)) (lf 16443580645) (lf 3449251)) (node (node (lf 128105521160357) (lf 8855446056262632734764) (lf 128105521160357) (lf 128105521160357)) (node (lf 13624729743) (lf 972858892768444436) (lf 13624729743) (lf 13624729743)) (lf 131957302050988) (lf 1144006675268616232))) (node (node (node (lf 13624270987) (lf 7084252369413516525592) (lf 13624270987) (lf 13624270987)) (node (lf 134702859493557) (lf 9372026976508780085344) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287332425) (lf 140750642741316) (lf 53332287332425) (lf 53332287332425)) (lf 141304358953151)) (node (node (lf 14429659287) (lf 10469605404) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 16846225512) (lf 1548349) (lf 1548349)) (lf 15101321375) (lf 3408193)) (node (node (lf 1400995) (lf 7822320299542938452008) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 1153059509825962102) (lf 1630279) (lf 1630279)) (lf 7449927719) (lf 702645109250031640)) (node (node (lf 7315234853) (lf 954858784151928878) (lf 7315234853) (lf 7315234853)) (node (lf 925769) (lf 1062939681409040420) (lf 925769) (lf 925769)) (lf 17114718439) (lf 878307492130979886))))))
set_option maxRecDepth 524288 in
private def p26115 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf8e1f184cc88c70d7402d846307290fbe3b1874e87d70fac25f83ee8ea31d6c3a847558b0601240ba82210ea938ae0968e29805e01ca3aac5bd035617a437786fb0ea9389e34f8e2589fa146a37bc7730dee0b82711c32f0d420d32710c3170529387e27d85148ec318d4332438386aa0e0a393c12d0e2300bc03744898e221d8439384889c0f01247038e0a9c3b04840394445805e01b2220c441096a1112703ce070ddd0dee1ad837a9c37139c0ad4e15898a12fc23247098e121d8c0248e148d8b162c0ed83bd1c2d03b6014841701460dbc07687070ec21b1270cc35b00720de213bc27d04ee0bf20b6c16d1b61379e2c4835d0766379a154c0ff02750a8e15182a905f91cfe3b1873f0a490ebe2c483af1c2f15842db4e158e263632709c01b011d38466fe85da9c1f1b3c36d4e0d82aa0382705c1750b0606b2704c4331acd381e37d87171b19381619d8e038a163582700c5390c0d37fe2d08c650e8d37f629c864888db0d4c2ab841506dd11ae23584bd08d937ee0f789849bf318d42b585449bef105c1b74df58ad610c46ba4cf586b633d26f9c581089e0e1a6f8c127009a01ca15ac59300a20e52159c2b305da0ad26f7c02d1b5937b62af85b68ddb05cc3764deb865e34626f4c53f0a66379e22f83949bcb00240854de383c60a5e1df807485270a5c17282929bc3050427783270cee33940b34ddf8a020e242324ddd89c613e428b4ddb8196139c21f4dd989f6146a6ebc5070be61a0a69ac3391a693756016806d0026022a6e9c2bb1b9537466508c6304de30ba6e7cb8f174a09bc5ca4dcd82f600dc0ce4dcb91520b0450d4c6b9b96309c635810f1889372e6e58c23022630826e5c115022230fa3abc0a701b1194632089028c9b138c24c85168bc71944295864c8bbf178c29485de8de31d5c378407f87de0f9c03f80a09b9315e42d04dc78ade06926e2c42b0999370e03c80869b8318d43254dbf8c6a15ac3254dbd812a00926ddc5e507cd36e619882ac9b6f029c0854db589820fa2359c57b0092168435987469b6718c42df85e09b6301e40504daf8a0213326d6c079011536ae33386aa9b47030c6d14da9865634da6d2c4b31b49369e27d85171b4b12dc1f3451f86b6138c1be416d8a1205b228ec51f096614726d1c4e719b536862f986aa9b3f084c10d81f3011105be19b816e9b3b0a84233415f828a057a6cdc4ff0a2d366603c80889b2f052c0a280889b2b05fc0f980249b27338416b80d89b230cac1a346b38d661c441c24d8f802e15126c6c583070b0d541c2475986aa01241c347538ea61d626c5c25b05f9362617482f7042111660be85910a8902ae05584590821361e27d83e89b0b075c2c8804f0371360e0258d689b03167c0d58d7f8e061d1a6bec3a1152935ee0f8822a96872d0c1348ade9af3012c1f44d778ed61c6e3af871a9aeb0d6c1dd803306f518e62a286690c7213323b3c50d0d611ae63b386b91ae71cdc2874d7186060d021b6c35306d92f760158bdc98cb1d843884c5998b231940de8c5c98b3072c0e28c58831305cc0c44d6f809a01ba6b6c04b00a20fa26b5c3530a9a0e9c1b646f589f6145a376c2690a9e009c0c542c385861bb43b086f49ad307c403e80a09acf029c06d40918a160cec343408d811a002c0484cf7866633da6b2c6670a06198c3424d63861a174c33847018e721cec3804d61828e05b21a8c4fd0cce1a8c197868681c7038c522868d1481038e34c869114fd037606e800d01c50d3e0bd80310ada0a0c0ee81a280ef0d44171834e80eb01dc00480749abf00f41bb4d5d8cf2356e3b887348d971d7c3654d5986721a226abc56106e935562a781888e5301f411180a0800b001400087289aa7098c17e4d5184b60aba344c6670d11353e1ad817b007e00926a6c56706e9352e2b3837c9a93168437287489a8f15bc01f83788e1b1ccc38646e58ec61b926a2c0a905f91bae01d828b01bd1ade35b86ea8103052c04047298a9a1684692836e8e471d4c39446d98e461b626a1c18f004934f669e86d89a4f15dc69346d589ca1b526a0c09f046134fe18d815c9a7b1dcc39a4d3b81a6030c0124d39813e34de0f8823082bb139c0ae416f8a12051c04f816e9a6b199c28386050d0d34ce18a834c9a57051469546c38ea61b0a698c6350c9134be3b187088e3f1dcc38f4d2d8d9e1cda391c7730ec91aee35d87229a570c540af4d298e1a1ccc3744d27800a00042a6836d0b42349638487630e91348e379875f0ed534860f8822c8b77161c2d945b98b72149c2dd4d1f8d7a1db2685c30b1a15347618983469a370b5c1a34d1985a6337a11ac2f30469345e0bf818105f934560f882169a27340c1a04d118dfe1b3e3b486ce9a1f063418b82109a1b0d7c1b084cc88a710142294d0b89c2173c3384d0984b6341e0f8831705f9341609f84e102a1340e67586fe9a030c640648cda99ff057c0ad831901bd33f6167813a99f713843374cf9819e04f267bc14701ee05b267ac56b06f51c0e3b086ec8d7f1afc3814cf381f604ea678c0a7004933be0a3816e99db101c21f4ceb8ed21d9a674c6fd19cf1dcc36c4ce58ef21b7e39d86de8ee31dcc3b84ce385ca0aba670c2d119bf0c441a34cdd862e084a36ac31b02bd1af635e86d482bb0514065815c99b705140ae4cd980d604f266bc3d307cd) (q (ReplayFast.packedGroup 6 0x192c29c85da99bf0ca41628cde833b00ec0ce4f1981ca194c1584f17835e08aa695c4e51a553c56272815e9e270ca4166834a9e2304846db4f0f83923bb2786c5631e1700c40d04e5f876e397a776c02b1dda34a42364cf180a633c2784c57b0a9e18742cf4e73883639ca751c0551d453c1e01b81a086f715bc1bd4ef580763bd237dc55b0df5383601a8e0c9e0b15bc01f8ebc9e07089c0dc428780760a1c0ce831b0ead3c0601d856d0516068a77fc03906ed3bf62b7803f06f93bee1948d1886f700fc1bd445b88b6115c26640bb8176062a77cc4331abd3bde2ad818903fa36b267ac03d19e90f8e1ef83e29deb077c2b18ef38502068a776c26b1dd93bc62af85b29ddf156c1b64eed8ab2062a775c26912d91b0e12d82b081771b0c05d4ee98b123b9e1d985b69d7f016475f4ee58b2e06e2760c27b1d813b8e02780729dc318741d0859e9adf049c6b74edf86da34942cf4e518096394276ec02904d2062a76dc3bf006207846f84ed98ada068a6d7c02b073a36bc0c54ed784b60cc41584ed5896611a2769c3171a293b462b183b71d9f16242db40f381e602b2766c04d024a01ca765c1e10062013c75f4ec98ac60682762c6e50e92167a6d7c6e50e923722387c4071b5d12f625e85168d6f00ac2ad8ec504d21c3c35b818a9d8f078c0394ec5882e0dba761ce790b3d3b06104819c8357112c1cf81aa9ccf16147334ebf8b16158c75ec1b90346089c0d04ebb8ade068a75cc313068e3ade17782169d6b15bc0d044899c5a112c2444d498dda153c6a44eb38dca062a758c051076e01c2757c5091ac11b0e36186e69d5b00cc1de80709d570ae41594ea98056153c2cf87490dca0624753c1fd1bdd1bee015836f0316104c37d4ea58b06012411086ee86d700a41b54ea3845236023a7c02502020282217c42f0e9d38b60238e2c9d430b341a34e9f86520d2274ec25b05193a6e0fc85449d3312f426283ec9d2f34942904e95815a0092749c43906f93a460e78c5a9d1f14c42ed4e8d8c3a1482745c3d70d693a26464847b14f13a1e27186f49ad70f6c6b5436b882e0daa742c55d0b693a0e19a82fc9d0338f470f4e7f8a96166a73ec5490c2e166a71ac0451c6939ee271843c9cf31d1c73bcc651b1937fe2bc83850a9a37fa73ac0c5015939ce2ab836e9ce312fc28d4e6f8b0e16da736c31519b539ae1f68e6980f60222733c6250b6539960ed8ca9809e01c2652c5870ec1328e6528ca9038a328a526c41b1499398e25f85168b4b1b8425845a386f20ddc2b5843e8a43169429085a299eb10e467a4e61806601441ca852706f1397e02887689cbb00cc72c4e5b8a1605c272cc56106f1395e1ea83ec9cab15342cf4e538b1e0e52377c6ef1b193946093806e9c9f159c1bc4e45897a13141f44e0186620aba6fcc5b91bef1a9403b4df389fe33ba38bc4e502b51bbe38b86ef02e9374e31285b8994b073c0e18ca49b0b1bd427d8e469b0316440dc4d5589c63762693c509067633ba67fc10b0666142467747738b2e0e523b4c58907291d7e37a84fb1b0903b608880ec8e8b0ec47224743828a33fa3a0c57b1b011cee2c68e008e730ea4693473386b637e2398c3551be50e1e19e8dd282e705cc6aa4151827e05420b4c14102d1061e0b98186831705cc0c54153827e054a0a7c13f029d0da61a9836886d70d4c1b541678282059a0b2c14102c906ae1aa838682eb05d40d541a982ea06a2382c3a91bed1b8638286e08daf1c1436b472f8e761ce2003c733000d1c5639987148de71d7c37946b58ed21ad2170c76905c11b063b986c0814b1dcc05245258e8a1492396c7430a491cae3a0852489631cc425846f98e5e12c2360c72b09611ad639684b085c31be417040a58d820292003c6b5000d386e0a28e1a9c9b13946cd4e4b891a37726f4c05b1bd1378e0988de29c17012470542b586ba0ad26e3c17b1b8d02ae1b080aa9baf199c6eb4d8d809236325eec02717b91bb60e686ec9abf0d6c6af4d1d865634726a6c35b1a99352e1ad8d4a9aaf0d6c6ab472980aa1ca236ac1450da902b60a480ac83f705fc0fd46838cce1a0a342c6670d091a1e3338686837305f40dc4159828a05620adc14502b505860a28160834b05ec0d241a382f6068a0cfc17b033d06860bd81a086ef0d6c1bb437d86b60df22e2c66b0b890e561ae839488230d84208419d82f606720b8c14702e105ae0a3816a99f70c3c67d437986b60de21bac35b06e935662838d5888c7164c2314d65866a3592048c6670121351e1ad8d469c930bcc17782ae870315e41aa8dff070116862038464843703bc01241ad8af605d42d081ac842b0854173821a9c8f12dc1f64e4580660d742b583789c8717dc3154e418c16166a6fbc0291bed36060e28d809c7f0ed41ae845d056938f62598d85896e0fa2684c5671c31089e1988d08844b05f46c28225044e0a6237dc26501bd1bbe37d86ee9c6b071c71a429985320bf2719c58d1c6536060ba82210c2636026bfcd7f0b3d38ee2df8cd68b4335fc2d04df786a615346fb4e2d86aa38b2700ce010cc9371621b8dc486df0d4c1b74e398a96168271bc175035938d60ba857b035938ce33e86649c6315946984e2f812e0092716c44b070d38a62a685750c26167a6f3c5bf0bb535663028d588ec704ac714475b80b6379a3a7c4290999) (ReplayFast.packedGroup 6 0x345c0fa8544a113141c19d906f0d113fd61af8ff4a10f00e41be508584a209044b350838d1634d2840c07d03f541fe12a824b13bd09d613a82fca0fb0c5c120825520ee282c0c685eca0f71a6453e50798a160cec344416181aa0582300c6010a8941de1288255132941d632e8544a093139c8245073835e01ac0f650718d7e0d02837c2a11ac141b627a8168a0d70c7c0b4506986660bf2833c3191e593e262e68f88941f13847dd49e384a209041258999141e278c0c681f119b9419675a81a100620f2a831cd0b09c2347c7dd421985e60862830c63f0e7d417e2e98bf28bd717ac2f78544a0bb0c6466d505b80d6406a82cc50107d93b8618b81990bdb07c410944ab8bda17c42a24233895608ca6d7c55b1b5d3afe2bc8ee083ab075475f4dff873a37fa815c56b06e93d961928f649fa713b48154e418aea39027c9c3351f253c261848f08895f017c2574fa5880e3e927a8c4f51fa53cde27b8f369e9f0c647a84d23860e348a0d5c3171e9d050e02381aa814b050c0525057861640fa822c4f72089408618790209ddf00ac7774f6d89b23db2739c0291ce53c460268f109e5b139c7964ec1806e3b02398c0470e6141561968df282bb0c540ae41718a1205c280cc56920313a4e2b58e929ffb0d747fe4eb5807e3ad2786c1e11e19414e1de8e5c8ee701743b94dc7807e371a828c50b19ed413e1968fc2a09b137c825c3411a22054a824ccdb02be01e469d50478366012c0f45045864e19da7a3c30f09c21b3c67581511e8e33ea0a7c4d9016a053a821c1af1b71410626d8fbaa07f137c0a94171866e027c0b8503d8d2a13bc2874f5d86363d7281dc1b10a8a19a412f8d06836306c42f88d20a0731cd428750378d6234d281ac4ed09aa143a55bcab9156e1332819c3ed096e1452818c31902b940be27a80e702cd40b627f86a50a35356e2878d5b0ced40ae23984529e2f0cc478b50298a160cec342502781ee0ccc15650258be60242811c2f305ca06341094f3f845a08c403c8f3ea04313840a9501da03a0fb280fc0571b6140766d8805707cd406e0c681ee9cb70cec72d5019806e08340d250178aca3f92709c3331ac1383601a81551c263832105c5690416068237dcd2f0dca1bea749c03d1d2539062a48e40a02b0edc72e4b8d8056156c1b74b8b971a06f45c5500f92d609044bd4e118292052c8074d7f8aca38420bacd7f02e9404e2a683a90e8134a62ad8d28a00701bc038813103cd365e54490031b2d1bbe02486ee9a5300ac69450118056156c0c44d8f8032363a694c36d1a520622377c5830ddd3b762ad8edca01f05ec01b80249b2f365c554500d872e351a802c03720093ece2ae8fb2a0171d4c321500981fe04da803c12100d940162b4820d0341400e0168aa8a003157477440bb8ab209bc05d4fff805a01c27fec149029605f402e80249ff713dc0b44ff989c20c3c3384ee580ba3b927fbc41510a53fd61ae83e69f67189c2da4f09816e3eca73cce791e113fce0a5814701413fc631085da9fdf0b540f24fed8b1616d27f5c2110bbd3fa63ad82b69fcf09942f145398a721782261c4cb09860f9a7f2c5bf08b13f8e13788108a6314c42f04fe18d2228c27efc60b0b393f7609880749fb713c47de4fd98b1606e27ebc35d07e13f5618f83409d8b072c76281729fa7039c0b24f058b2e01747824fd1835e3f3e16781ec9f9b159c2b2843a9f9713546914fc9880e123c21e4fc783ee08c2282c3330a0a041c6b04fc589aa3eea7e1c50501f235827e0c4d51f7634b42874fbf898a12fc2344fbd82d234f669e850e9f4b12447d24de1880e14041c4848f1bbe119c32980e51bc13eee18581529f7313bc278893a9f6f149c2988fb58bc218aa7d9c4d90c8219cc6bb840508ee10827d8c05708dd12be16781b303c908ce25783d7083d08be11982ef045d3ebe0658e1a9f1b0c647c64fad8c0a1ab27d5c05707293ea60d782b29f4f1a7c7cfc5f51f3d3e4e3318f929f4b032c21e4fa3835e3e86724822c9f3f0ce43434f9d89ca34027cdc6a50a39346e1958d1a9f3300bc0384f9786220b4c1a54f9588c61dcc1574f779eee1daa7c9c0ff05613e4619384f70cf13e3e1ea80809f1b03240ac4f47815e3d1a7c5c32b1a313e2626e86709f0f139437a4f8589ca38927c1c31106953e061888f2a9c4b1a8c7124f7f86223c4a7bec4e51bb13c8e2718f229ef706bc1164f7985ce0b8c17281af045a19f41574d6389ba358a7bbc71b08413dd60da8db89ee719743308f718bb2175c2a24f6f864219da750c3291d413db618486410cdd3dae16583469ed31a2c28e4f67831a0a327b2c5e70cf13d8e12d82909ec3147428b84fd0d513d762728f5c9ebf1a7c28e4f5d8daa336c01a8083017a0092139c30904e619ba7adc56b06f13d662728cda9eaf17dc1164f55881602b27a9c6d70e393d4606482909e9f06341474f4d86263caa7a5c40708cd3d261c885449e8f18f41484f45892a1bd27a1c0cf05213d0624d86f49e7f01540124f3d89ca3cee3528dd89e7313fc67b4f37864e19dc79acce502d1348e059815084e7348c1394f33852a0bcc1094f31868e3cbe17782129e5b035466d4f2b86560d32794c42709993c9e2728e6c9e4713e47914f2585ae01da791c48d0a313c8636786c89e3f08440fa85da9e3b00f47274f1b8aca))) (q (q (ReplayFast.packedGroup 6 0x93c4ca516f8492094c4ef507ba0f6290a8b6cba1172e07045ca516b8b6218ba8b4ca810d22290a877c31901a243ba87cc5091a1a43e208dc6cb02353d261f683eb07a63d22783d1671e0e0a3253fc4f7064e339c3b88a7ea2cf0a342b68290a2cb0ccc157515d86320344149803702b1427e1ea808aa0d3096c83449f3a13e45744f9516399ce3d42432c28f0ad221928b0ca0d01c608ec4f0515f805e036a8aec241047626e2876c0cd21d9456e0628dbca2930cbc8a45159809601b26e1c0391b85455e19786a11f2d45566d880091b85454e23183e6a2a3340c67d4eef87b63bba8a7c50919ed453619790e0a17f42fc507512d865a34625dec6d722592ede191832512910d2e197834a97572edc5d581cd17790d2e350834aa297131c25c843ca2931a8487051478d9a0c946738ffaa28b142c686511d8b0a4472790cd110681047e790811ea27f136c89f51439b6200246cc5077a0ee25dc1298a4099cb44940168ce4a283136c181913f816a054207dc0fb1ee943f687e8a42a2130c5c0cb9108a27b004401180daa277164430346878a0e1a1c34285f920e93c6627b832704b60abc8988a0b8ca6039478c44bf847e094c5054081897e020c0405139861e40fa89bc5f7045d44be89786dca26b0c3c682511787160faa071c0e314860ca488b513383ce189c03b50ab9ee242ac2a24d39864e13dc69c8f9091c70c9c471513184b60ab2897c6cb0239445e0719117148544161879104a25b1dbc3395117858a445a895c089042144a66b0805319dd449e18b80d1010a0562892c02d00d9448e54881cf15310fc625984b707e14486324828ea23f091411f8994a23b161c344511b9ad236c410b5119871214041f3511781c60c5c1a38a42a22b00b403751138c920a52851c501214544462ca80550371179e191868d0bcd443e025806d221b002c050510b972e06fc5ca5109805a0842883c32f0695238e69085e511c542e60db822c99cb004c04449e3805e0a4a2f3c5e711c73fec6728f9081c70cf44f190b901c642e4471814521f6089a85cc9e3217135060f88d409dc3176477049e3a1ba278c8714d41866e350287fc0850421114e23b8452a10b03946b0416189ce058283ec501066a198c87f49079c8a119a471c25511c642e483e89070b8e0c1427090210dae1dbc071867091c70944471899713c70cc40f88317031a0b1c0d782131a4218840f348e384b6090418b908511c60634163830509c20a3c146863d015e341436b876f0ce633ec2e3868b0d22423c4f151059a0a33ec852c0af2149440e1798294a2030c1433750ff8be61a2287ec8c70582265a87dcdab162135062fb8d40a1f336f467750f78a021dca33dc6530bca19ea87ac18d042943ce0fc90aaa147428c23345c587a617e42e250f187120f0a877c193051943b60c98292a1c317cc87050eb860640fa871c251132d130e16484c2a16b12dc80e4f9382523582071c68b01c53d3e838877a8987130c84d4f19a08a34e6672816694ff411478c8166922f033c12e90e281c734d407147d3830242a2261d0dd09861a443458d351501130e18b84c30fa6032483b818d1d391f4e26183051a71130e261831721ba094448b81450192096c19882271e9e0a34334866b0ada05ec0c687d30a8a12ac0db8d20922f0c8418b825b122e06340d79043051a04840f2491791ae242c36d90c31ff6245a07cc0f902e1130e2618f9304aa29fa7c9d0dd098640da69cc25520fa241c2e384e10ce2266668f902092171b3c810486f8c0a34e2261c265216a437418b890b028a0324261886d10de09444f189990bae17640c6903b14d30bb4146490b84ca42d41828f93121613844f185c70ce229a43b686bd207d3e4e86e84c38bea0ce4690866704b63e4c1138773098543a62678d00843719ac0fa82fc81eb03d410d50e7809601c2872c63d0355438e0778f549b7b026c6de50e18a0e1a1a86fc6cf207e299a3a2c7450879376e24884071bb543761208a0ca1b70c8c0b44e2f813a38ba683c14904ba341a86cc4e1061e42fc0a850b1813242c286bc32320d9435685a8a42a17f347c67d50bb832e366285ad0bb150228b485f90b4a1a736c40048daca19b01640dc50bf866a17cc86685070d123fd485f90d18296132c1f383ed071a0282867c47714e143360a3850b20f23fd485fd09f066a096c33383171a2e0bf47b981f5217e41d2865c6490521432606080d10049431e3248292a0b716c482d50c585e608b285dca81217628b2861c0f702e142ee85d909aa0e716c483950c18c8e41d285fc5ab0c5542f62d59074a177096c19c86671b2e341a85ad0b52173090412a8a0aa16f0ed41f450b5a06e2a0217bc2f305ce0bdc74d50b385e60b9c14750b1812600920cac19500d607ba857c0bf00493f5e1af8fd6a15b13643394865851e0a4401d81a090c7218c43285449a730ce469c50ab87a61712854c25d0049097e18b8d071a2e097c2a250a7861a13845078d1f0ce1429631e8294a0eb198483a50a3898a0f9a850ccdb2132057a74dcd171d360bf284fc2410496269284ec0371b85426e12589e0a13300d4045509782be336c01a8daca12b0944125895c9ee717cc28383351ee61a22849c4dd14cd42466b48db11a1d423e2f98507066a1a1a844c5f32111423612f82fc8433086414a508b85fa) (ReplayFast.packedGroup 6 0x2e7a85ac5f30a0e012c7fa8024a103051418c8667066a096c17e85f30a0e1a2432e8d172102089c0ac90b520b9481e12d831901920b248445205833617cc28383350d12197418c8667028a345c12d82fd210203049028ff51f8d48162f98507066a1a2432e81450632199c12d82fd1a2e066c84080c100fa07ec29d802500ae335a901d2011169420612d831921120a8416391130a5a14a48408fc7015a12d482e51138342444a0cdc0d10336443425b905ca21b17cc28383ec83370c642f98507066a1a2412d80d10cba004433081450cce130c8658e9b03360a54718855f1c85432e004910c9f7b13c418f8fbc916b231423c88b4a1130a4431a90ca8fff09747aa44c3a406130c18c8667028a0cec68b85f320f2141c12d865d0cc21ffc17e821b0136481484490cb01823fd46ca50cba2ce432a902c319028a03540b084e70406343414a86470a89480e89384c2a40311ec2408a6e898705bc8fe84c28fff17cc2838fd70ffd2546125824104a225428ffc251201d47f6120824b1351395e1fe83f914a11ffe72d8e5722e11f9e23d8a3e89870c6433381450676345c2f990790d42141c693816f1ac244a404a87e70e9e096c32e82a101a2459c26185fe8fcf1ffc11d87e6a3f7225c11d889e8987419c29d852909861d3a8fcc015001203824a4c321063e25228fbc323205d47d61668076a3e7039c89751f18ada192a7d2c4e71f4947be273815ea20f0c5488351e1a38247842a251ed8096443403751eb9a2e36f287fc18f21fd47a604280c702b1479e0928d60a3cb00c403651e38036005405051e19b1e007c05051df87ca0f028eec1e703ca01ac2d9518b85aa064c03281e4a10b03c48c550778a124212507c2bb148512fe25f8a0f20ed26563208a70897f26547a68a0f097d476e1968eae9ff70c947fd51af816646ba4caca0f132930be05a8c2e941f06ec507825514f905c60838170a3b30c1433851d7807236b2387c4e70e1d47564dc91148c73164c31c4a0f941e290a8e9d1890ec9283e5db8a0ea3a30c2433951bd8016006c06f4a0b866206bc19384f72086282c1574bb7862a4642507c997176e46f450791cf8c0a46ca8e6c49d19b1409e0d782cf204d472e8bd86daa393049c6b051c78322079a8deca0d048246f28e2c2110b7e470e2b485daa383007400b80a0a37b46f452151bf865e46628decbb7141e242419783131c460d343458a7d1d76299a138c307016609c469145ff8a0e151483a85ff0d113aee1878ebaa37700d406c4bb795022edc4cb51b98d163d328dbc263055d46d60d7833111c5391e2598e46a36706bc8d8c3311a413d3e1908f4ea33f006c0068088a1bf006c0444fa1831e07a25dbcbb71212461c4a342738c82136405b8272976f283c5db81f1013e3c5a7b5c3291ed52ede8cf8a81141a3e844848307176e251c7fd90df0db5467e8cf8a0d0482290a8d7c0b7120146b61848f88a357458468f8f6ca34f0c3c8d351a9857a3c8469151a78eea1dec838d17b20e146960bd817d03cd467e8cf8996a34700b404451a18a4e181a8cfca0f065a0c4c7b5519d84c20ac28cdc32d23330c4c1a651978cc635628cac5b10c61464e1958f6aa3230ca41658348a31b16242a24fa181c628b233dc32709ee0cac0d782cb126e3e8436f868b0ef20d2417282e7055e19ec1164fa1866206bc16589370dbe1de48228f910ca617947d050c5a31a3c5a0b2c16501ca3ea4821867d2189463e11682cf231b0bcc821411b82361b42507ca0f2136290a8bdc30f22f5462e1309042941f265c48489e123161a2c50786d70ede358c533518b859601da8c4cce7126d461e48586db126d46160b3844d0ced46062b18214a2f71b3c6758d0504da33ea8b0c30709b602e40a84ebba272347c7c446f3807e3aea138c6d10de609c28aec02f002a036288fc55f0c9543f61958348a1ab1db435e8d229f1b003400a806c977b13841878bbd20413b6610b8213006e3b6225fd11f097e259a78cc01d001e0222300c037006a0a322fdc5fb0c013c1e00480da948b0a4401d828e948300bc0f24409881213324dcc0130012022a4bbc4f7064e059a49bc3271ff520862d3838b0789038e8b0816f01c5130e324915c83f345dc018828c81c7337c5208cdf01c607e4163918083f3337c8b0833104b6099426188210cea17d486a8937035e410c157822d22fa45ec33182e703f2042c6db802322ce41d249bc07521fa2e62410ccdf01c620844bb8923049624da4bbd161066206bc8b48f191501208666f80e32301130e66f91610662096c2618821103e24dc4dc85f512ee06bc82182af045a03c432e866105ce07e47e38545019a459a4bbc4c301c625da4dcc4c322c20cc412d80e3148a26e447983191e0e06bc8b48f189373130c52280e313724584198825b141e1b348b48a7e9e0f03247838f8c9483038c5204c738d5631ca8c1c3111b2144de2b1855f0525241e1c48501120d41fe04f9136948341fc4dc824f1481460684a8977937209244bb4f4f9e9e19e2436c81f0d2221b28bfc1f71f1d45f60bf817d045945ee0da8f7500a608ba7e3ce2f1f8d45e618c816101aa3c1a79acf91064e13dc79a5177851a459c0d051758bfa180c2a251738bca3e428b8c105020200927e3c22f1f8e06d4012508d8cd242328b7c035006e0a4a4cad16f12ba)) (q (ReplayFast.packedGroup 6 0x2fd486591c10a0e17cc7fa86a109d219fc02590e700da01fc050838b019e0ec403e84410c8e191485589508cff17cc283920f222217cc4b1862b1b2e19fc5fa819b0a0e3fd43508bad12a20c5c2eb908d214e0f244f64bad8be618ac6cb90cb0a0e3fd42b4820b242206824b1cbf50be6141c4b190cb0096439c1db807e92c717cc283920f0c4e2fd4274819b0d4219fc88891431f6a258c5d682a119f1258e8a18fb523c647042f98f2920fa258c08591309f6b08544a84f298a0e3fd42b18281050641d422083af19ad10b62168f2897eb0cec2838cef0be613a4910915b20f20cec2838667244a335c9018d471f6a0c5c5fa52039ac20f9c7fa850d23d6118467b84a6a3d712dc2628147087a10ec06b80c5051247aa4f6d203245225d64f68974a45311e4913ca09048228fa4f6c251047e27b2901d20307fa25d27dacfb50ace18aa4bac965048225d2912c5f30a0e41e419d9224a2b7141c7fa9079067644742db852f0c8e158491283e7098a12dc22180d722b548962318d60a443488404f81470d42141c2f98ff50c56488e90d8950a443141c2f9809f1fea17cc35085a70b5641e419d81470cce096c32e895121170c5c845510ba2162e6290fc2e30d1148763678a37137a415c47a521b862e484290cd18b122a023a90bc17d03c9485616381eea15305ec2b490a90bc13cce18b8f32a427003c04750a9862e08140cb90a8a423199c19a8d171ee5421e2b39086a41f0cd434450af805e42bc03951b7866a19748db520d849609444b04e958256049474a502380a218d6018807089d348340cd85f309d2141c7fa86350c56483c90985f30c560c5c2838ff5042205fc7b94e31a0fa1dca31ace31241a066c2f984e90a0e0fb41e983eb1fea189c2c485ad241e0c5c87a90231b3e084c78c80350c6938c690686a1033617cc274850707d63fd4718895124224854294c3170c4e162429485b6a42317cc350819b09d2141c9068e3112a20fb41e98ff5222e484490ac62b17b2484e78c8f72a4230c5c31385ab1b3e0854109800f006a0bcc31ac2ef0a8a0a5431a86889c6317cc1f583391ab208bc0da8231053e440c8598e31217948360cd84e9241a0634907c08d17b148360bd85f30a0e13a41f683d307d63fd49068d59045e06d488190750ad242f2906c5070be613a4350819b07da0f544a881971d0702245ec4d3d89e234f40b34bbfa0ea1a2213dc03121cd09d613d82749767199c12d8e82975b04d4140813a97572ecc5df8bad03822eaa5dfcbb3038e2eaa5d9cbb3177e06fc5d5520b819a02fc6de520397a22ec40e08bbaa0df11846b04219862e00e401e821897eb051c333833b1a2e096c83786610e660a3a48ed201118a11cc460491b9236247239ccbef17ea2fac5f88be717f21ce480951e180ae19fc2c990810cb60e52881c5f30a0e41f419a83950cc21a220fdc1fb147d429e18b85f30cce19fc32f865b1a2e3dc484089110332450c10a50818a8a45f48f045298abe367c10a8213006a440a274c50d033613a428385f31fea41f419a86890cba198484085291222450c8e090a71ee218ac10a90f52303158c737491183e23b848be90aa8a53066c840850d0be6141c19a86890cc241f47fa808d0a521284488809d22fa0e5466b9075240638c42b49180a40745f428684a10c56158c2af918197de480c1648293017e03347e34911a302258c1648910a3030e5403f496380a6015489849118a1a1284046920a8a531a840cd90810be6141c19a86890cc2197483e850d09d23fd434590a7013a025c85e8e310b8e023428684d30a5211c425182c920e624441fc896292233ef4432c25104962442294d17d04b62fbc29482c920e62194173822d055604ec09b8067215d14a6900852921a3092c44e50bd8be60cd48be85070d123fd431590f32179429e2f985070cce478c8688411099a0f8c1e9807f23c2012c2d5862b0ace0f12840c5f30a0e0cd434486610cba096c7fa819b028e429c0468d991e320c5c10d8035032e3dc48409074a14f051c2f98507066a1a24330865d04b63fd433390a7062e086c68b8f7120ea460431550a7813e051c2f98507066a1a2432e907d0a1a066c27486a10cce358467b81010946104426683e307a6429c905d20317dd429e28684a3214e444e31583c10ace1782853c5b112a1258e47790a7136d25464a88962a15342a417e4929863e444a48ec91d047624a24b1c963047e08ec4aa4963933e09244b1520985da1a22903c5330a4e1922890c17b03024482902c053009604e27f7c88f0902250248ac18d1fdd244e48a824104a2244a48ac929047e2452846d1c10b26015c6b4911b211a3dc2890c5410a5e4482889c3050681246e12582411235443648a8249123942d651d847f14653cb649f8d63124914a645884811475130e1918fda83f711cc51d419b86323cb426185290a0e17cc7eb83350d12481c0cd83190cce051468b81fb018200942f9907d0a1a128c1f5838d00a248220fdc5290a0e17cc7eb83350d12198432e83190cce051468b825b05fa4224163829f045e07ec10d8f7120ea0664840c2950abe18aa294c3d5221907ee0fd85292225130e0a283190cce0cd412d82fd00fa17cc2838689240e066c330865d1a2e41f42619081018242d490282270436143425191e10bb218ac2d59209a406) (ReplayFast.packedGroup 6 0x12dc1ea828b0922049c5d6839484bb17cc04d83eb0a0e17cc274822f013601040cd81b10a1a0144037800f01ae00cc7eb83ed098a12dc1458443094e191c3228f48836301a41f683d51d0501062f9809b045e13a41f5804105aa033c0998cf908be12743ad877303d901060cd84e9045e026c02085f30a0e0fb426583eb1fae097418b818d0362486c6cf425d8a1a066c274809b045e0104294819b011a12120d8c009220501062f983eb071a16c428383ed07aa0f4c26584b7098a3f5c315921b011a423402083ad12e9031616a80cf239901061b980408137026c062822f09d2066c2f985070a1a3fd412e804b0e4e06c413a82d50922049c0328d9915520aac1f3807f098a0ce48be89ed1c5d0aae0258507056a487c216427580961c9c2838ff5094e01bc8f6840700660ce46ac8e3f0cb6197c1f38cd7210212dc5df41b1867641e48e481b084bb026c062822f09d2066c2f9850d04ea41f425382d5019e04cc12e8079228648641558d5884bb13a411780c50a1a026c83e84a704ba066c2f98275019e0b54099805304be141c7fa840b210a38ba205c5f30a0e1ca213ac5071fea051c19d9079012a06c416a8491122e097c6de918b21da09743b985950c8e335c4b1425f82f6485a12ec2d5008210c487641b1a0de129a04dc0c5045e13a40cd86a10be6141c333868b0b623fd4315809b0362012c03483bb076a0f9c66b807f098a12dc1ea833922fa38bc6838974836317cc2d8862b1b2e141c7fa866704ba06342eb85d903d2015484883390362097a12ecd970a0e3fd4247849d08e2199c046896104ba35642058275054206bc0f6440b99ae3ca41e2427587be0eb421780410ffe38ba12ec4d3113e246a04dc5f3045e16c43158d970a0e3fd419d9079012a026c6b082ab04ba01a490d896122e109766cb8667242a07b413a90a8818b031428385f31fea08bc274819b04ba063420590f51b12486a205c5070be63fd403c808901ae00e422086450816450c19c81b11221102e2838ff50cce0cec83c8d6123d6454a12ec5f3033613a411780c50a0e02342e182d5019e33e4902813700ca414412e81d303b60a4c31586470bc2440c66b425d8a0e17cc7fa8739067235648be8e2f045a118c12e840b05ce0f9c14684b70cfd1ce60dd85f30a0e01fc231868905da0b8c14681e11a8e0fe439c45c3833602342e1404181ae064c0204729a20601fa2e1c0c5090b2fbc83e8484818b08bc27480c505aa033c66c40c5833613a411785f30b6218ac2e180c50e5201a46c187e68e5306341e581e906e61ca43f3cd991a1d03162f9819b09d208bc2d8862b0d42170c2838ff5011a258429889f1009601a43f38e2f018a2fd466b911297eb0ce433383b1035e110411682c7236e191c17b47e780fe0e245f791fd0fce47ea4f8c19b14a9170e2838ff5067641e404f80950136358415585c3031a0a840f345c385560cec4b085c300d21d3a2e1cd970cce423490a81ed04eb170c13a489f89e23f6c7de83230a1e27c444f91630e692efe3238442885b141c33383df072a10b42c9920905212eb629b802513db097473a497592c217840128647018a110a4b1c66704b60cd4344865d20ea422c90949618a5e14f42f047458ad23c2a079c25d01e514c629385308cff351c7aa428b8e8a10fa117c67f0d420a2c2f983eb1c6208bc4b04529a0fa129a145c19b0d4219fc14585290be60fac274838d0be6141c1f683d507a6132c1f58fd70cce18ac4b1817d1dca0ce46ac823104b641d4854829f05ce191c14749638be618ac28383ed09963f5c11792228a5317cc1f586a10b120ecc2db8e310ac608bc2948950851719fc0cd84e9051617cc28383ed07a6132c25b84c51fae18ac7e6921b0bc125861fe8974851717cc28383ed096e13141f586a10c4e16241d789ed087a10ec2db80d705160a241c68d9f12c6254233fc67f17ea13a42f985070cce3fd44b0804b217a2eb419c8d59012e45f48578e3f19ae365c8548bbf053e43041494bbf9a4208b42f082f305ce429a5d6c04b219601fc1da90e692c317cc0cd866712c20ce46ac809d1b2e2eb42ca8f0314a92eb66908a55811a2e024b0c9610be618ac6cb85071fea1a8491149618cfe2fd40cd86a10c4e432c8e085070be63fd44b08cd722863ed42b18ec9062e085c1778bbe92c3015c1d99102916b092c4b04485916a11ec2428a548cff13a433f809d1b8a42f46ac8bf50be6199c85786271b2e2eb414f859505563c0c09b8c6b113a092444a4bad867235642838d21045a0bcc17385c32222141c7fa8bad214e178285ec0cf01ae01b2857c5f3067245f404b809d1ab2141c7fa862b21e6447414f90bd20ea42bc89b511d8672141c2f9862b223a45f404b809d1fea34841168f0d05e60b9c85e85b7215e429e32382949eab10f4145843a9b8b13a433f809d12c6025c6ac83390a0e17cc7fa862b22fa365c85382ab04b637141f38cd7098a12dc7e690749b8b141c2f98ff50cce0f7c71883cb06e637147aa8024a14f17cc274867f013a258c31583390a0e348411685c3214e44461f384c5096e3f342f050a789d219fc04e89630be618ac19c8d21045a170c881908d87963ca61b885e0975b15a483291e092c7189c2f983390a0e44744b183e713da42f42db49ed896e131432385610875258e85e91028cff)))) (q (q (q (ReplayFast.packedGroup 6 0x25fc20b841b16cd010e00280af0076452c1bf86350092472420d897f0fa20f0c1e08b2b1d4900ee0028635009200ec3e789812392106c4bf87d116562dac752804296570124335866902f640142b48abb0a8a169c2ed4981800a00ec3e78635209a39cc8e447cf8cd22caa01dc005015e18d425c84c7088600ec26084c906fe0f9c0bd84c10cd2132433580490c6a0dfc2b687cf05060fa475182f105ea42bc65247cf891e12343e7897d130215141fb89830bde0f9a652c6350092456c8028ac30cd2199c65290ed0cca2cbc2c690b2a2b7199c5b58ca5193500ee20980290a9a0dbc697874920990016024915b1e02131c25c803b0876458c002511d8af2185c72a4005809246342098635223a401455d8579000a45fa88ed11d16d547260248b75200a2b028c6d18d00863bd42b1804905e20bd41df8edb1cde0ac28c6c04922c70f6c4c5403b8092456c780837f0cd6458c1ed803b0ac6010c752918b8bb618842e14ea58ac618d4024866b0cd205ec5ba918b0a8a162c2c28b311d4a2dca8c5c7cf0fa20efc20a8b62954f2a148028a9a80770f6c01d8aa70087010c5424aa7809233148c58aa680770dfc1e083c5025a00ea553caa7008e45fa021c049231500ee1ed8049007601b4021917f23174014580517f9bfe2aea1b6c7490e8e34bc632836ca2df0dfc2e1515ba2b6458e024898aa2b701241ed915395b64014552511d8af200146ff511395da071c577448982261222888cf8d01bd43d62a686330b361d24697836f06d243d454d4e418e923902805c56d20153bce01d8ef2a01701243348f01201544361108964a017452c3244635951618d402584c1201613241f4463580920e5c31a500d96ae0e845b0500ba21a403457a4969844225a2305c633201517562de860b0ba944361d38aff220705ec2b190aa9ce7349473949758cd619a41ae89748093012454550f58b92000c39f50f388c243b633486670b2a199285dc6690cce42ea860c7490a4142f61d58a96a177164c22e8664850719a414191f096b3163c5ac50b39d4a2db2857c653055d42ae335866906ba4632377c66b0cce181c10e86ee9fbf15247ef50a7868e1aa2024c2f105ea074c0ee8049055918e61d58afc809301241cb81dd03a60bc417a863908c60aba848c3ab074e2d2231cc0490c7242441d083a7168d42461cb80310ade0de2595c56d0c9118e60f08afe809307840248b2b0c722d6271bce3f055d2cae02481e12122074c73b8b2e8c7301240f08acf03c2074c02481bb21221c0c59783e516da15fe2bf8221035101260ee81d305e20bd415681bb03a63a343a48d2f009215ec31c8b2a809306ec8488703009238dc0e98aec8c730bd417881d303ba0abc1ae866b09920bec26084b902f6164c71f8639211a2cb42b4856d16522cc48458b34809306ec0f081d321223a343a48d2f0e0619ac26482fb098212e40bd8001214e01241ae85931c7e118c31c908d0ada42ac5968b2908da2cd2855c1a9044242ac5668acb08da2b4a855d1df160901260e98afb00922bb2854c5171b55429e17a82f103a6077415750918e8e07840dd8e8d15fd4236335866902f60d6c2b78544a117154420a83db06d12cae2bc857b165542162a6854b16a105d60e2804902e942060ff818897fb07fc5fe5073809e00c40e98070a0df1b5c89c50698ad633b2826c54d073a3722825c31502b10e162c2859103d10db61cc83db0aa60e14000836c82eb15ec0ba411b816a046c89f4fff89fe0cb46b04e1d85b20ac2662c04d005e3872291c5230c850b0e1618e0a997b331465e83a5199133161cf839919893f5e025806e8eb3160c3ac4fcd83c240127e5c2e305ca118c3b982ac9f7b0c548f749d593aa174c52e4fb587fa0fe45274f95a3f23e624d5c9ab1ffd3d5602781b89e0f00547834ced89c612346764e0fa26a383c0b34f4985a6346403b832f0d4d3d0e12d82c91e853cfe1898ea09e5316a43154f039eda19047bb4ef780aa3f6244fc89f07d53aae16790729d070b3c8424e75860e3f2a718c09722fd17f62fe90f29bfb00ac77b4dc5a2fa3cfa6dec0e51d551d3e029874e81db0d4c0764d9f80b63e526c4c3032095360e277894e9abb13bc6ae850e93db117c4f64d71978a0e9c5e84d5b913a11ec4ed4d07851e33d41464cf9861a19ba079c0bf01e5251627784f109da251266bc31f205d2fd618f8d70977f097c2db4bbb898213241f64bb18c4a0faa5d6c50108cd27c674990b293db016c1ca49ab8026002404349758b2e15124b1c4f10d9a245e6738168922326e40af489fa0b20e52432c329068d086610c83768fff15140fa90aa89972f142658bd08fcf149c1ca47d3847626fa39cc241049626aa394c2ed05c60a3a33fc01b001a022a274c17b09d1191e18b82132176085a322d16f1b31170e26084c907cd058618c81608a73051c834430b86164132294d0c919b513a60bf821289970e745e5448590ca4432216d16f1b5903ce20780f28817415c36b876f1ac50f4e07f913086e7351c1ba8d5f0ad60a4a155cd4d0c550a2e2b28dfd0bc109d62af8563051d086601f821884bb13bc6ad422f8a5614e20d8c3190fa60a44147817b2191066e5dd81bd1761026e020850d19be1aaa020c5f301360fac117804104ba017c03284e90a0e17cc0cd809b03623f5c1f680cf098a) (ReplayFast.packedGroup 6 0x1ed2579c35d15e62cb4594839915f12cb61ae839915f52ca65948af306be0d8459685110a261332596c35d16592bce1ae835b15ea31fc63a8af3073e2b2c63b4b2d874a0e646404b2b86ba0d6c5958c75074231e2595c399074e320a594c35d06b631fc1cc8c88964f0e5c29a852d0b652bf61ae835b074a0e7c5e14a4f949e44d21e9c25b062e3d9a170c4f5063e059a0bcc2c907a505de0bb817905c12b5e188825b058a3d1a569c90b0e6d2b2e28985111a192b1e435849910a52aee368871b083d0d36188834c95730c841a04aa78022053400f808910860d6c52e8bea9543100443a4a9987f2210a543c35d06be210c1fb8507149a21d2542c3250cf129761ed88d4949f347c7fc4a4d8be60f9a4ccc63d015e43624b7c66709fa343246ac9991ff10a6614d829891a702dc05988d4912725bc46980b511251d8e02787629313153c2cf4969862a3caa3e8c30d0b9e134c3384709862a412231ac63519160e8464046f38de6310c2268c868de7112c2248c4a882f105c61284151855105e20c841718f502b62aa80ac8c6b0eac1cf8c828c23138c28b456983960724636454983962bfa1f7c3990e123bba1c7c54f03963afa140c5bf2342176a0c4c02b06dd02b60ff81c90311012601f80431ffa3c12021c0050a92010c1dd8d468087001484680430b261f42021c005211a012431a84c1098e010c0568991130a0e3c23240ad800a0fbc2b4908d015a0a048894603861e344c7fc40ad8ad20fbc00280ad2119010e2b483ef000a423402180ad12d2010c2b483ef000a15bc0bd861112ea444a056c5912225010e0218049000a1524056856f06b618d4334817b130a25a41d886110de617ac5954043815a010a2b4c6030a9200142b780490972131c1a7856892d325a44c4854892d317942e146f396b6112464d461196ba2de42248b648c073bf400243ef8a9200141f783bd15fd15260248aa7015b001484685730ade18d402484c9098205ec2e38611015a2a6430b85490c062a541f38591151e0714761460395320be417889750b1e2a3c3158a9d045a07144b440ad8092001475a85c705f20bac10b8a4d1312001484680490de600fc1ad84c909820bd4263817b07d2180c0258079014201b46a7920b01ea02b2526c5c3131300144c0c3b11a8d18460028611211925fe1fc8a6a8fa316342e14611a2061f422b4cef3087d0fbe6a380048503165c2e14005800a05ec140856322062d1c1f78b5b07b6170c33586690b0a210c2a243ef800a440c024900515690a06002828115f50a0e26484c11af10a06024828105062a9c1f78b0106ba0124335866902f640142b485450b1e2afa1f7c04907de2d348028ab287df15d43088635009215341f7859b0e9234bc021870512fe472478091528087012426484c10972131c021497f8c6a15d4308854d0b361d24697804902f611b40008b01200a15a44ba9013155d0fbe018804905e20bd43064283850201245b5900515750a06140828315fe2bd4018804905e20bd41f7860d80a20ed471f80731be204c415843ef87de18340bd89750ada2c22306c17b07de25d42b684c7097210ec1ed86170b8e18343158b2916c91836306841515f918360248ee50bee29721f7c3db0c2e171c1ae8635009219ac33484b9098e05ec1f7858f0a8a15b43068b3512fe2cf4596497f966a014425c84c7076a38ac56b8443149918360e2860c92fb04c403945d58baa422a306c57b07b6185c2a4897d0b3e0ed43a48d2f07ca2b348458ad287df2ccc31581c513110a0e1408a9d07ca2a1a140c3ef15260f6c1a98a990aea18342f285c706ba18d402482f905e20bd4263897f0c5628045428989045a00dc891829d053e371414180ad15422a7c14090f50c8228821f7c60d0bca171c1ae863500920bac25c817b00620144593862b15960f6c52783b5158e2d2c1f78ab90ada26045604ac79312179417c82f104623b945634acb80a20d7417584b915662b2c5a5c0791b3201b401280bd19b526064c0908a8bab34bc5a543ef956600c402481a103fa15d42a4863507b617541f78b4b8e9239f2593c60d0b8e2d2c1ed8b26967b10ec20a8a5e964f2d2c2f286350972131c3158a4f076a2d84593856d16de10ec594c41514b92c9e31a8a4f0bca0124178817b12ea41945978d210442280255bc04d200d26066978e4092ff08741108ee5151d070e0e28aec800b2adc024866b0cd205ec8b780050ac616146c7854500223b240d181c305f20bac10b897f07b6210a4bfc01109722ca454d91251a0236620e1c66b1fe100168b7800506fe01244c08acf1d462cbc0e18a99167a012c8f2897f04f526068b7837f099213041f4800506fe01247518b53006e32940e78a8f13022c9a652c1c500092606025898123c92d4e0e28aae958f2b3c0e28ac6965719ac8e14ab786fe19ac55b8b4b0ac62cac8c58b4c965745bc59485c700922adc5a5856302f619a433585850a8a00440d181a11b1e0be425c8a9323ca34043234b2986fe2b9e2648db4956f15e40028635039e071430e8b3915262ca41a7829f210a2d4c2cd874718ca1cc414e8ae6930301c44bfc131078100160028af48fa316142e147cf8c4a170a002c04922c6001201dcd6b1a4a4472002c03b20160012021cb63200a2ada002c005015e00ec8a5837f0c6a012402185990782)) (q (ReplayFast.packedGroup 6 0x13544b1815290330af45a24815880e123421d47dd80723d6a10bc005042e084c03c8d428f8b365c11346818d0219923dac2f305ce0a323d7c6670d511ea644a8973057a25ea3d3c8d311251e8e0028e1115511e7e0068de48f3729b434a8a368f27303c1ed8c048e032e840e28b968d5f0b2476b4011889e3202002c011000a20aa2a1c6531fa514fe26a903d0e020d7229ac301057a0d02296c6a91bb10d761818ab8845312e4260851a80230044114403b86521e4a011c2c51aa1007e2778f6480330cac690401180223cfc00f40118032004400f831306520d1c165806d19be14b40d186af007621ac29a87dd0f360514008801f19be14b41898329068e0b2c0d186af2332150c1ae802300322a2c5d28b950a7e072c0de84e717422e5c87c8bb11ad20a623cdc023002203646e78aa70f351e4e16286c28ddf0c9c81746b9994607240e581bd195914fe40a864110a514ee35c867086c30c54750401f86ba00ec435801f0a7614b42f08da507d62a84316868b149a0c5484b435f80862c6458b841516410d6e17c8b7080772cb400fc229153221ac1af84e51e762a64435835f09ca1e4c00f868b0a35007e54c886b06be13940a287931a1a007c0028a9910d60d7c27281450f26343401d852d06ba14fc1ad836116aa2d7c1cc879f1031007e54c886b06be1394175815f00860be41148011003e188c109808a800b2a64435835f12de1bbc002479f89321922002ca99000a21aa3c9ca9909f621aa3c3c4d9080a02dc781436186c22d1a1afc229153221ac1af86a50f0e1e3619491988f0f0d7c29d852d0022007c04785e104522a6443586a5007601dc3188de317010d7e1af878709c21e8a3c3c4dd06bf20ac1af8a9910d600ec3c3849f10860fd441b47878f1a2a643da884306060fd481f86cd0da21c6c3c388368467101405a82328f0f04fc435803b08e2124c563885f016a13cc202823384661b023c0c2cd1a39196618886588eb332ac0e28ca68b870c4c79791988aaf07fc69445358d1e0d7e114835f10f90fce1ed8bf2845321d41148a8710d508a643a8b53004600641ad896f045214d43d787a30f260fcc0a0879f093e126424987810f4e155c08587a91ea2135c62084f5080a3a2c36d4535845221d45a985350c3e2a9a29ac5350a5a170c41985b31655170e3e2896f0046006424f8499092644f43c3884d0216216405a85c2845321d427e896f0022007c3ac84e3011208a467b913d15f20fec4214af9909a1e1c05a8bda90eb2d2c43a8af900092dc6021821296df1a9c7954b6580860be4175821296c30c541a34b5380762d2e550886a968b335c6748fd4964b10047da4ae98d364402571c70106812a8e02090e08eb3051c3ac4a4d954e1ed21afc35d06be141c5264a6994d20d223d5c64b20ce19223aec0431d791d663339144884345847a984208e630d8c6124707882e309a357c52d0a7e192a32cc2c51d3d160618885808c7f0cec7e1460b8d5e12fa0a8cd1102a1160612d82c50521155e3c087a901ce1e4a1b0c361161e34321b0c2f505d6010c5a585570b02182c0218b2506b62d541b08ae308861eaa305c043164a04bc5a2826b1029160614a812f051d155e5a585570826160428d84a28b03111c175804305ea155c209802300220d6c5aa841b15c6037c147835d16be0d845a983970c7e182c2378b7f0b020a7432c8b370eba1c543ac460b80862c9414f82c7166e06f43ee45579696214c1ad8b5500862c942ab82eb0cce0bd429a853f0e0e09941478731072e123c0c486650e16182c5bf4731906e0d745af835b16aa0064008839d15463b1c5b84707902a010c592835b16aa155c1ae8b5f0cce14d429f826b168a2d4c1cb848f031219943838b7f18ca1cc4574829d1b1a2cda5a9c83706ba2d7c1ad839916a92d2e1ad8b5506c210ec7fb8b68968f0d7c1b08b7b16fa133259ec73719d63db2377c69110f900ee01d86ef167a1472594c1e1034500ee37a84e50a3a1a2c01d496f828a13944b74af98d1a21f2377c6ef06ba0d6c1e0883695e71bcc6224acb89f2119a407c32b1af51d562aa90808ddf1bbc1d2835d06b61bbc1cf8c748ddf1bbc1ae835b15f206ec5948acb03b6078c5a38b4b195e2bcc3aa8cbd067e2d4a3aac60915961894313880f0eaa33025a9c82b15f21bbc1ad8b291596078c03b4b4b87322ca25a3c39919692c9e2598cda95e72bcc5938c8a95e72ca41ad8af2966b15d47ef4b2986ba320257cc35d19020e5c29a852d0b6e2be257ec3131c452be61ad8aca95e70e7463b4acb87420e6465f480f8732330a377cafd0ddd1eae20d826f101d1bbe1ae835b178a0e645e545c381ce308201dcaa7000a1eac3d783f70f450016553803b000a1394114c7a307f61eba002caa715f200ec59482290a5a008c008853f06b625bc37a8acb0932127c17a82eb000a192435487b519b6037c162828e84532bcc3cf84e504520d7457d8acb0de908a6579896f0a7614d41ae835f06b60d8427d84cd000a2bac2e183e90c0e08a457681bd0ddd2ca65888af906be0d843da84e5165100ee553803b09ca1ed201dcdd9166a2a9c57c803b15960d741ad83c1167b18945964b3595e620da596c4fb1fe900ee579835d06be0d6c260800515ea2c4457d8aeb07ce00ac312862315fe152401d8b00965313ec2664af9828a) (ReplayFast.packedGroup 6 0x151c1af817516220bac17886670f9e15ac015848703161b943a485770a41121e0e481cd06be05d431c817d12ea16643e7856b0ee62c440218265090e15c43858a590c462ddc5dd85751d522b02385c2eb05e2199c2bbc609214d121e01581cd088e151c33385e308260dbc3858d2f0e461d2424385210a1a1824353443b95b62b842bb843a8ad7010c17c82eb16a215942b581ff042627223e7c04305d60bd431e826b051e28721afc1c9212205d40e486390f9e18f402182f505d60a3c0be83ab163218d442f89750ace2d8c1af883690bf1664806483783fe26d23e7c3ab0f9d15ae2b5856516991f3e5b3909102fa16642b58975201918e60e48639217a07242cc8175008618e40f59113130918e60e4863905e205d402181c90b32079c88982f50f9e331415647cf82ea010c17582f5051a25b43e7826c8fdb0d1c37a86ac8f9f19a425c84c70c96178c2b5843c8f5f178c6df843c8c6b2cec1358b668b4718d4577426f84de26bc2e689b284df174c2e78a2083932bfc1378b1102ea0bac17886670b4607242d690a6839319a43d7911f0b4615740218a8d00860be4175821315222a7c0e4826b0fda254a2d1c005008619ac33485a28f5f0014021866b0cd20bac17a82750b47168c85585450b161ebc0f285b88f5f16a43e745a38a6e2efa137cb1102ea2bfc17882eb068e1324260826f0b461ebc3ad862507cd09be588817505e20bac1a3883704dd210e335855d0bb520de588817505e20bac1a387af0992189426083e702ea0bc417a8e3f056118d61358b088b470bc4175834704df130425c90a884db010c1378b15164209b456a426f968609ac1378ad8850715741414553809e076c71542838c4e1772140ccf50ad60a3432541d983ae25f20bac281151600cc7278281151600cc14181d902ea075c3b180730262168a0ecc03309820bc48f3806e82eb18d40ec828110b20d7c17c82f10cce154c10e822d045617941f2883703fe2dac5ad8b310a9e18740ba455383b20a045458859050618d4019835f1086154c5dd85e510be07fc568485f8cce20da2a9c3e50aa618ac3068abd138e17344e048438c6a0a0c1408a8b00660d7c26484c10cce0f9c1f485e50aa6183441bc9cb1e6a247a141c283151520c60e581bd165d18d654584c9098235b458881d905022a2c0198043106220dc0eb9003106218d241bc03300e604c431a45a38972131c2d1483180660bac26084b9106201cc09885171d4236aa418c85906be0be417881d710622dac59781ff0c362b3c1f2862b16da08b441b483183ae2bb40eb803306be0bc417a88311776394c1d58acd2176117c15b483185f20bc41f2862b045a154c30e88308aa713041788552906318344d38221157d1fb60218a8d03fe2a6a306c043155a07fc55e435f80860be417582111a120d6a140c1d915fe0d7c588804305f20bac30e8af5074e1fb4421862310623fac14182f909820bc417a84c7005a0a0442f8ae704561dcc0eb829f053a1834234485f800a00b417a84c700f23a54037428380a20a0a421cb0510b215d41d3861d0cd6072c4c487490dca40440fe85e10aca210c7548bba908715344218ac08fdb001458881d906be2bd41d3854d0c3a010c33487ed151a072c42f8a9d202e2a7c42190c090bf010c54681cb0a9a19ac71487490dca40440fe85e10aca210c54f485980862baa3f6c04303d22bb41d3861d05f20bc40e289830c4608b44b2822115390a0633382808aa701bc8f38db086bf2bd40ec804306be154c2b887ed07b60e9c52847ed800a010c17c82eb042619ac3348b1b03fe0f6c30d89c113a21fb41cc862b16b215122a9c1d906be010c17c82eb042621642a985770af60e9c1ed89c103fe2c8c14f8b1290b3010c17c82eb042607644358b1a8aa7010c17c82eb04260e9c30c855308760f6c4e082490086167c76f8749005234bc56a8369050a213620985e2887718642a9802b03fe3b121afc043163a2dac30e802b0ab6072c1d3835f087639543a48d2f0dca06240c584131fcd10ee2bb857b19360a7c598435f800a2dac021866b0cd215c45ba835f0ae615ec2a2817d16610d7e0218b1d0ab63954421874883b3001458880430cd60be433482eb06be05f42c581d90a8a3ecc2b082130876213457a8b0100862bac429c1ff07b62702426c84d152637bc559484d874a21345b18fdd153521361ed8a8b008637bc4e981ff155910ee588835f03b216e43128bba86bf2c4433582f905e2199c42c835f0b120f94312822b0c0d0d7e2c4887d109a3ecc6f682f905e208b42c4804305d6084c26483af10be014444f8def00860d7c58f8b3316e6214c5a781bd07b625621afc4c7097210ec0218aaf044221d41af8b1d162e0f6c4ff4875837a08844b5485f85f20bc4116804305d6084c5498a9d10be0e9454b485f90ea224c0ff885f221a2cc2449c4c7097210ec0218b1306be08844fd4875898e12e421d89571386217c1af484d90fa010c17c82eb09820bc425c866703c621341168213153a010c30a8a8f151a2a6c11081ff134e1f8443a487da1760bd41788fe890eb16b4855486b83fe0f6c4e94859962221643e7485f837a2a3a42cc1e315151f3e3e785b890a7010c58f81ff16e5213631385170d4d210e0158d2f0dca0624320818a906f08844d348338a4e1992415c31f0606))) (q (q (ReplayFast.packedGroup 6 0x3c00e80870a7a078c03b828317e51e0e0bf81810626365c17e477d8f0602e43be47a581661e923d5c17d002e00840c0916502151e5e18d808a8e1b3f5412a87c28dd314f4297831b0bbb176c2744559849609543f8446382fa06047004435863e0c843e5443186421a44144cf6d1a0614d2134c0b5016e1e5a12fc307235106b629e852f02fa003c00b818102f600743e687e104d218f412f828908620ab421a81b10526021c0908be517ce01bc0d685dd17e607fc3fb41ad872e15640dd86090b622fc429081ad0e920004759443585122042218c28904d218f43f0817b06521ca4404824b0fc50a2613487e1001e05ec00e808b05110b0e29b817d0a82060415682b3066a1992144cbe504d62fa212fc7cd0fc2097a134c9ff04d20ccc19891c1051214bc0078541003a192c5ec9067010d0a2629785410c9109a64ff87e10f9a06ec297817d001e15040c0817b003a0abc15687ab010e2f945f38be90c92104c134843508622f6c5f58bdd0ab63b7437186e90e061c34705836f17da0e5c2314269801e00744ff87ab010e2aa40bf8aab0f9a1f840c0817d055e0ab417e8be917ce05ec5f281bb17de0a245ed8269022a1e2407f8cd9027a0ad41618bec85130a243ab812117011eae29785410f5527fe00e800f0fc22fdc0438a4d13fe0cc48e08c1a94d3090440149ff803a003c00b81b1161205ec62f8c6f160e05fc0c089fe949b0074007801703622c240bd8c5f18de2c1c0bf8181066627fe17e8155185609a440847e18f9a0b2c3fb824b104d1f364ff87e10f9927fe12487d893f7044c5cf49d18bc232623f0c17d02fe094411f82530fca1f843f8832b1ead1a0e34d88268cbf197c34149cb8bea1a222b5c1af1aa108c6118856b0455271e8c487348027004c00480889387137c6c449c189b21ad24d9c3030eea1b3c0a9498381ce11ec69e4853866e214a4bac06f173125be2af8d3092cb0cac670495788f6143a43ec31509ca3c5443e8cda8a1314244a9ccef2252166248fc4ed0fd5234e32f865b08b1224e23d903490fb3ffc3f6905490eb13c486d486b8d2a14d2426c6951099217e1c48bac90b307c404180971f1d210e27e86a3065e1a120a8c30302a20d72341c5030d051526190830109c21a448d4435b80860d6c57588430a91214e27f8df3000a3582426c32104b9108626d80b9084120de033806100491ffe2bc854d073a166a3f6c079006a00123f5c4d10a1d168627c85a08fd32ecc3324005800a33c2384c0050e1114a60028528836300140d847cf800a1ffa3a7c00521911cfe002917081eb001407a45ff800a17fa385c0051f8d1bee00291748bf700142fd45eb800a17aa343c0050d0d193e0028e2e8c7300148584613800a3a6a17bc00505ed183600290748b4700147b94599800a41222c8c0051b8915de002903a8ad700147f24547800a405a2a2c0051eb914ee0028f70895700142554523800a34ea260c0050e9d121e0028d9488b300142a24025800a00920efc1df23010e061888a6885031a9c25f426d80660ec41bc41c98a96148c71c418980622ca20bac26d050206240e4817505e20bd42438e37151509b6562817503920a048898599008609b40f58984868f134c277853a84db05d40e48281222606242cc804305f219a417582f50096079c715828d12da09b432585650426255c6f7860c850315dc2d18189068e049c14043478aee0d1c5888175039206241c0828185e21304027834702ea062414084c905f60fa40b68aaa8703001414080430cd60be4264866905d6130433390f30ad611642c8913b0a8e433431181bb04260fa4327860d13821fac3f489cb155a2ad455e8ac3071e15e42e487490e7e19541c0456b809e0a040be863903762b142b586130a421d2442c86e50c9e0bac25c8ab10dda2a9401785711566057c704464f805a39422b5c04316ba2c7c5a0854f1b921d2437286ed157e2b74016856a8c7337c40168aaa8aef05d40e4857703110d1e0ba81c903120a041a38d7d068e168e0e4859902ea010c0f7912313090d1e588817503120bac17882f5068e36ac2d18495024e18d687682b08b4706bc03a45778502121e1d08afa88771364781435f80660dda140c2f50ee61174178859713da0ac20c4c18902ea010c33482eb05ea0a040ba835f00860bd4175828f143a168c575418986be18e40be81c902ea010c21d8b1916762d240e6818912ea121c263c7491d19121e0218b1900562cec0e6854f1a5e1b940c584870c6906260218b1900562cec0e6854f0cd22d5c6d78dc904ca18d43a48d2f0312104c32784878aca35ac5b1443b86be07240ba848710b22bd457781cd1dda10ec2a78a95153e36bc6e482650e9234bc426818888772bec0e686b71dda153c33484b9098e15e46d78dc904ca1d243a38d2f18ca062471684130aee2b7c3d7864f0aca10ea2bbcae50ae3029c090802f0df5121e24388588ad7001417d82f100f233c40b644878c720d7c0e48175162219ac333848716722a442b8856b0c12184c89d8b408ad72ce42bb870b0ad62ac2385cb3900860be41758623167e084c429456b839615aa2bbc1cb0cd6199c89d8b410aea2b247548ab08ae3072c17582f10972199c30e8ab10ad617dc3f6456b96822eec2ba8ea8890f0d7c0e4859902ea010c0e68dfb0392073431c817d12ea) (ReplayFast.packedGroup 6 0xdb43ff4819985a15c43a4481580623b8a404ce751a5a224a301c3310c051fde18088188fdf0e9484541958b5e06520eac04303a9007e349801e8fc3138c3f047e3805e2ada2d0c48d0b411f4618990fc8f9f0ce44e540238652008a2a9c3bf0aa51d8e0eb87628f57157c6e042f785de0bda386c0431d9506262b181888e171a5c3e845779dc215da343c14721f1180e8be870a8bff069c6de42199a9a0862294c3190a5117762f587ce8ab30cd42ff419585aa065217cc3350d0d0bde17c82f68443140c46986848303101c247885e82ff2b8c287408f8fee023c0c0831309d214f429785db100605f40bf832d2382307c31187aa8303023c534882682ff365c68b817d15da2c4411086230c05023e04788270fee05f400c855916ca0c4c3f185dc811f1fdc3868181029a003c0bf817b003a023c171912a811f06040be817f045a17dc04785c711a9023e0bf817d045a053419e808f001e00840bd8cdd01b2204481086d70ede33ec31e8fad1ba1060629e85370a5e05f40bf854103021ec40a2831b09d2176c198822d0c261f8e3118b108e1b1c343fb47d586720bf2386c25103021fbc3f187b10606242c37f88090572095438690270fa9202612a85370a5e05f40bd91dd0fa91f8e0bd817f1e32084417187e28fe30b5452647ef863613a429e852f0bb60cc43f147e589ca3d123efca871fa91ef63f288268bbb14f429785dc8f5730641108c148f1f127c28e475982fa1d640de81cb19651e0e3c18282838705f40bf81c28ab30cac3c1430b8136038a161c307207d0a5624986f484fb04bc6cd4269811e209a0e1c339101105462748fb30385023e007802105861eac0a8848d01b6023c134848d0f9614bc2a086491855023e29782c302a2150424686490f56008400780db1526023a0a8c7ab0586054413e8e4b04ff14bc00780210a8205ec06d90c684fb1eac16187b10a5e003c01085410c96036467687cb04d2205486c41518f560b0c3d8852f001e00842a08f6910e21eac3c482c30fbe194c27c81510c221eac16184f90a5e003c0108541030205ec06d8649052a0b8c342869f0ab105463f787b105861eac7b482b9060610d41a086ff0d9e05443c788310fe244d20a8c7b105863da415c87ef0616054413e827f19d90c2e3d88303101a1eac297800f0042150406d86490f7a2a4c18547ef8a0a0b0a3efc7ab05861ec4297800f004215047b488710f620b0c3d58f690fde0c8418f831d0fbe13e441c840708d2212433386850d3e15645858d169093041c21a48398f5614bc00780210a8206040bd80db0c921f1c14a855910f21a7c81447ef85720c0c1a088310dfe18f43679135015e33b454a8a930fde053c3c447f18c7a1fc23f7c83908161fba3efc7df1ed21eac16187b10a5e003c010854110e2198c4244559862e1562424c2b910f20c840a8831704fa09fc4278ced109209343f747df9ed20ae43d88f5f12c21f7c13f8a908fbf0ae47b48961058e0b0c3d887df19da09f4548c15110f11f7e4b087ab05861ec400780210fbd25863d582c30f6214bc00780210a8221c632580d919da2a523efc0db15261f7c37e86ff0ee21b3c3c790450a0a1f1a3efc7b106ba279c12387de8f9b1a4443c47ab8f620b0c3d582c90f99213e26d8d888f9b1f3442788158d161a446b288788f9b12546ee47ab8f5614dc297817d02f647742da87cc8f5714bc2a087ab0c960b0c3d88871102a43640578ced109f213c8d58810902b0b0c3d5852f0a82192c27c800f0f96138c40a864d06f121c6348887910b72a2c53447ab949a0c5c047460382fe06045818b0505f90b0e54b87ab0f620b0c170c69f211d023e3fb800f003a20fc4b0808f20bd0b0e16187e510e20b8418f8f390f8d0b8630185cd107d0b0e3f282b910b621c412687f7152220448bd86db1e720b0c3e380e505c12a4618b8a90952f1e243d887ab152e2a6c19d8785001e008454e869f153240a43fb831701b220440598e030542308a54ec25510e12a6e3c282bd10220c5c3fb8a99049a21c254cca8b0472200a54bc78910b61f1c66b890b0db52a563e5826921b12a4e0c0817b1c4115ae163856a952306040bd8999851e2664146415186420c0c0c0817b09c21a4441890a502a11eae3d885370a82199443c83210d22216c27987ab151f138434883211b111eae0be818105720acc15780e50f560b8c1998a4d0f8e20448e58166949b06040bd8a4c951b1a7c8124a8b89fa3e9a543d1890df9293614680cf224127fe249851c85bb2fcc0ff8be484e70a2416e827290ab134c5744831a2a20d023c2c1470f0920361818f2122811e3e3c7914110a920262fa822c8fe302bc676430b9faa1bfc36791410fde0c7c185914110711fae24087ea8fcb1a6443847a58a6e14bc0be800f002e05ec03785b303d11e16333833b1a2d1df634d88668d3b1a74438426984d21df43c2426984d21e9440647e382fa05fc7ab46f78ab2208c12787e485070ca4141421f8ee21bdc10f86788fc3126470f428392c20a0c3fb883f0ba62c020e1c17d02f6070c4188b1a85071fdc14185d3107d1f2e3e588108eb305f40bd87588f9b1ae43ec47cb8c82213a141cd971a2e0a0c18a800f003a1f0e0438b8085071f3418a800f003a021c188852f004215040bd8283234a364c3258bdb17ee3f8c5f24283862a)) (q (ReplayFast.packedGroup 6 0x15e40768c67024231f40e981d718c231c4023904d1a922062023cc4b008e01cc64b81211bfe31f20abc073192e055c0c5c1cb18c1055e0dd80ad01da319c0278073192e048401881cf037a31c4647834f1d9a1d8c3798441082e11ac52940ad81da319c0278073192e02b40ab81cb037a00c4630415781da319c0ab907318c1055e05680ed18ce013c0ab8e2b185a3b943b9845f17f200b40ec8c711dae3baa0abc0ad01da319c3b98073192e2c2c58681d303ae31846388bf90c3a068464e83dd08b643040908c7d005601cc64b854d1a5e1b945c686ed0316104c6168265025a055c06e41a180e6325c30e812118fa15d47548c1c815b2fe4647812118fa06240dd80ed18ce074c63081d718e21adc6168073192e43dc3b980ad0ae2131a056c12118fa323c0e98c6103ae31c47878c9f037600ac0c3804f02fa3efc234840f081a009403c81a10e921b940568c9b0a8e41620d0c073192e048463e8e290a42327430c8547193506260c380ed1952319a0c3c02d17f103b60398c97038a03b20b9c5d5191d03b60228c6101da326c0a1c83117f103b60228c61006205ec0398c970af6048463e854d01da167c3a487471a5e1c0c5fc8143190e408c0ee8c711c6a307462587ed1ade30b43828c8e8287048463e8073192e15ec2a68ec301db01cc30b8c9680e703b4633843702e62e9c0188143191e0efc0c3813100e6012c60e4187974e050c6478edb01da0aca0a1cba702e63b442388143185a3bd40c387e308d5050e5d381731da2321c0a180ed18ce048463e8d8d0e2634bc1b583db19363f345fc418798e203b46338ba702e63b4464385831e1a062418b8143024231f45868f01193e10542448c4b1e22392429c414382e6048463e8143074a323a0b9cba701da05cc6334143872e050c6308563030e3b3c6434187824220e20a1c18718e20e5c0908c7d0286048463e802b01da319c0df8ba700a216243ad8e2b1bda312c6168c9f021e028c20d80ba830f03b46338437174e078c0908c7d0ac63ba40a1c399190d03b607681db174d03b65d38bf9024231f4585870d18c2156c0278fd90662050c616802d183a3a8c11185911d6239940368c87072e0efc0788c8f1896011c37980ec8287050c2238ba70aa6397c64787e30de5050e0a18ef71839050e0908c7d02863bd4630855b00560a74625858b174e154c3b1812b191e0e5c1db8c87008e0e0c3898d2f1dde0dbc2368c9b0826327c7d9828505b225a406e4143974e1f8c0278fd9066200bc0be82b104c2009460e807917f104865d38121192e050c3628c668287050c0908c97174e0ef40c38cc5189601146308ef50bfe31c20c3c121192e2e9c0b9c1e1086d04860c38c87024231840b987150e9a0e3a0b9c1a1174e05cc1dd8c8f072e061c6438579028638b43f18c4a834304846308ba702e60eec6478397030e321c2bc814303421d1c6328e2d189630740228c6702fa1fb45fc41a183760484630854f02e60e5c0c38dc9190d04860a181211d26327a090c173072e061c6438579174e0eec6478121189638b438a874d0c3a39fa090c56f174e050c01e8b0b161a029c0268121034e319c0e981a103460a1c2438279054e0bf20d3cba702e6050c05381210382327c2a58397030e321c35981bb038e069c63841c188721baa0c3cba7202a0ec464b8173974e10ac0a1803d009e05cc630856f06f6074c0d180cf00e505ce2458c8f038205cc0a18cf5193e152c13585550826061c37386e50ea61d241d581c8830f050c67a8c9f04d6061c5fc8d090afd15566af814289173be40a1442b98ce050c215843306f610de0228c608857323c1d5814319ea319c64f81730a962c2c58686b31abe321c21b842b07c630720e0c14318e2070463081a703ba2e9a0e0cc71174e050c3b1804518cd05ce0a181bb02e631c40d38c6103822e9c3b18c66834f15bc77941738376050c01e81cd038e2e9c6308c67102a15bc1bd80cf0345050e2aa8c87034e325c30e83a1034e325c0b98c61007e2e9c60e804b02860eec0de8df5193e152c2aa8c870af2122c2cf41bd8376073c0de448b82e631845d3814307763074025803f0e8e01c45d3817318c215542ce8c86828705cc6308efd034e325c5d3861d0aaa321c64783a30af205cc6308c2d09160d3c64f854b0b361d1c632814318960a746c68c668917104c64b861d191e0e8c63881cf022a14843a3874b0e46122c2ce86e387f2262a2cec1d31cee319a2aacba702e626046304173983a069c6168027174e325c0e581730dca1d243718c9b0c3215542ce8c868aab326c64b83e50aa91b8e0e5854f0ace3afc1368c8682e7072c0b98ea717f116762a785790b39155659a8c9c837b25f463841a7a0a62e9a022c1bd18fa2e9c2aa8c87183a0f9464e9015192e00cc1d880510306069c80180450756323a2bfc1ff193506f660e8ba7037a2fe40168dfd183a155464386e30e0615fc3aac3e5193915fe0de857e8aab2e9c2aa875510730e6463e4755a0a61d522aac555174d1d5664b87550742325a3aac54f037a1aca2aac1bd0aaa39e464b4555837a30740258bf9005a39dc3718dfd18fa0ef46848ead1936078c2aa875503fe31c40138187185a09ac67a8c9e808b01440c181a7202a0ec464b807100de153c3a081e7024a01146254831841a1ffe6f78c1c86db) (ReplayFast.packedGroup 6 0x9e428e436b86b20d5c26c86c10eca0dba13cc27906d60a1437a84b509f621741c4846701fe1e2a1c1d1190cfa377a1b6c30506dd0dae14286f509ca133c27d864d0d160c140a0835906ae13d436086cd0eca44041b5836d0d3e0dbe4398f8910810db642b87b7083244d21b5c35702820a1437a84cf06b213d435a86db0eea0c7c8c2427984f20da614286f5069f13943d9427984f221741428f69071213ec270828502820d641aa835719920a5425a8da51bbe119c33e80e510f613dc2d2897686870a147b442f98b9a3fe2153c79d0d461eda146c2850a3909e627a814106b20d541ab878b04f21c8422880e5054e12c437c86d70e360a1417c828d0f650be61a983591f3a204c17c88510c82107217cc15d1a7e032c41487f9026e0b3c12387da84f3050413c82a789ba2102146c35306aa320463b9135076202bc09a4285893e0a143c542878e4a1b84377428589261264142885d09ea21440a0835906ae2702142c493050a13d442e42858e4211c442e835906aa039c22842038622362a0b0d1690d360a148b440d582c2035418c917904060a32142c68f14950a0e0f882e504c2084c68a8037002d09fe19881af045a1f7c17982b9141509f61c387a884f30d5c1ac86b484d30cc47d1423789023db421d876d095a1cbc3f5423580ae1da2112c7292261088e4ca8a2c81b700d486f80da844313fc0d38d60842f15742db420d889a1124626420b802e036406f808323dd081618d815e83ff0bb411a41fd989a31442248c4e801f003c28441dd801e08820ecc00f0fd9075e0078836839f003c46941cb801e214a0e4c00f12a50716007887c8387003c10b4005801e00120e0c00f0e1106f600785288363003c2ee41ad801e1d3a0d3c00f0e7d03d600780f48347003c2ac41a1801e1bea0c5c00f0bf5061e00785ea82fb003c343417b801e0be20b9c00f0c9d058e007863882af003c3064155801e168a0a8c00f0b310486007857681db003c29d408f801e12aa039c00f0a45011e0078544808b003c2604025801e1cca00ec00f08b1005e012800f802e1a2c0d0817d001e05ec00e86b9002e14f42978045104e0a0c27486270bb5011617182eb0f06209a00ec01d002e1a2c0d08826803b005c00781bb0a6e0a0c1898151002e0d0c3c14017802e1e341414017802e00743de804710b6209a010c4e51c4d007600781bb0a6e14bc0478759048e08dc2da81c30ff9005e0078157011e091c413400f801e01cc3ec81870316058c286804502fa023c0fe86f7002e08ec83f87fc802f062c0b1850d008a0682007c0730fb2061c0be800f002e05ec43384e509fe04840768cdb1c9a146c0d1801d03d2400c1638020803b061c00e862709d24282076c7d9030e01cc18c812102e613fc00780171c9a03b40aa802100de2e020b9c4e502e60b8c66d81a3025e39320d1c17d002e05ec0f381e50b621c9c726417389fe05f40bd8d611b363e4c09381e482431f640c3807309fe139429b852f02fa05ec09091dd04fa336c1718f931c9904863ec818700e6062c27284ff0a361aa43c283190f4a393401080ec80e7061c0398145035a0c6c0b940738fb2061c0d1807320ce0b1c09041a38fb2061c0c581570a6e14bc2a0864b0346069c3e587c7104e000421a86651bb61e2443c90450ef61afc29a8810834f061c3ec818b02ae209c21a808f061a194c11c81a706820ae42318802834f1bfc6758d63107d068e29e852f02f6317c04781ff03fa27420c5c2830dd20b2c141831309d205f40bd9132830f1f640c3828303fa023c14183130d1646420c3c7b10316209c13481a3030e023c11c86ab0386200a0c3c17b030d068e0c5826902f61ac40c3418b904e09a43be418798c6023c0ff88d4808b1a2c0c58045204a061a020c04120490686125808e83171ee434d87c083130fcc5f541878a7a14dc2978541030e209c34c88628043003c010864d093e037a0c3c69d0d2e208a0b9c667066a345a022c04510d9055e3e688268287138c24c8514824314bc00780170a82007432481b104fd03b6272800f003a336c3cb8716815b127c37a407386321fc2023c6830efa207a022c69b0d1e20b2015c1910bd900a60f6803103cd00060398c97024231f41d3800080072c9c6b04001974e000464d800318ce01140a18c60800301cc64b800318ce15ec056812118fa153430c859f0e921d1c60e8d2f1cee321c6b580010e821d52001c0ad008e01cc64b812118fa2c2c02780030ae615e464383b5191e18740c3802919360f6c2ab8c6103a61d742b68c9f1d2e1fba014c073192e1874056812118fa14843a486e517f200a4630901103fa1ffa014c1d32009000e0398c970c3a000c056812118fa01cc64b854d1dbe0f6c64d8bf9183a3aa46f7820d18c1000e0908c7d00562fe463081d3200a326c1ed80ad024231f40398c970a9a2fe40158c6103a6401464d86190b3e1d246978029185a3c0464f800306a60da483085bd193a3a8c60e40ad974e01cc64b818b015a326c0768c67037601cc64b8b0b161a00c43a2820b040a073c14c8c7081db01cc0e28c96815b06ec0398c97038a072c0e78619174e319c6308c7117f20d3c64f804700e6325c0908c7d16162c347608225193a15d40568c87076a05ca056c073192e15d4090836d18f9011e5d3818902ae01cc64b80ad190e))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c27882791cad15d618d84b5081e081466d808501bd15ce51a8f6d142915c6282855a8adb0fe4536455b87f224fa2acc64112690fce28183f28aaf1a5c4a540fd80fe03f485145238c822302260c0150012037a231c02f222111663498a7a82d7247453b40bd810a005a012c02508c605ac05e84c11bee0b5c22c44e986623dea0b5c0251e7e489c0b58a3f04a203bc4c8435d89c21a444d9904482d713a451f41638d3e17cc6ec862f1c8e36942d8823481eb0c9c4b1902081df17dc8d940bd8a4628fa040d17b06b9000e19b81f106361504001816b02c603d40408cee800703bc05e80028aab011c2a080150a9f17dc3014153860e054a2a6cf1b1db1152e24d86108a8f16b41dd8fd08a830c6c8f4453b9456190453745258d423e7a003c0070a4914be19c8aa2898f0cb45b0448ba13a2e02244d147227109fe2fb862d098e18ba087c633021d0096244802504fe1a448418a7a84ff00942978463091214ec245816f060a095412582510a8224844ad85f704fd15162e8810f8bd21d44087454184962762294c5510c861d4c294453d8cd2354a29bc18d19b914be244802508c614ec29780250a6e118c244853b04a2250c53d91b5132114ee54584e88a6f05bc24441cb89ca072a297c69114f5043e087872a8a4b043c2924529821e1cb2003c10f000d122624480248a47092c4ed44e984aa29e2110c31b0441009646284e9004a28fa1a8c3b30c5d0096532802508c624141a891390d9a339c0b78a8b128624dc53d44c79b2e157418987d103e200642eb858b003a19a414c435194ca1a9489c86cd19ce131c8a485291286148c1a8452984762822291c313232228247fd823f1325131e352832d1ffe03948cc808d0d4a0c3c6ec8f9b09c611c453780b502362f6c15c8f8301b90d464d18ffb13b900962918463098e299442183510b1a1a2c2fc91bf0bbe02345f981890cda00945fb4523920a299475d8a788a43136432091d08a1302d470744e988c628fc79e84c0898f29e43468a7a898329e41fd8a6489633bfc6af8716895b1384691400f8636003a255c47f1179123e2f18c8c8917092c4ee448984822822231c46314ed11b64858d7288d70c545b74165835e0592231c3f914c911664ed8249132108862728f1519b600d4110445586323c54272905d01a20886199822100f237ca21cc0ed050510de19482cb16c110d618b818d04b62662215c6a31a69107e12d82c7141510663528968882b1b348104383866a198c1c1440d866a197434443f38cc61f3a1eec6b1097d0e0e2838382877f13cc7a743bb80ca3a0c02f8016871f35dc21142438cee19e432985e504850e1e2738407091e10fa1c1c6850d1217cc358410f821e0fe4420416b866e058c0b5436f862a003a1b6c33320ed0dae1998eae86d301cc70d43598bea46ca0e4c315065a0722087c10f10d10d5e75b9198821f043c4204355889a41121a9c69f09fa17cc6eb90330a2a36942c98faa83970c6c36a808319b602140e5410f821e0fd441a434f86ee0dd400487e6854f124c144c6a90a390a161c4875e82e3139418d86d503b2336a087c10f093205c41538851050a1a44190849f092611c41a9835906aa0d5c26c885d0f161ecc279828909ca204c82e80af083e1c643608af7075a2bc2153c87b0f661394713887307f621020b8c49f093211c442882a70f15043e08787c9021e0d3c14281711ed2210487583690dae1dbc1b6902510f50da619e83fb049609041b4869f100e35043fd43698d52200443787f282e305c4142810f069e13cc1ac8357027e138436086cd21d621020b8c85d050a043c120880502e21f221a7c7c91c9a1eca1a1c4b510bd0a9e270835306b202d455d814e850b0a1441482a7069e3892153c8430ca61a8c27e810f0c9a14742388493093e0d0c0728e050f7e1eec153906f0e390d0e1ac835506860a9c41d884708aa1c84367913886870d641aa87190e3a1c7c36b8455227220f2153c4e106a60d6420f80b50f150a1641482a7027e0c3c1a18369050a147434586a506d60e1c279887307f6141441e42858926127c43d84e1029a04fc42e878b09e60a121b4c34309fe19344284343821e1f22153c10f0f9207143d9428d89fe139428d428586b20d5c36086cd029e1eca087c10f051909e60b48f370dbe194c3bc917304870e2470a9118821f090c08784f710f5043e13c824306d21a2c142814106b20d5c270830f0d821ad436686fd0eca1b6c89a913f1a4619bc057863d054e0d0c073810f1faa206c676881c868725dc0b3831f105d0a9e05782a712ee160440b42a786a60d540888c7719020ec45cf42438d1609e40a0835906ae1a7c15384e1061e0d0c18f82430d821ad436686fd0db644d47ea810f02cd090e27a887310ba090c8cb880486871a8c41442a789fa0a143d984e50a2d09e61428279054e14743528828854f09e427d834307060a9c142814106b20d5c28b864d099e139436086b506de1d943ba838f07760c2418787990f5a1dfc3db8f8b1eca1e521ddc36b1f12212a1c7c82505f21e72153c2850a3a050433a84fd0d46145c326881b09ca0dac18782a687070a1428e84eb09ea145c25a84b707060a142758517096a13d427b879110c20e2407f8466870f0e1c42243838d460e0c40e438787f621da1b7c83b0f420c3c1b54279850a) (q (ReplayFast.packedGroup 6 0x1c2c1b788ef0e9227bc4db825b044e0c5c02181968ae70fe40bf82790582009434985930e6e33ac36787350ee21434353919b14d6007c38589a11f021d2a160c4d307f205fc34982c086df0c848ec860f1ab90b061fc87a30f3105fe26987a502fd075611c89d282ff0fe4536836f05820fe413c832109de0cf40a2850d0d56299423d87950b2621346ae87370e7a194c2f28ceb0d7e24fc2c8830510aa47641998a2302fe18f42e3831904b60ae4314828f148a0754361436f87f20dbc536453f8eee1aec229436f85820dbc1fc8cdf146d14a6007857286df0fe413c8a650f2a24fc1998a3706de08da160c3f90e8a1e9c19e83f90f3609e41fc87a711fe299453683050b261cdc3678d23228233ac23d83210a7e21346ae82c10caa195c294853f0572262c3d6866f04b643944e9452990160d1c33785bd0a511eb681e87370d9e3eea3d3c3f90e8a1e941fc87990f2228dc47f859315ae1cda3a4c74911dd1e462c987370d9e1e423d2c3f90d1e29b23d1c795127d08ce36682330da10d2e189834a84671c6c09f823280ab0ccc18d814703e201522c9c4ed12ad14e616391308437093c4de41998626055c1628e9c82cb0cbc0b290fc832f33ac367910482af063433383170a7207cc19a825b028e086c0cc819702ae069c83c85931cb51e860d38e048ef707dc3bd42918496279a141c2f305ce0a420eac1d51aa1015602a853d0bb203b404790b88133052406f405583e20ccc18d81451a2a084c5b2808300aa0bf411580990505003e199800e8f3b0514833822709462da201dc03b00461e7c02c8db722ed1e6613c80248f0f143419487868f2b0c9c4c143f39aca0fcc358427984f20fe400c87558496274a13cc2790bfd1d266918a1484f309e42d146938d2629aa13cc2790eaa1d2213cc74902de1a3c26983f9127e395c19382788eab1d542b6479191fe348c511474b8e96237a3c6c257030609c23c5c89b20ae22123c4c89d20ae221a3c3c6a71a651e1616890fc8e9f1a3c3a7478384921ad23bfc68f13cd1df62fb916a8ef70cc46c547758a1a05823b1c04300a91d7618f880c8eb31ea415f8dca8eab140c2924753a2921d4634b8a6a8e9f1a5c541474987f21d24501474da0c623fa121c77904851d261fc823b0e911d2e69189ae8e9300644e9474589aa23fa13ccfdb09de19d413c4741a292243a13ccde104f11cfe12289e48e3308ec49244819ac6226a13cc47109023fbc193827884e70af413943658d320d92389c7130e311b9618d86e48e1f0514387427f8d4a09fa34ac473123d09f619e827c81ab0bcc06a42038652080a340c4770f0d14fe34a853e8b1b163434047338c9e41ea056c4e501591cbe00c80248e5b012c892456b83e23c5a05dc3310ad5009e01380ba868f1a3c1a3472b821a1e9a1b3c4d3060a05fa1b2c5cd23b1001e1b38365000d1c8e05a8a1681a30c6406881588e3b2ec41e047198e3227d4127899e8e33091411d89ba8e2b1f4c4fc471384aa090412589a68e1b2e2488a8bd88e13079c0f6803100dd01560f880548e0b0b148c146fb806200bc3da91088def00cc1be46ed81ba30aa375c3131ed51ba634788ca8dc71a3c50946b58d1e2672344c62f0c5a0fac2ae8389072216da303c5bf0b0a1884303465b8d2e23222b8c68f14b5077619781dc840f081c264c3290a7900662b880190f1910e6189919087d31a5c5084055836a10e43d182fc803301542b883e90d1614346cb86a70bee006404b8da880330cac0f883130bee36a400c84c9013a0bf421cc263036e10e21f4d19700a90c2e129823f1421015672b86890ae20fa402a85a30616012c375912523ca08543138c590dc50c2e2b885a30d120fa402a8e57071214341858b810a0a432c8f18db100a606048a186e30e0218946d286e901be39b2231c24513350156280850500a90fa672b83890d1215c435a8e4517b22e241f48e6d0fc6060432d8cdf08c51bae2808313209e03f4311911a8dd3140482780fc8dcf3bf44f840559dca3a8c02a807e8dcb368c05e46898ae20c4c34488648d6f06343da8d0e887b00cc017843c8d6b0e2471e46b39a620a4a306c1ed0c1a079234ec1ed03ca158c73343e98a020fa41ea91a28d130b2c2b84687971e2e6408a8b9e8d0b149c747441b8e0e323420d8c76829305246a246839e3e085233ec013222915d620385748993132488c81748cbf10041fc8a008cbb16b48e3465b892e217a2b8c5710d1614346b281608c9f1a6c34b8a4687830f0401983c88c930fe445d46438482239231cc40107f223f2319c3f911fd185e47c847f120518362b185b28bff0fe451b40fd892e03f22fdc0331c9d17e65cd8b9d073a2e822f6c4011295176e28085da8bd70b5482d45e98cce07c43ea45dd8636336a2edce4508dd03f61c480fc8bab15644a045d184aa090450845a58212040c00b45a3880225fa2cfc5f31bae197c32d80ed036216b431445718ae214341c14237944622ec11b8a5e8b273a8c2c9459d9436190451d4205817a08122ccc5991f49166e25a8ed4870f3f246df83868b333d6c6ed459384b60ada2c8c32110d508668158218846f02dc11b457f83e215fa2c1c3e308dd15fe18d90fe8af3100451040bd810602f2240c8cb090229d22b8c5710ad915de2698fda8ae315c427884d30aee462423890388aef) (ReplayFast.packedGroup 6 0x2fa240c47313ad02fe05f920d02ee008c0fd90b501e6075c0468e30878f3e2c01142d39f82233a147c16f124902fe0118177017e07e6064831904b60b240fc40bf878e13c4906817708d60cac01182d3062213c4269850f0e6e33ac39a848119f218f412d8581051e010c05f44818046096c53f81f913ce199c05f446b937a3f0447a43c7a41a0c321a3cfc10bda1d142758524861b05bc0118f8b127105de01182c902ed09761258924821f0cc407f834d021d02fe12d80fb029602fa121c50d0a5e40da0bbc023066205dc68c850d0d622ea20bbd18302ed052e0a5877a82ef14bc28686ab1751043e01281fb08e6035612589d680470994121802301aa043c8dc8176821f008c13282430a1a043c87d8227161e1d9c29786aa821f0994382824281ab035402a8265048614340b0852f0e65035606a80548047099412180230a5e1d4c0118265048614bc13c810f01a209746ad88bb0816419c443425d84f21a3c4a2810f09a6143c39b86cf20ce03443c2410f80460994121852f004603441328243043a1a3c3048279123a043a11ec9c70a1d05de34d88b0821f134c44789450282143c4658737064e33ac6ae825d0afa227418683470cde05dc2e58551021d035634582651f02090a01dc0e50a85008e068865b09a6183c263873719d6008c11e8481049a0d9444c40238a6e0994121850d08d6034432d84d30d1e183c263873719d61cd4673878b058a14dc18c814504b61c7c276827904ca090c2868bb302ca07dc06a80230076128c84486530dce06b47ba80e51e22016c7e983c7095622ca29bc0d10cb6134c30784c70e6e33ac36787870f1214da3c5c88d1ac62222307c0d104f222dc1fb860e898f13b413c84c68baf1a5c486403b84b60c4401d45379132342c440412183e214dc2eb81208997092c4af44ab899611e425541938326278a3c2c78911751dde0c98a410f690f061e091588e970c443c2468f84ca05bc121465f835a0562121ccdf0485131e2878e8907ee22ea240c481117111662f983ea848715e40688241116108f645783f71155075611e81d5098e090c06888c4847b0754121850d047a3d241fc8a630d1e1a2c8df8458847b0fe42bc824314c608f44e7424387f2090a236c5b10791090e13c81d508da1d2c13c85790cbe07548ab84d314da0c8c27890db09861b7c72b847104851d2e0ea82791bd614343538f7e8e8b360c7e0468f80aa22da0eac3f90bfe1cbc0ea85788cbf010449f447f94ea11fc52d460f80aa230a2f5d2071de115e60cc89ea898f0b4c04d807683331d1477d819888db1a2c7bf41998332010432f892d13ee1d14236824b13521cbc23c89fd04a217ac4b5446d863e13c4269850f06ce1cdc67588550c7a131c23688e4898f0ae418c80c91ec511b627884d308d90cee307834683331a6c4fb4041a29e010206bc3f90af1010602080d1115101163478a3080831d2c828874b0eee0cec068878b1a4e0254702801900820c44397825b058a0664022865b01ae131a3c5cd27012a381489381a6898f13b448e84d30a1e1cdc7a3888686771d2c3bb833b069a1a2c26380d100821e2a263c2c5098d1e2e464889d20c6221a39fc23b0e7d1e1e3c588b88eef1d2406888b08e971d2c3a4912d0bfd1d5623989028ea7007c374474b803e19223a4c2410d591d1606888a08d5b0fe4501469393ae11fc4e4462994ea243c82089e68c0311cc53045c58d160cd4870873281e303c48ce45bd8612190426c85bd080a11d47bb45bd8c8242b22dac5b51ae107365da8bc1039a2f522dac3a507562f1a177c5bd14ed05ae086816a84eb002406c416ba19e05aa0d8c2ef05e60b3c15641878362061c7944023858a096c13a85b51fda161c01145bd88fa295a257c33d0b2228b208dc477023507ce25781f3017d07d60fa85c48b270b5466c4591941e265a05fc0bf019a005a291c3891b4a0a52285c6a52335080e28588c70a46080a2b9c2cb1bed148e3528659065234cc6aa85e301ba221c4548523185602e4460456d8c5a18bc8008da48a17231c101856d0ae6142c458443f89c610fa285cd41111e142c2c882511129164634891b48ae715cc45844218c8210822b9c241114115b686888b08a5335346ab86308a172a2c465436f8d22232a160c615192509f643f88ad0172228a11bc27d1161080e45d83fb119107260a2831b0bd1065e05e86d481a3034402a815787f21a6c51b40d187f2007c3a9805581a2065c0ab801f07f2143451b8055206e072202aca37039228dc02a87548393090450140d1803e065c2858157028a199c6938315039208dc12d82c5040601f43d0860101a108de1fc8236832f09e41fc8a6509a6164c39a8ce71ea224fa0bfc17f11d202dc47d417f816602d450f415787f223fc269827907f2007c5328593058205fc0cb873702ae1cdc67589d31a1629aa0cbc17f0582010400f415784b6055c18b81968583134c13c83f9058229942c9873519ce28dc66b893e8583134c1fc827914ca164c39b817f15ae23fa0bfc4d304f20fe43c88a64803f15b426982c102fe09e428680250ae6164435683f90d26164c39a877108f61cdc6758a6b003e09e4286870b06de26dc4f7879d07f214a22c8c57302fe1e1a2b9c27907f205fc16080250d26164c39a87710e6e11ec2b98ceb0d9e051c3498a6b003e))) (q (q (ReplayFast.packedGroup 6 0x9e481a87370e7a1afc00c84ef047a430c04041a38642068a0e4c0f5008a13bc1ad801907d20c842698367109a357412882b90ca6179413488da81eb07241fb83870e5e00941c18505105603d21c3c055008a0e1a1fbc045039209e4569903487d30d6c47a43879012232a0e4c35b03910e0e1ad8055008a23dc4df8fc1003201540b78fb886b7015400f8649008a031400c85a306ab0c6c0a2835486b307c4198853d011e06da1aac8590bee06de0f883310a7a34840db876301da084a169c1b511c509e6022872f0189006602a801f0c92453c00c41f5808a0b4a0e4c055121d03d602a801f1121026e022888b101224ba00cc55b0032026c1fc80f511fd026e1fc805514d900663568019013605740ccc3f9008a07d204dc3f9048228da00cc019004a026c00c8025064e066204dc4d300aa01140e485790136281a0e4c055008a0fe430084c2833301141fc81990aed05ee0a2831b02f607220cec1731ab218140ce4019808a09e400c80c482af011406288971f8221fa02ac04500aa0d540ab801907060d6418d81c9028a143481b817b867217d4690817b1ab10d661c1835506b60e1c47f83f7121a0d641e3c25111b50e1e1fc882b10de24fa1c1c74906b50dc61208a0486b7055c2ff4355808a03140ab8355049622c21aac045018a22720ffc2cb1ef23daa0abd1490b4501160ab80450c9d06760bd81fe808b01143a7832f033a1a2c7cb8022833b01140ce8354808b1a2c0228f7f004501168a48045033b0d6c0ce874e86b70e0c1b891b906b50e0e1ad819d0d161dfc1fe85710bee45ac3c14371833a1dd21adc19d0eea0674371835b033a007c3458f250dd10d963458f1286b7067411f86b4861b0134085419d833a1434399830d033a41441ad430d833a0c341adc0d10cb50c360ce85570d1634d41f48875061a175c1669106861b1b6c36782c30ea106768a4830c82b737340ce815a86ab1a5c517415781a2055c34591f5229a1ba21a3c27d0e460cee05980b711e10c8e2028420861b14342e243058fee25020fac0551175068e183873720e21cf20aac5f30a0e055420681f50c5616ac0d142d39e7e0312040c0811271087e192821e849b0cf42c842438e721c520bdd0ed02f505ae900816a832b0c7c0ca401f821a007a02ac10d00a9034608680d08473139c1c340fd8a0203f20ebc5010b0505ee17982a2819f0bac1ad40c587f2274c06281d7019e10047e283f90d9a29ac8a4817a819f0314067815d0c65075e06280cf02ba453c169416583ae33cc00b40cf819e275c06280cf0472090c01d81650bc619047b6876519421a848c489e68487033c4f280cf07ee274a11cd14f124a033e06783f914bd033e06283610b46031411c8f6d0eca1db435e8fc5019e46243a0423989a203148a7803b047223b47dd86cd229246245184239919a156485f41fb97fa303a062c3f9018907e62b2864a818b031451b41d587061aaa0e7c0ff19f906662398a5e832b0c9c19189f882f74624536417799ce1dc41aa897682cb00ec4da410f866a0ada067d14f119d026e59e869480830b3c7d4403b832a033c04d826500760104169826502ee026e08784d30135043e0ca80cfa062008a04dc265007607ec0cc809b0472043a04dc265007607540e7847908e207ec0cc83230046065406784ed11c226f40fc89c90c7a059422089d306e210541b289e52312026c0bd89e6839f134c0e741fb832a0994011815d00760754269831103320c8c2768f430c7a07e467c86d921ad07e6470816519f50656132803b0082156c0ca826500760754223819909a6073c12081fa839f099401d84c30331065677d802282ef00ec020892482cb245c3b2410f91ea03262058a36807700ec062c24b018900ee2ff802300760c4429281f8818b0fe44e9404380863a7201dc02303f200ec0628b24817f11e447c403b82de00ec12e830d0077134c01d824b019100ee0fc8965017e043c01284f103f6143c39a871f0a5e008c16a841f007628f2087c023032a07e2064c1f902ee059423540bf8046043c0e780bf083e07e205fc471004602fc064847f0b2607e20e7c023017e073c1e3824d048643a4278823c849b13c4269850f0e6e33ac3858a468487093454141cf878e26f426989e7063e35744f283050675065619884ea82cb0cf4121410f9f16090a05fc165068e008c28680bf021e120434984ab004a1d2c0ca809b039e1a9a087c0bf0a1a131c30b8537021e150c355877c8a87026c3a5410f8a6e008c05f84c70c2e01ac16a84710a1a1a9c087813a8a6f0ce45518023098e1d540128617017e06540e7cd59039e177c2fe44c7898e14bc2d144c789a63eec36683471056008c05f82d50a1a131c18885370d4e43f229bc023017e0d1c41584d31f761b3426383110a4b0b5404d90fc898f4624525434782de2494169c8cf081624fa0b2c4d303f20b4c1a384f10a1e1cdc3678165098e107c31444eb835e05e2263c4f11f821d2c350863882cb134c1a384f10a1e1cd467382d303f20c4401182d502ca11ae20f89e682cb13c40b2434782de233c0b78925068e0b4e16984f10956092c23542d382de0b4c27784c709d6090c46844eb84861d12263c243124d0b4e16989248077096c05d803b208512ae470882b137907e690683c70bfd05de1e389bc817f05dc01181f9078e) (ReplayFast.packedGroup 6 0x13f40c5827909c6102213cc3470b3a178c5c842599b3200d401c82cf035e157c1f2860501361aa427d851b09c60d1c2ce8259186630ec61b83ef1861063e03c91a2811315ac03c81f1031e070c10980370111070e2ec8d9706b1063e8d9856b035e07c403c8013233e36648d181c3031e379c2ae81e884df07c48e28d1484bb139468080ca84b303742ce85e31869093626d847709ea08cc0a7417182e2381211cc55d1bcd086e334866b003907ce30685b883ab063418b8d0f03e63a720e6c051072906de6d88b8882ef0064484415b87be116a07ec4e520b9004637980110001032e00180250fca032a074c1770436291a065c003004a03f406581cd04ba05840ac8fa5077a03a20acc0190bc6088c65040cb814a000c01280cb039a08e400c85e30446056412c412f80320752065c003004a125c13780cb01fe04d207ec003004a056c07e812f026206dc2738ddb080e3e9421e8f5a836f00640ad812f026203f405285e30446073412e816119a6333c00f83ab049627120acc50300763e7c063412f81fa000c0128239003207342f1822304b2006409780fd0bc6088c0db8a56825f02940ad81cd0006009431f803b025e140c7cf8dd70be6438422e82e319b6056486983f08473376c7d787dd1f4903f60018025092e03f406584070472377a07ec0190446178c0e68259000600940e6863f0a0600ec7cf85f301f9056e0018025049a056c074826f803207342f1822304b209760e680031aca00920adc0a5049a01ac0ad424d839a000c012824d0922006411185e31aca09660b08ca0849b000c154802481d3139c203849101d107562f1822318dd073600181d50049056e0ad801e836f2f4c1d58bd682b7006484a40e9887a1662063c01913e502c600c8a56815b006414040a586c2029427280031e8a0092052c02106aa026a010c0c5003d000e0018f9d01c5000e0108003014a0c5479380c71a56346c20c800709ca02c40ad89b90bbe09bc4b980ad0b7201c416681cc8163008400180a51e4e34740978f86814b001c05280b1017f092c4da40a58042000c2aa80070346286a003c0070d163df40014047808e1a643488a82808f291c3468a4a800f0d840108003017e2a2c79c80b1000e253c27980471eda250469f8f2c808f2a2c4a783210eca1dc433c85e5036e0972003c0030042139412680471e820c7c12587f513ae274c2028f6d000e1d94074825901490936545824b06aa279a023c33105a6011a058c003146e0fd405841b7828a0c6c36a8083036d067631d85f10cc905de12a8278817f000c0bb819d0d52178c05f825514e6190465040bf800605dc0ce85e30d5216745238a3b017e26f42e785df19a90676272849b0d52387a0bbc17700060674126827984962792126c25502ef000c523802102ee086a0cec02102ef111c0a2831b008e15042f480150339000e00c8a2d06c2000a075c019132d001e26e84f5028210143208f6d0eca1dac673877102ee1b0438d81671ede10741e883cf01d6195c32a8006847b17140b040038032007c11e8003044634fc84d423d8032026c00f802102c207d48714003803e000c0fbc24b02f700644f0400380320084198809b003e0c240a2831b03e2000c0bd853d129207dc12690931a2619ba0fbd1b3035e0b3c32e808e83eb17d419c81af059e09a48db822d0cc207dc2a382f682f70084223817a833306bc8c7415d8032251a010c02102ba3e744f5815d1f3a00840cc82451e7a28ba0ccc15d004209040cc41c98d3228ba0d1c255145d06667ce8a1a82bb00840abc15301c700640714153803228b207ac9d50b9e17344e640d18d2229d2010d14f0041026e00c83dc8043054c4968021128234fc38c402182a600844a7809b0d22034427284050c8213647b6876b0e3602b437a893d08e203d20a9c0d1013600840a98d3f23f9054e27a814104ca178c1208a13140a1a44202864109b23db4650876504961dc40bb86c113523e4464683cd0daa1794288901c81eb10741b1893e8043034401085d10135034604d80c58032437204dc0c501a23cf404d40c59272031406bc9f7047626f2062cd3f1476034420284e50636336c05784f50282031451b40d186c2007a062c4d90c82031437c86c10e361d9421183db0a41031626c864107b20f5c1c785208137034404d80c5142205745028f851e4e02bc509868d080a10ec23a80ad13f9034604d80c502ba09145398f27015e0c5420280ad14b211d41b2843a818b031469f8712818b026c3898a3b148e02fe272831b19b602bc51b85cd0b7a02c60568a328137006404d8a0c814b02c4052409b8032091453e40818032283202ac6370821011600c8a708077006425f402380322a0200fca430033011400f803b004600647c5850d21f61f1200fc055003e0fe404d80811149026e02280c51e7e011406280bf01360fe40408019142a20ac6a08930817f020406b409b86b623b4040c19903ea066404080190bfe0fe441590c3127d0206040835b017e026c3cc40bf81020fa41ad801904f202fc12a890d1d560f1a04dc47b110d0206040809b09aa011406884ef0a1e1cdc367815281a30e1c3cc409b81020d6c0688886810307d402280f509de02040e484d50a1e068c26a84ef008a143c39b86cf1cea0d6c00c81570e5e08f40b7809a810301140e480f509aa)) (q (ReplayFast.packedGroup 6 0x19440c5859d01a21fdc12585d50442275a0c5cf3d044503e610184dd0122088c0a685490166348c06e859d0d9a339c37781dd0ba9001e53a84f3012203bc003859d1206034419091a7049609044e1867913ae281415d85e523661052065c0ef0b3a032c2ea80f906e1032e52f80ef0b3a032c481822322721b346738251082a062c49b8a7483171a7c69a859f140a08ec4eb40ef8876088a048c0ef0d16088c7be8091044603bc0c588a9087a0c042ce418b821a037451388ed016a024411180ef0cda1a2c28e8a23031617545468fe10b3a077628581a3811a2f6a0c5ca27016a0934614853b092628746a6873081df024411180ef087a3cf44768223012203bc3528a27088e22a2077c0ef11da032c45480910446062c2ea81a30a1605bc4da823b13d5068e454859d031617540b783848317088c048818b0b3a03bc476824113d60d5405f418b944e3cf48a488ed14620c3c89f80dfa3121b32048c223145e068c04885d501be23b40c588a908821a34518868b061e289c89f86cd19ce10ac4f591f71aca14ea0c5c43d0345037e51780df014a093c4da40df8346088c18a84e51e4e46f485081a304463e1451880910baa28bc2f389eb06561a347938d2b006a037c054831509ca05147a681f1050e0bf429d811b852a05d2048c18b1152289c11185e3012a3ffc47680dd01ca0c3c05a845b0d4640a404884490cda30a42df81dd0a76046c15c807683bb077423085670e0d116e517809511da28c434684408347068c2ce44499152289c04a88ed088f03746174287946228bc34686a9050e175404a88ed08833aec5114287945e1a344548a2708ee101427982230282039c27d844113820f34143845106fe25dc36f87791b763e42220c3270db640ba21ec18b0baa088c21e853b000623b422084f513d6436c36d86cf2272288a220c42b146219ec3c08415049226d221ec4951e8a3e6c28e84e5145e288c3458ebb11d910ee35291f488471a943c7418b9e72088a077c59d049626d42ce822301de3ce42ea81a303160e1612089ea83172a2c7f08a31236a094420a40ef8b3a22a417c818b13d60944077841486030b847f042f9848216720c5ca270b3a450436b876f145e062c17c8a2285ef28bc3208a7284b3096417b830304710966180830704b10aa6154823b07091006040823b02f507fe0d782cb066201dc7b581ff05ce3d5c35343fd87fa10045e542dd83120b744e944218a5620ca20ec21b0c250afe0a982d3057e03aa20ac98f0c8225ca0e4c1c90b9e17344ac41c994d6174c4af41a7834e15a47488c5c834f09bc0e4840b034d0d1e2c48fb68557355c155433b868e0cec4734411946610363488a5a88131d344e944079b4a3762152c48d0b420a947a5416182c231ca1b0c0b506c103de0b080f68273357c1bb803302710f4e16383d288030ff41d08bd087fb0eac1cf8bcc87f3199c023817487ef02d452743f1896a12f21f7c2d90eb22e62106c20d19710fa6224844b18ad064606e819087bf24fc51b88ff0eba297a1eec393071a12921ebc56707ad04465c78b9f02222e4a1c7c69914b10b1625b8e70854f12dc73142638b363d120e2c407081e037a0e0c3191e2a03f469381d91c0906c601c8e58835b13cc29f8f6e830b44bc0b3410582f606140a940bd848a08ec15340958a0a0cb47578025000604040828cff004a000c0808105040607140e08095209602f46f784a30d0e0b140d84095820a070401280030406071404a81ad0363128c0b581598446123a07bc6ab02b103161ee82d2811f0f7416980e30136023c00f838f03ea0312047c3dd05a6007c0718023071e07dc10482b904820204047815d02c246d2047c331035e03dc81390c50362098c0498f7b0a8e023a1eec01f057a055a1ecc5610ace18c21ebc03d06f90f469038dec879f186c30a861d19a10efe3158da10c610ef627a80e70a11006600c91ae871f006425742ef80320bba101c0190405088e00c8222870f00644d24385803224aa1c1c01914cd0d9e00c88be86cb00644d843638032229a1b0c01914490d6e00c8a2885ef006450c42e98032220a169c019118d0aa600c8922854f00644ef4281803225c213cc01912cd09be00c895c84b300644794239803223aa107c0191201072600c88d6834f00644c341a1803229f20c8c2d90f521cac611418b8392286a015d1b3005603bc13783130c0a1aa40238bfa81131a44487402b8ad601e404481450636062c0e1802b06b1062e8e7833101120c6c0f881450a7a15fc052856b00f246cc0d781bb0316064421b86a9041e069c029810b04c20f940d082fd0056159c5af8b55166e0e64703420f835e0cc429c8019011210dc0c8818b004a029410191b30bca08240e5820f04720c0415e87f7077e09544a642398472292449d8a39235a1b647a84239a36a24e2107ca1b146246d412a89328413006430541918d162edc023418b803206bc044856b063602948c9818b032207a48239115054e182a0c8c08906620c6c0f881450a7a46cc0c881a08317022418d833103e2051429e91b3047200ac0d040898ad646cc0448313062e083c10481af031e07a40f2838501de062c15c8259151e09548d986051505096612a890c831723d404d8d99006a0b3c0c782eb05d20f8412c85b303161aa43f083470b3a178c0238c3c8317) (ReplayFast.packedGroup 6 0x832126c49307123a0211cc5e3174907760868075170104ae1ba893e824b09ac04840b9858628ea008c2cd002208e409883851d0e04ac09881dd071e02e2008c38f03ba0e14098812b07e2004473d80b98592178c1a18940802304c41c280b907e20e6c033838f03ba049409583b10732009400884210a3e0b243d7843f04990d0e20b841a817307741cb8385024a04c409582891c0a13f430882c90bc6175461588cf128202e449a424d8baa32341268c4883bb0d0c0ee8239870a13ec2a5835e83bb077411c83430b7107760ee8343024a04c418f82b5000200941d1839e863f0c7c6418c8b064a31e20eec12b070a0d0c09881dd047216e41ce812b070a0d0c09881dd07470d9c0ec8c76873b322c17e8c7883bb00cc0ee423984720e5c1c2813111ea147434f83a2863f0c7c1a580b118e90c7e640833718ed08e61cb8385024a04c411c831f05721bd42cd851d0ca61a2c34f8f370d1629b44e1890e84730d0c1cb83850262009427a823906a641ac36d82510d9e2374875898c8473009415c84f504710d0e1cb838505720d0c01284f5073a1e3c34583a9074908e61d38238875324a41d3c6fd19ce41aa1d2c39b11ea0e8e8c38a4a873f322c2268c46873b0e7c0988385072e0e7428e868b146e0e8675d8a46873f0ae40988385072e0e7418f86f5099e14743458d88873b23d4128825511b10d0e1c2812502620d0c37a439b8d3e1e3a1ccc4f907620fc4233439784ba0e121c7cf39070b0b341bdc01f04a203aa058c3a901610dd61fa80b086e30ffc0584367874e02c21b1c47d01610d8623a80b086970e8c0584341874202c219dc39f01610cde1ce80b0864b0e6c05842e9873202c20ecc3ab016101260ec804884c7125413142d5812a026a0eac2d503a909f6174827c83a30ee40e842a589f20a92190c3190cbd0bae086875880870bac021423389ae08ca0b6cff302d90c3e3488a6c86031a44509427589ca1c5c0178742802b005413a42fd874a02c2107c4d909c2083a179c37b04f10b0e24180b084db0a1c13c8493091a0dd2029c0531f6107661f48c55089e3332008c01115e50746101849b1aad01266298cc7089a332a01fc56f04da2e04024803f03a2080c6d680a51b3107462b7826d17110126161856f04da2e24024856f04da2e02024cd47075a01240e8856f04da1a1c4fd81d8858701240e8856f04da2e620ecc1d917250b0613c83e50c5d0aee231896a84df04f4343820284cf16d41e580b084af0aec51f405587c6056c21380548463187416041c3831229ac0e1861d1921070e30c8c790c360f6c5354183816a28ea0a3c68b007504fe127825304dd045e075824902f5024e0498afd02ba461c0114093822e171c0498313010223543459191043d045e049813f028e0c4c194815701660e0c04084df0586060c36686d105e61dc4365811701ca070c165821f847e03aa0e1c08106520d2c03b82b100461a2c32983250cee14142798024827f055c18380b3027e0ae41a5807700460e0c040868b05861b3428290d9004a099c279821e83072d94109878d05f9024e0a383130652055c071810d03e207fc26482bf01262d9410982fd0306095c2708270812707c42ec81c3012608c217cd15d0e210ba6086833a857711dc51d411f9a4602cc08f428787920ff40584279878a17e40584105820a03aa13bd19f2375052e0a591bc84bf0b1c21a4121866234da058c27714660a1c13b8a3304f2051c05888f905d2296c13b8a330576294412f824113fa09441258337130a04844e440b181620be449e816f13fa08ec11089c885f309dc17c427984f224f213bc0b104ee29641808f3d11f10c0613b8a5905d2296c05883011392142c49e827f13fa12245284301860224f40b7823b13f90c0627082e914b6037c7dd427785d2296c3468277127a025447c8ebb14a109de1748a5b0d1a05d405885e713fa0cac180918703e223e48c4814509ca39b43b28d1d14a209dc8d68a1c8603093c4e442e981620ba405883010d3e0a1a180c287204a24f4058827905d328cc35182e92292296217cc27914650ba61228d3513f9097e181903f0d9e1bfc19082510682092c12086cd09be0cf4174825f0406023c79c918912790ba64f4896d005626b211cc6911251006600c82e906c602e41b3401980320d8411c4279816209e41c782e108190aee19e8675082109e614380b104f2092c12089c913fa46d41288984850f095452c427985c2296a126c44b190908761bd8d0683bb0de4834837683330cc40cc41a98d4205ec1898f6b0342094c075418b9e7e05ea0a6cebb070503e60b782788197182410e8397037616c40d78bf117ce15ec0d487030e8e262472a8be51b8e2faa003c0ef0baa024411180950196043406e80f9000e240a07cc095016e0772077c0910c8203e411180071e7a240a065c0cb01de230207cc09101f2190411180071206097446040f98b3a0c7c0488223019609045028a8b14ea03445438534819719040484007800e14ec06588c10122088c0a684e10166348c06e86cd19ce03e42ce818b14ea077449b85d48317088c04880070a76032c460818b01f3152453a869f1ac9001e00380f9031745242ce40f994be001c1118a8b140a03e448190eb0d9a339c86b8a8d0ba903e61118f8505f1001e52f8091044629d4003820301f2)))) (q (q (q (ReplayFast.packedGroup 6 0x70c0bb410b8026467c08541f38c560f3c0d0417986e205e20eec0510e21076e12a8a3683a70914040412f862604ba0e7c5cd14bd064e2d685af02f216bc1b8417986ea29aa091cb9b021f0d9c5d0410986621dcc6cf8db8820712540e740f382462f22018c0e3019a086c19e84e30212144c6b2810f00ea0b1c018835f02f207d402381e10b52040c149896f01e500c603a82c708ba117c028871100de1b0c01882e31d39043e5d48375061d042607180cd0406138c0848eff06e60b1c0ee41098a0a07cc07180cd04360cf4271851d041a042403a81db058e074c31285eb03261474312825b1cce0a2489b86631ace043a0e9c075058e36148f68fd706621ddc116410981c6138c0f980cd0406042410e81108213038c271821b0a3a07cc066820d0a0a12dc0848225058e074c2dc8dd30b12189c44f920d1ad2191a112c2030d0e087606d8b808437337c109c375146d083e4ce869112f506ae1878a368307060c47a4103819a038c27181f3096612d47838e2b0aa6457c16381e1020611bc4b7822482f331fc1748c888273022447a40f3a26e3a742db82e303b63542066c0e309c6125407f84b5096611a4164813908ce03cc09d900900a203347cc81ab02f208361d1839c82f30b24732896f1e1a1ca40bc41ab84b612ec25c8317031a06ac24382a312de079a0e9c4b3096a074a0fac1f518f20ba464141f586ce0d0463a41f389ca038a0eacddf0542217a0e9cd9d08c9069e03e80c5804205bc07180c5034e05741f9825902ee007c1018bf50dfe1b3c5a284ad06b5069e34581a7028d070e0598156836f0d8c08e41a78672438200cc5e30032037461c409983e20cc41138098834b0a041248364833f0dbc4584129a41a04a412489bc833b403c128823f13ed062e5d88e80827f0dd44c540eb973a0c945cd40b1816230346058325180d02c60588c05066e3022058c34b0162300a05ec30b0575028e051807d0342093c0c540a3814602f403e808101d619ec0fa8022817b453c0ae40a38476062c03ec0210136023c07581f5059e0582013c0270083127c24b800302ee009c24f80e302a6009c24f849d092e009423883230089009e013807d1e7e02f4051849100fa009c02080e304463cfc8a780770d161a840ae802308020cac6c88b6105fe083c8e9866e8147009c16680a3004e000c03e8f3f229e3a8419482e5055e0ac409381a501d502f60d0824f02f5028e03e802700ee1a2c00180e31e7e028c09f81a10d421084737819f034d028e0138ea105ce0b9403b80a3035e410c27481270d39028e013807d1e7e453c05e82a900ee194c350868b1e6e008a03ec027093612540208df700ee1a8c0ce807d084234c42dd8f6b19be074c1728fcb024e35d482180a30e7608c417b407d833a009c02084950006453c7b583291e7e01f417282af03b606960d781d4833b009c02084951bf2067403ec0031d420ca41728313055e0ac43b9812700f9067601380411bf201dc3518df7092a000c24d84211d420c4c7e5807d1aea26ac2ef81c280fb2e045c48dc304f1010616680268007000c0124027833a125424d807d004e0b3c02081d282470ba45e74041833a009c03e81f30082453c091825d1702450c5c441238b5a0b3c0d781e5024600ac0d24123806e2e02020c5a9059e125412e914f036e07545458041017606bc091876103ca0a0c2458f1683ab2e048aa8b88836f16b42d4821b122a1f140ea81b3036d07ce03e8027071e0b3c0d78fd103e6161c2c2826883a707b40f7877305e5067603e8027011e0b3c5cc412d844608e2094c8b512f501f609482c9025203ac12e807d004e2e043228b88825303ac24d807d004e06645d2407d81d6125424d802700fa0e144a885e304b60b2407d92071bda0e542fb82ab04f101f624d85e30936009c8a7831700fa481c6f6825b059208745c08b89203e09e203ec49b240e01f4094812300861f1203ec49503e20c5c3e286af05f619a43f44027825a049c098802700fa126c24a825d033a074c903820d0df601c4873821180262f62106c38512a22a2c3b086ae83a70a4c13d8bd9052600c40098070833b01f424d80270bc6066460d90e7005a2fda0ccc41504a21672051cc7b190a0cdc64a407d81d6009e03e80a3011e009a051c491011e038c051412f890e084a051c131025d009e098812d1846049c61f80a300fa038c0868025004e0004227820d0331009e250841303760ad4634834118da078462d80270f5631ba0ccc07d0262023c634407d80fa125412e806500be2f640b4c4fb02c6394c73541639cd2361a03ec25d092a126c02f8131024e04b48a7807d012e0eea020c19900820674821407d9b6201f41c7816302d214e436181d308421aca0b4c5e3048501f605083d500fa36c417181690e2608440e984fb066a0acc39d82b507cd05a627d816302d20f9c18ece3f041905a617182ed0bca17bc0b487612112090e5fb80ef81de17520b4c31d05c60acc0e982111236090c27b8be902d23cd436d833f24390e5e0b791ff02de27dc0b7823f201d0e3e2e889f7048a291a1c3c73f1422093c4d440bd834202f41278386870b0e141288253049226ea1c2c385049e09544aa4385899625e2075c0eb04a209240c5801e868700241bc426b80d60042106c773056507f60fe820d196e113c65d420d8896) (ReplayFast.packedGroup 6 0x3a0d2c25d001d0686296800e833715cc00741998962003a0cbcf85001d064e285800e830309fc007417b8856003a0bbc28d001d05ce7cd800e82e30d4c007416d852a003a0b5cd55001d050e0a1800e82c33cf4007415f8fc2003a0aec611001d0566793800e82af40b400741559bee003a0a9cf15001d0546791800e829b387c00741499ebe003a0a3cf61001d04ee6c2800e826b1c5c007412d8ebe003a08dce4b001d045e28f800e820b193400741038a22003a07cc48d001d03ae24d800e81c7126400740e1892a003a06fc493001d036627d800e819f138c00740cd8d3e003a065c4ff001d031e352800e815b1a8c00740a98a3a003a053c51b001d029628b800e81471454007409b8a26003a04cc4e5001d024619d82fd18e901ce0ec8c8280bb19440484059801e05d4345822880130bac11b4005801e139418d8cdb001e001402c831b03e20cc40a48196800b003c05180a500e60b640e5800900b236dc00282f505e218d202cc1b500090026007831b09ca336c0078005014a0264004805d00b213040e2848d159502660078197001e028c0028073014a0c6c0a2800d1f1a103c05480c3014e02b41988e1d053e0264249809a815b003c27c85950b2e11ba04cc1f1066214f404c841d07f217645b240a3835e0012050c6f5001d026e05280cd0405023e10e800e8117376400740879efa003a042cf87001d0206007831b1eb10016007831b09ca336c015800f000a021436a4005814a01cc16c800f063613940af8083028a07c4198853d014a08b4115800507c20acc15682f504c202641058057054a38cc2c6842f0a3101ce007831b03e205147938d2b06563d3404180850d16132403991b1101e00141f080811c660adc130817280e7003c20c831b03e210dc2a68d2b010634747938145036a0a640398b09019e1052040c00f014a13940a284f90aea046c266407d8b72064c2d940458652338c750403b81d62e7a011c04f1b01006e3b480091cb100562fb84e8801f003c051801b05a6055c00a817702ba12b406f8022802b00ec8a480148037028c00a84370036038c02282230bc604b46ea8bf6808b0c542738fbd1baa425c5c4401b802a00ec1aa8081086e087a005c00b001201f200ac087002a00ec022808b0036002c03ec02d06d1006e01d8045002a0dec00d8087011e022c0f1823d077e01f43118c1f018e0c6c0a8407d80fa00ec022801506f6006c043808f011601bc0f1862f0d560554063408f8a9e17dc6d182e709d1022e045837b010e01f4169806300960bbc2538c168117021c01d8045002a41f4355823d21f61c3c1ea808b0096307a045c369005a1b94045401b811e00ec00d907d02c1006e1bd80870136018c03480ad0076011400a807d001e0b4c047802501ce30fc1868db70036368c3cb8e1a810f01f4071808f010e0b645cc4087810e026e1ba8382810f2e24071803b0b622e040439019077e00ea043c1ef03d20a6c0d781b3053a05b200ac0151712005403e80e3014200ec169800f0386026c16c80e101b2006c8f185f723661f0a00ac07d01c6028401d82d3001e070c04d82d901c2036400d80150e2203e48f185f72366021c06540f980fa0b4c0e180e30142038413b8bd881c32f6c6cc8c12814301f4071809b05b20b4c0e180a101c201a45c740e180fa0b4c050800903862e3c88a8bda814300bc01a8b80813701f416981c3011e308c04d803517d1026e03e80e3001e023c16981c3184600543ab8c3f12ea026c0508024813700ec0c08044807700ec04d40ad801e057201dc0ad034200ec12781a8819b2e4c4fd8b988143039c0ae405f8ace1bda018c1711a4d007e0518e4b01461254050801f0dd6040c03282cf2012017c28287e50dea023406680e1003600c2050c01f0146040c0328495059e402402f850504ba1bd406680e10036467c018ce8301422f6200fc0a3003e00c47a2401f8146125407f801f027640247ca8f9909ca097405283151221007e051849501fe004409a8d5f059a098c133829f03be25bc0cc801f0bc6066c20a8bd2818b189c106409383f61e4c4e940218b72064c2dd401f85fa2f2200cd0d50ce5003e00780192292006404a81770342051c0a6401982de0082007c00f012607fc00f800f015a453c049801901c602540bb8203011a055c0e18505060e34143668771018a16c40f986310bca1a2c0408023004a13cc54240c58386129c1778bdf05f22e12049d14f015a003c04a8177022e024c101401981c6003c04a81770b8e006400f914f057e04140d2820309c20c1c25682710da60b7c0bd86f10401007e00c800f012a05dc79f820301260684129824501f1006600c817b001e02540bb914f0406024c0d0800f03fe074a00cc23b001e07fc040400f8046031400f80e302a6003c2a48176801f007c00c800f03ed03168a782d28033056416a914f0032056406282088033453c0718095003105660b58159229e0066282801882d7337c0224159812a011207bc3270779011607180f720fa01140ac8003034d056683e816b09460562022c32f0d420d34022907d1c4601dc18a801904d604b2022d07d094201140acc0e302b1011683e802506c2011200cc223094600640b5c16b05a508966e981931ccd087614291df0a45063618882d119c206343948d7f1e61086e04a83968387)) (q (ReplayFast.packedGroup 6 0x3a8417282e7070e03ec0848071016200d4274404581220114049806b002200c479f8f0b0bbe337c2f180ad180230440928bfe815b072412480b8808b007c049801100ee02b4210852700d60ca4078804502ca38c47aa4061803e024c0088077015a000c01980a50352352c08b83771dfa149c210806100d6030c5ec8ea105c603c40228f551d46180a061d19f025e023205cc25313c9024e16680d9035204f47508cdf062638345c0401185ae0042039c2c313ae092c05c4005837a001202fd08701c6342202bc03100122fa2027c0310405012607180a08083052406685f306a2077a01fc2bd11d900662708018806300c4105803f229e00c410481a51272292c47a8327008244e451b4041806208248a7893900921b34673906c807f00c4020804f00d616c401f404f84a2453c48c803104120944107899d009218240278031041206941e3404f84a20904270835d11aa26cc32b865513163e443eb85c90a89012600f8024807f099c02482cf007d0126018804100d611b201dc62f07b20d0c72940318062009c01d8049170200440f180728093009c0548031003e013c0248011039a14cc293858f068e00a40c3404f815208d4112813a8093007c013826701220d3a018c155003e00c4024804f0ee6351c00d8e6103d5013e0248031004e00ec02b805f03c21b14027405f83de0cec0ec8c0a80af2e1419d8b82809f012401881e51cba079a024c01f004e00ec024805706760bf460140498092087c0ec82fd180d012611a8bd88063009c01d801f009200c43b98171018a04fc0498e5f0b12013c5cc85b700be0bf42b181bf175d024e3b9826720461ae2027ce5f0b122ea42db80290ac6023a018c0310093007c0138025012604fc061828700660de4038804d009e081402440c39a8e414c70b858b221501260fe8049068207640e38cb08127024c1d7801f0ee6351c5d5813e8063009c01840ab818e18ba01dc01f0006030c055803b021a0744075802d024d03ae6cc8162818702ac00f87690006004a055c0ab0076007c061812300a2042a055c1f5007603ac77f407380e60cec055407380e6320201dc03b005a007c0018013031e05a201dc221007606c41434221803e000c00983950ed2149c70c8267031e00b40b4420d8d22253a102c1a7084107e60668dd6829f11dc11940b5880a02d40a784db157506de260872682fb310c1a08c46828f03641f3410f894a040e07580e300ea040c5cd814702d6031c087414781c603ac03a810301b22e6c0709067028e043e2dc810e81c30b64070414781d6038c03a81031736043c08180eb01c601d407c80cf024e029c3b485890c4e004c2db85630385040e212843302d6040c071868b02ea00e40758075028e056e1a08ba103622e0201cc0cf028a386c2ee84cd0072427a0a3c425019e2a245ce83e317b200e421280cf1cd21332099c5f72195049e0938b9a826317042f0410b9ca6042c014862a824f0ba45ce410b9cbe394c31741018132029a070c009173103161ba81aa818703ac070834e810300b46cc80811bdd02ae1a08c8a80fb292c377893880bf0bf45dc405b8b1201f202bcc0505d2302201ac58500f900a60bc80158c4e00540a381f4802b031404d801500b627b4298803508be129402b80cd0c4e031c081868b0052009202bc5dd01860812014c9ed0b2e14c41bf85c71b2e0394238817500ae0ccc0808cef02fa0f8c20180291f420e5a014c20300ea00a415c81b70d8e1b2438f8ceb08a212a4279890b23b223da02bc45f0f3e042c6b78b80806b365c3138015018a026c345817501d6049c6a682791bd202ac1f18b88802b03140bc8627028e0054101803500be04c418e81f4806b05e406280150406017c0758147006a04cc02b82c90bc500d60018b81002600d46cc816880af03ac09982c900be189c13c87731f9e015c380841480af31ec1b38c94802b04340a381790c46189c062809b03ea005402b8b890ee6129403a81cd00a21c2474c85330e4e0b1c0fc844280af07d41c9810d0e1900563458175018a026c0bc86271b2e051c0fa815b02f2189c0a380c503ea015c0818e13004a0e542988d69021a005462080e7025500561b38ba100ea00548f641479a1217ec5c040c5828e0314106807d0b1200c2106c1470419031606281479a8e159c68485fb044608840a383450d06177a0a3c5fb0442353406781468443189c11042239e3a17ec137422184ce02446a6421f980a0d9c606421d91ca0fdc50241ef98120d04606414d9b4a0532048c0cf014100c60488030812700cc02883b100e1023e10a8092803f007c1c4808e8387085416e40ff878600ea047c0e101fe070c5d6403f83da00fc0f7405f81c202a4047821f0236017c1eb821c811f046c02f83d701c2023c106421f8c4e1a14742806b00f9017e10f805f01c2402202fc11b00be0384008826b03c6083210fc21f0236421c5c0421f81c202a4133821d8c4e157434290f10b6500c663b82e91901003e018800e84170e6c00742098846003a0b4c169001d058e0b1800e84030934007418b8316003a0ffc221001d07460e8800e83f709d400741f784da003a0f9cda7001d07a66c3800e83bf101c00741d388aa003a0e5c9ff001d0716162800e83870fc400741c1854e003a0dac1c1001d06a62a5800e81fb03f400741a785c2) (ReplayFast.packedGroup 6 0x29a002c0070132001200ac007013a025c0098d97030200c410180090bee18bc721809b0bb200540028103000e00c41ac83170099005600381f100621114036910901020b6402b40138062080c0048471000e17dc00980ab002a027c01182b9003a01d406f80250066121200ec01d14a9008e00e808d1702002401880070bee004c0558015003a023402b809d020647942228293051618aa00ec007002a027404b85f7002602ac00e80230642015a011c01d013205140038015012e17dc00980ab0062080c004872d23ae426413c83ef0cfe010c02a842c803b02640038015013a025c2fb8013015600c40de82d8802b001c2fb800900620fac00a83b500e9005600380310bee03641f683d5002602ac1018bd92132023407e83ee802704a406380070bee18b4004803d00390026004802d002600c400380a90046390c014838d0712449400a402d8062080c00980070bee002405580a9004600b40f88e4300520e341c480151f1a11140369109061a0b64635402d8062080c06c80070bee0024055802302ba2fbc0398389004a095c23b898f048e275a004c0070bee00240b080c7030218b40a6803d011a15742db83b71701002600385f701b200c40548627001202140468ce503e204ec016803102ba036c1374009806202a43138007006e00247698128806f0214018801301b202a431382030d16001c2fb815d03e60f7c1d78188805b191c16c4015800e17dc06c80310c56099c101815d002a352a011c0070bee00c414383eb078201d2009c16f000f004c10d819d0326055c063832d019e0d342f1808d000e2fda009c02d0082012c2f9819d018e0c4c029805b0c0e017c009835702c201ac01b81628027016c0298023005a01040ce8161018e012c2f98607020600c4101821500d6036c00981b9170e2e2c32c872a80bf031c77385630b85016e016819d018e18c42ec80530206012c011805b04f2017c1be813317b1016e02583e5008200b40ce80c70c6203b46cb8313040e2f62029c1730339013603381908097067402580c7015605cc1d981de809701340258041005a036405485b70052158c10a81c1203901360258041006200b4011810300ca16dc2ec804d0eb60f7422b845d03f2014c06281751752026c6cb81d71711014e01680c70626446c344404d8082012c70b8023024d012e01680230096048c08180ab0062080c10c83ee8097008c06c8267009605741bb404ba19604ea020c02301b2149c2f7804b008201341c8806502ba016a026c28703ee0192025c5ef0a4e008c88b85a710420e2c865837d02060a1a020c0d90b0e16241f383eb00fe131486580531cb2019407f403d8bde031c298862c805b25440b0808d00462e0200ec0d9045e157400e8ee71c75008e018910f00ea00f40168063004a012c1da83eb004617bc0f483d50406010402691a31baa01c4073891280e30c6c2388913004a00c4101819509ea01c401284f502ce1b743658119023a02bc0048f630ec20aca038c20305720612026c0310099018e018910f00ea012c1da80d91c7a031c053404b8062012c03a838d224a01368878bd8809700c4887812c807b00c47c68075009a0c3403683890402037c38e402d81be241a00bc06900c6005a006c00d005a07ea019d1f31ea10056019803d0f3e0442000c0250062080c048807506fe0d8c0008015094a0c7c0f0818b009644540508da50c42023a00ac0cf00e20054045407186fe0004018809100ea01dc0fa80310cfa01c203bc0010122021c018800b1fae01da000c37f0122414c01880331fae11641bc84210002113c037804d02f902460ad837f024d01de1bf8bb103e901c60f081c280cf06ec0704065804e043a030c2cb1315011600d861f14d5006e00d804500c21a2c196834d00060254065814301ba080c0bf8065171d01863458087008a006c0b980df0d1605ac030800300ce080a032c04500ca006c3458173076a07140f4406791fe297c536893f01ee2992032c01b0d16057c025804500061a2c032844500ee0b440b080dc80cb0114345806500e201da032c045000601948ac868b015604cc196834d00cd01c66f180a880cf011400182030d1602ac31881330b8e476c083802514be3c245114065808a05640c7801b0d1646542e3806511fe001c5de406585a21adc033401b808a006c032815480cf0c441a482ed0702459c7868db301550196165804480771a2c0b5401b8d160194033852902a2006c01d4067808a0194001868b00ea019c0558631058217dc5ec8ee5200a45b44c54067808a0584032858900ce0e5411a821080cf01942c4868b00ce0f9410b862c80d7058404681812285019e345815100ca16240228003040601d40b08bd9011a036c5c3817f07a216dc2ae85631e65019634580d900ca14a4067810301450196345804500ca17bc001807504f218846f68ba30cda03ca032c0d9000618bc0a6862d07d6051c6d281030aba13140988157094a39bc029818100fd01868a48045808a069c0d5405b84ce0d3c143404594d61a6451b402f804e02a2001c0270005008601081f4803f049c02d8122802309144724003800603640084003803e000c79f808c802301840498011006201140328067005e16e409b801f0126004405883291d420b946cf404580c2007c049801100ee00c402280291d72))) (q (q (ReplayFast.packedGroup 5 0x9c12f82c7011a2fa45f78113022a01cc5f18029170201a46b3401b8012004c01181830012004c0d38023226a0074345801b018a072c5258a3b004a13cc0a7401d80620024009801d004d00a600480130062009c00283d30345009e06e827d0bc61674615402381b211c427080090026069c06780f9014e009434580231436047c059917b0d921b6c08c836d00f9008e06c80cf014e1a2c0098009003b001412f80c91379004e0cd80048013036400481050002004c1ba88fe80030364082815d01f2000402c80cf014e00c40a28017003a034c214802303ea2e743128fd707d5008e02c803107c607745c4401d8062177409a89b923aa049c3b48122802f0364212843300710026018820301b200c40048505002e178c00e80a502da008c004801d002e178c28280270bba04d4077816d006247545d24027801200740b680170bc6004c02e8c2b06ea05fa00ec1a70026007400b85e3001212d404c805d007e23fc6378ca106ea026c0ea4023836e03bc5d240178026069c00b801d81b21a2c0808088802f00242828013002e233c04c816d0255005e12d8005058e002400981a7002e026418c80fd21de05b402c801d00460904509402384b600141638031035e052c2d28db8803b00140d38013002e002404c816d04b60b1c505824106ea280a00bc25b058e243c50586428013004c0d3833d000a009401180090272243c4678017048223b420f88e48013036401180250132029c052868b000e002400b80bf0482007200bc2730609002606c8099014a0c640a9800900f601e485b8b888013001416380fd0182002404c8017037a06cc0f64019801200640024023834e004c011836b01ca00940028027120607fc06a40278d2210c40d68653004e23b405d8642804f07fc0e980be8047243c53a817703a61a2c1398a308027069c06c8303067a00c4009868b033e029c067830f207e1b34673802306ea072c01280d119ae053c10684f302de1ce2011c00500560904180401381b2004c00280310046232c270825f146209cc15e8a75023e11c40ae4023800a00c412f8241003a1524101401d800a00ac4f540138522092c018889d0a9226d40098005083e0a3a00cc083002e406c002401584ca178c00180dd002a0074059801901ea008c86c868b17c210e46728b90804709940e782f68033138469186d70ede0c24132867100320bdc3468a7502f60914502401d9206005632080b704ca178c00186ec802709044d440098b620012003c0270949001600385f700260484003801303e2060401882030012040c04b809d002a0a5c002801d0c4e191c026401d800e00242fb80d90ada) (ReplayFast.packedGroup 4 0x904000825104aa0064508802b01d1002e00081db14d5001e0038049001a00040098007001601bc0288fd700b2028400b81f5006a0faa006c0130406001c08d802506c62e7c02c8017003d001e06c80a5001e05b40cc8013000e054c09a8319036e007a003c0010332004c00f800d1fae35bc00380210bb5003e000800f14e60fec52f400f8142022c01180250026080c013801b00520004354800f04aa24e2007c001001e03a2014c0011506291c4a581b504e628ba00dc0250142022c01180130406009c33a801a804f02543408cdf1269008e0008471004a008c013819715060fec5364027804a009c07384f50052114c329802d00021aa46ac85d0805b00045258d59071d00a600087210e4a33ac3708cd7205e291c51b82db1f11009e00982028047004c10184f50282101407386ef1a721b6c36e85e50d7611441bf8147079a270200fc001003d007623b80b4803700040d04005800a02f2006c00b00190066002899a8027000c0d240098002011a003c0512229000600d8001003a036400480131476069c525804f00360264053868b014a001401280070d02286c18c80fd03a60b1c12d8153018224e4505801901ad007600d809902da004c00482128037002400980311162002400988f501b2002400980050062006c054815d0d16)) (q (ReplayFast.packedGroup 3 0x23fc5369187127d0036002800d0016001c04c80cf0006080c122821c801b00140038099001a0fec204400d8002001c00580050132033c0018203002a00340c68441002100362e6825313150016000800b000e0264067800304060054535890d145e102c4f2818d0e0a0012005c001000e033c25d84b90132002c539890d148e090412591ab142227941138a2e8017076c12a800701323aec47a40078002002c003800d14d61024122825300c23474501400d8016000c0068203001e05b405080e3004a00041fd8a7314ba0072007c00102f10036000800707f62432005c001000e002c486825511e9002e000800b0742) (ReplayFast.packedGroup 2 0x1868b005e000c34580870002000c34580091a6a001a000c0030406002c345804500020fec32c8004801700ec001400180020052003c001071d00160008a2e800700040038099019e002c0018203002a0014006800f11da259412988da801f001c04c800b000a00340bd816f1d76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26115 : (runProg 6 (evenMask 217) (s26115,get4 s26115 0) p26115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h40 h60 h62 h80 h88 h91 h102 h103 h104 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u7 := (R u40 (R u24 (R u8 Z363 8) 24) 40)
  have u6 := (R u40 (R u24 (R u8 Z369 8) 24) 40)
  have u4 := (R u40 (R u24 (R u8 Z372 8) 24) 40)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s26115 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4407,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1120 u6 6),(R Z5555 u102 102),(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨(R u40 (R u8 Z2050 8) 40),(R Z6987 u6 6),(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,Z2831⟩,⟨⟨Z244,(R Z4912 u102 102),Z244,Z244⟩,⟨Z1347,(R (R Z5867 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2255,(R (R Z7454 u16 16) u80 80),Z2255,Z2255⟩,Z3254⟩,⟨⟨(R u91 Z550 91),Z5173,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u29 Z1501 29),(R (R Z6332 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3618⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5377,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1786 u39 39),(R (R (R (R Z6716 u4 4) u6 6) u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u49 Z2589 49),Z4052⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4536,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1155 24),(R Z5621 u102 102),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2159,(R (R Z7173 u16 16) u80 80),Z2159,Z2159⟩,Z2867⟩,⟨⟨(R Z347 u72 72),(R (R Z4976 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1396 91),(R Z6024 u4 4),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R Z2289 u124 124),(R (R Z7487 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3299⟩,⟨⟨Z593,Z5216,Z593,Z593⟩,⟨(R u29 Z1557 29),Z6392,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2490 49),Z3718⟩,⟨⟨Z932,(R Z5422 u102 102),Z932,Z932⟩,⟨(R u40 Z1824 40),(R (R (R Z6787 u4 4) u16 16) u80 80),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R Z2652 u60 60),(R Z4155 u102 102)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4611 u60 60) u102 102) u124 124),Z87,Z87⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5743,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2186,(R (R Z7297 u16 16) u80 80),Z2186,Z2186⟩,(R u62 Z2965 62)⟩,⟨⟨Z491,(R (R Z5039 u60 60) u124 124),Z491,Z491⟩,⟨Z1430,(R Z6092 u6 6),Z1430,Z1430⟩,⟨(R u109 Z2320 109),Z7749,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3401⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5295 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1629 u16 16),Z6520,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2519 113),Z3769⟩,⟨⟨Z993,(R Z5464 u102 102),Z993,Z993⟩,⟨(R Z1865 u104 104),(R Z6834 u4 4),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u113 Z2713 113),Z4234⟩⟩,⟨⟨⟨Z176,Z4691,Z176,Z176⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5801 u102 102),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2225,(R (R Z7409 u16 16) u80 80),Z2225,Z2225⟩,(R u91 Z3043 91)⟩,⟨⟨Z510,(R (R Z5099 u60 60) u124 124),Z510,Z510⟩,⟨(R (R u29 Z1483 29) u61 61),Z6228,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u62 (R u45 Z2339 45) 62),Z3467⟩,⟨⟨Z722,(R (R Z5324 u60 60) u124 124),Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6632,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2551 113),Z3866⟩,⟨⟨Z1031,(R (R Z5500 u60 60) u124 124),Z1031,Z1031⟩,⟨(R u103 Z2019 103),(R Z6914 u6 6),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R (R Z2785 u102 102) u126 126),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4426,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1138,(R (R Z5574 u60 60) u124 124),Z1138,Z1138⟩,⟨(R u109 Z2115 109),(R Z7002 u6 6),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2840⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4922,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1352,(R (R (R Z5970 u4 4) u16 16) u80 80),Z1352,Z1352⟩,⟨(R Z2266 u60 60),(R (R Z7460 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3263⟩,⟨⟨(R u91 Z558 91),(R (R Z5184 u60 60) u124 124),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6340 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u109 (R u103 Z2423 103) 109),Z3633⟩,⟨⟨Z906,(R Z5386 u102 102),Z906,Z906⟩,⟨(R u103 Z1796 103),(R (R (R (R Z6733 u4 4) u7 7) u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2604 113),(R (R Z4110 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4543 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,Z5638,Z1193,Z1193⟩,⟨Z2166,(R (R Z7197 u16 16) u80 80),Z2166,Z2166⟩,(R Z2888 u88 88)⟩,⟨⟨(R u65 Z440 65),(R (R Z4988 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1404 91),(R (R (R Z6042 u6 6) u16 16) u80 80),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u45 Z2297 45),Z7516,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z601,Z5224,Z601,Z601⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6412,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,(R u113 Z2507 113),Z3729⟩,⟨⟨(R Z958 u27 27),(R (R Z5428 u60 60) u124 124),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1832,(R (R (R Z6792 u4 4) u16 16) u80 80),Z1832,Z1832⟩,Z2661,Z4168⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4658,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5749,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2197,(R (R Z7304 u16 16) u80 80),Z2197,Z2197⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z497,(R (R Z5051 u60 60) u124 124),Z497,Z497⟩,⟨(R u91 Z1442 91),(R Z6128 u7 7),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2325 109),Z7781,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3433⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5306,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1654 u88 88),Z6544,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2523 49),Z3794⟩,⟨⟨(R u24 Z1000 24),(R (R Z5470 u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1869 u104 104),(R Z6845 u4 4),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u62 Z2742 62),(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨Z183,(R (R Z4699 u60 60) u124 124),Z183,Z183⟩,⟨Z1321,(R Z5810 u102 102),Z1321,Z1321⟩,⟨Z2238,(R (R Z7435 u16 16) u80 80),Z2238,Z2238⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z525,(R Z5118 u102 102),Z525,Z525⟩,⟨(R u93 Z1487 93),Z6292,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2381 u102 102) u126 126),Z3495⟩,⟨⟨(R (R Z748 u7 7) u16 16),Z5336,(R (R Z748 u7 7) u16 16),(R (R Z748 u7 7) u16 16)⟩,⟨Z1733,Z6652,Z1733,Z1733⟩,(R u113 Z2555 113),Z3875⟩,⟨⟨(R Z1038 u88 88),Z5511,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R (R Z6935 u6 6) u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R Z2810 u39 39),Z4329⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4458 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1142 u88 88),(R (R Z5581 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2133,(R Z7028 u6 6),Z2133,Z2133⟩,(R u40 Z2846 40)⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4936,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1356,(R Z5988 u4 4),Z1356,Z1356⟩,⟨Z2272,(R (R Z7474 u16 16) u80 80),Z2272,Z2272⟩,(R u62 Z3268 62)⟩,⟨⟨Z569,Z5193,Z569,Z569⟩,⟨(R u93 Z1527 93),(R (R Z6348 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2467,Z3642⟩,⟨⟨Z922,(R (R Z5405 u60 60) u124 124),Z922,Z922⟩,⟨(R u103 Z1808 103),(R Z6761 u4 4),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2614 113),Z4119⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4574,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1198 u88 88),(R (R Z5651 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2176,Z7212,Z2176,Z2176⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z469,(R (R Z5009 u60 60) u124 124),Z469,Z469⟩,⟨(R u91 Z1409 91),(R Z6060 u6 6),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7598,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z611,(R Z5238 u102 102),Z611,Z611⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6432,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R u113 Z2511 113),Z3741⟩,⟨⟨Z969,Z5438,Z969,Z969⟩,⟨Z1848,(R Z6799 u4 4),Z1848,Z1848⟩,Z2673,(R (R Z4178 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4663 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2211,Z7351,Z2211,Z2211⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z502,Z5072,Z502,Z502⟩,⟨Z1450,(R Z6152 u7 7),Z1450,Z1450⟩,⟨(R u45 Z2330 45),Z7833,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3454⟩,⟨⟨(R Z694 u16 16),Z5313,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6560,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u49 Z2527 49),Z3821⟩,⟨⟨Z1017,(R Z5477 u102 102),Z1017,Z1017⟩,⟨(R u45 Z1880 45),(R Z6863 u4 4),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u62 Z2751 62),Z4288⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4710 u60 60) u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1328,(R (R Z5844 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2242,(R (R Z7442 u16 16) u80 80),Z2242,Z2242⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨(R u91 Z541 91),Z5141,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1492 93),(R (R Z6309 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u45 Z2386 45),Z3531⟩,⟨⟨Z776,Z5347,Z776,Z776⟩,⟨Z1752,Z6672,Z1752,Z1752⟩,Z2574,Z3880⟩,⟨⟨(R u93 Z1070 93),Z5536,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2029 103),(R (R (R Z6940 u6 6) u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2820,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4516,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1146,Z5603,Z1146,Z1146⟩,⟨Z2152,(R (R (R Z7078 u7 7) u16 16) u80 80),Z2152,Z2152⟩,(R u24 Z2853 24)⟩,⟨⟨Z343,(R Z4957 u102 102),Z343,Z343⟩,⟨(R u91 Z1388 91),(R Z6008 u4 4),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2279,(R (R Z7480 u16 16) u80 80),Z2279,Z2279⟩,(R u62 Z3279 62)⟩,⟨⟨(R (R Z587 u4 4) u16 16),(R (R Z5205 u60 60) u124 124),(R (R Z587 u4 4) u16 16),(R (R Z587 u4 4) u16 16)⟩,⟨(R u93 Z1532 93),Z6376,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2484 u80 80),Z3707⟩,⟨⟨Z927,Z5411,Z927,Z927⟩,⟨(R u40 Z1819 40),(R (R (R Z6782 u4 4) u16 16) u80 80),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2628,Z4139⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4594 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1203 24),(R Z5724 u102 102),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2182,Z7275,Z2182,Z2182⟩,(R u113 Z2933 113)⟩,⟨⟨Z478,(R Z5025 u102 102),Z478,Z478⟩,⟨Z1413,(R Z6076 u6 6),Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z7703,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3331⟩,⟨⟨Z615,(R (R Z5265 u60 60) u124 124),Z615,Z615⟩,⟨(R u93 Z1594 93),Z6496,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2515 113),Z3762⟩,⟨⟨Z985,Z5459,Z985,Z985⟩,⟨Z1858,(R Z6808 u4 4),Z1858,Z1858⟩,(R Z2679 u124 124),Z4210⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4680,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1260 29),(R (R Z5783 u60 60) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2219,(R (R Z7398 u16 16) u80 80),Z2219,Z2219⟩,(R (R Z3023 u27 27) u60 60)⟩,⟨⟨Z506,Z5084,Z506,Z506⟩,⟨(R Z1465 u124 124),Z6192,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u62 (R u45 Z2335 45) 62),Z3460⟩,⟨⟨(R Z718 u80 80),(R Z5318 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6580,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2531 49),Z3847⟩,⟨⟨Z1024,Z5495,Z1024,Z1024⟩,⟨(R u40 Z1927 40),(R (R (R (R Z6886 u6 6) u7 7) u16 16) u80 80),(R u40 Z1927 40),(R u40 Z1927 40)⟩,Z2773,(R (R Z4302 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4726 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,(R (R Z5857 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2247,(R (R Z7447 u16 16) u80 80),Z2247,Z2247⟩,(R Z3235 u61 61)⟩,⟨⟨Z545,(R (R Z5154 u60 60) u124 124),Z545,Z545⟩,⟨(R u93 Z1497 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2409 109),Z3591⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5369,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1761 u102 102),Z6696,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u49 Z2578 49),Z3885⟩,⟨⟨(R u93 Z1083 93),Z5541,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 (R u8 Z2045 8) 40),(R (R (R Z6944 u6 6) u16 16) u80 80),(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,(R u103 Z2827 103),(R (R Z4359 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4410 u60 60) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1127,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1127,Z1127⟩,⟨Z2083,(R Z6992 u6 6),Z2083,Z2083⟩,(R u103 Z2832 103)⟩,⟨⟨Z281,Z4916,Z281,Z281⟩,⟨Z1348,(R (R Z5870 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2257,(R (R Z7455 u16 16) u80 80),Z2257,Z2257⟩,Z3258⟩,⟨⟨(R u91 Z554 91),(R (R Z5175 u60 60) u124 124),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u29 Z1503 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2420 109),Z3619⟩,⟨⟨Z883,Z5378,Z883,Z883⟩,⟨(R Z1787 u39 39),(R (R Z6722 u4 4) u6 6),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u49 Z2591 49),Z4070⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4538,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1186,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1186,Z1186⟩,⟨Z2161,(R (R Z7191 u16 16) u80 80),Z2161,Z2161⟩,Z2868⟩,⟨⟨(R u1 Z408 1),Z4980,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1401 91),(R Z6028 u4 4),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R Z2291 u124 124),Z7490,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3300⟩,⟨⟨Z595,Z5217,Z595,Z595⟩,⟨(R u29 Z1567 29),Z6396,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2496 49),Z3719⟩,⟨⟨Z933,Z5425,Z933,Z933⟩,⟨Z1826,(R (R (R Z6788 u4 4) u16 16) u80 80),Z1826,Z1826⟩,(R Z2653 u60 60),(R Z4156 u102 102)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4612 u60 60) u102 102) u124 124),Z88,Z88⟩,⟨(R u24 Z1210 24),(R (R Z5744 u60 60) u124 124),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2187,(R (R Z7298 u16 16) u80 80),Z2187,Z2187⟩,(R Z2970 u60 60)⟩,⟨⟨Z492,Z5043,Z492,Z492⟩,⟨(R (R Z1437 u27 27) u60 60),(R Z6096 u6 6),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 Z2321 109),Z7750,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3417⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5300 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1639,Z6524,Z1639,Z1639⟩,(R u113 Z2520 113),Z3771⟩,⟨⟨(R u24 Z994 24),Z5466,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1866 u104 104),(R Z6839 u4 4),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u113 Z2714 113),Z4238⟩⟩,⟨⟨⟨Z177,Z4694,Z177,Z177⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5803 u102 102),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2235,(R (R Z7410 u16 16) u80 80),Z2235,Z2235⟩,(R u91 Z3044 91)⟩,⟨⟨Z511,Z5110,Z511,Z511⟩,⟨(R u93 Z1484 93),Z6232,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2356 109),Z3488⟩,⟨⟨Z724,Z5329,Z724,Z724⟩,⟨Z1723,Z6636,Z1723,Z1723⟩,(R u113 Z2552 113),Z3868⟩,⟨⟨Z1035,Z5502,Z1035,Z1035⟩,⟨(R u103 Z2021 103),(R (R (R Z6917 u6 6) u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R Z2786 u102 102) u126 126),Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4433 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1139,Z5577,Z1139,Z1139⟩,⟨(R u109 Z2116 109),(R Z7003 u6 6),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2841⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4926,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1353,(R (R (R Z5972 u4 4) u16 16) u80 80),Z1353,Z1353⟩,⟨(R Z2268 u60 60),(R (R Z7468 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3264⟩,⟨⟨Z560,Z5186,Z560,Z560⟩,⟨(R u29 Z1508 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2424 109),Z3637⟩,⟨⟨Z907,(R (R (R Z5387 u60 60) u102 102) u124 124),Z907,Z907⟩,⟨(R u103 Z1797 103),(R (R Z6734 u4 4) u7 7),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2605 113),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4544 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1195 u88 88),(R (R Z5640 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2171,(R (R Z7199 u16 16) u80 80),Z2171,Z2171⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u65 Z447 65),(R Z5003 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1406 91),(R (R (R Z6044 u6 6) u16 16) u80 80),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u45 Z2299 45),Z7556,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z605,Z5230,Z605,Z605⟩,⟨(R u93 Z1581 93),Z6416,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2508 113),Z3733⟩,⟨⟨Z959,Z5430,Z959,Z959⟩,⟨(R u40 Z1835 40),(R Z6793 u4 4),(R u40 Z1835 40),(R u40 Z1835 40)⟩,Z2666,Z4172⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4659,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5751 u60 60) u124 124),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2198,(R (R Z7305 u16 16) u80 80),Z2198,Z2198⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z498,(R (R Z5055 u60 60) u124 124),Z498,Z498⟩,⟨(R u91 Z1444 91),(R Z6132 u7 7),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2326 109),Z7785,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3434⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5307 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1655 u80 80),Z6548,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2524 49),Z3797⟩,⟨⟨(R u24 Z1002 24),Z5472,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1870 u104 104),(R Z6849 u4 4),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u62 Z2743 62),Z4250⟩⟩,⟨⟨⟨Z187,(R (R Z4700 u60 60) u124 124),Z187,Z187⟩,⟨Z1322,(R (R (R Z5811 u60 60) u102 102) u124 124),Z1322,Z1322⟩,⟨Z2239,(R (R Z7437 u16 16) u80 80),Z2239,Z2239⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z530,Z5122,Z530,Z530⟩,⟨(R u93 Z1488 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2382,Z3496⟩,⟨⟨(R Z771 u80 80),(R (R Z5337 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1734,Z6656,Z1734,Z1734⟩,(R u113 Z2556 113),Z3876⟩,⟨⟨Z1039,(R (R Z5518 u60 60) u124 124),Z1039,Z1039⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R (R Z6936 u6 6) u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u103 Z2816 103),Z4331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4459 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1143 u88 88),(R (R Z5585 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2136,(R (R (R Z7038 u7 7) u16 16) u80 80),Z2136,Z2136⟩,(R u24 Z2847 24)⟩,⟨⟨Z340,Z4939,Z340,Z340⟩,⟨Z1357,(R Z5992 u4 4),Z1357,Z1357⟩,⟨Z2273,(R (R Z7475 u16 16) u80 80),Z2273,Z2273⟩,Z3272⟩,⟨⟨Z575,Z5194,Z575,Z575⟩,⟨(R u93 Z1528 93),Z6352,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2473,Z3644⟩,⟨⟨Z923,Z5407,Z923,Z923⟩,⟨(R u103 Z1809 103),(R (R (R Z6764 u4 4) u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2615 113),Z4124⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4576,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1199 u88 88),(R (R Z5714 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2177,Z7224,Z2177,Z2177⟩,(R u49 Z2895 49)⟩,⟨⟨Z471,Z5014,Z471,Z471⟩,⟨(R u91 Z1410 91),(R Z6064 u6 6),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2313 109),Z7622,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3318⟩,⟨⟨(R Z612 u80 80),Z5243,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6436,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R u113 Z2512 113),Z3756⟩,⟨⟨(R u91 Z970 91),Z5439,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1852,(R Z6800 u4 4),Z1852,Z1852⟩,(R Z2675 u124 124),(R (R Z4179 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4664 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5768,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2212,Z7364,Z2212,Z2212⟩,Z2999⟩,⟨⟨Z503,Z5075,Z503,Z503⟩,⟨Z1451,(R Z6160 u7 7),Z1451,Z1451⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7841,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3455⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z5314,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6564,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2528 49),Z3823⟩,⟨⟨Z1018,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1018,Z1018⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6866 u4 4),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u62 Z2754 62),Z4296⟩⟩,⟨⟨⟨Z191,(R (R Z4711 u60 60) u124 124),Z191,Z191⟩,⟨Z1330,(R (R Z5847 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2243,(R (R Z7443 u16 16) u80 80),Z2243,Z2243⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z542,Z5143,Z542,Z542⟩,⟨(R u93 Z1493 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2394 45),Z3566⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5349 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1753,Z6676,Z1753,Z1753⟩,Z2575,Z3881⟩,⟨⟨(R u93 Z1076 93),Z5537,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z2042 40),(R (R (R Z6941 u6 6) u16 16) u80 80),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u103 Z2821 103),Z4355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4527,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1147 u88 88),(R (R Z5605 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2156,(R (R (R Z7079 u7 7) u16 16) u80 80),Z2156,Z2156⟩,(R u40 (R u24 Z2856 24) 40)⟩,⟨⟨(R u103 Z344 103),Z4962,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u91 Z1391 91),(R Z6012 u4 4),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2281,(R (R Z7481 u16 16) u80 80),Z2281,Z2281⟩,(R u62 Z3280 62)⟩,⟨⟨(R Z588 u16 16),Z5208,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1534 93),Z6380,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R Z2485 u80 80) u104 104),Z3710⟩,⟨⟨Z929,(R (R Z5412 u60 60) u124 124),Z929,Z929⟩,⟨Z1820,(R (R (R Z6783 u4 4) u16 16) u80 80),Z1820,Z1820⟩,(R Z2649 u60 60),Z4140⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4595 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z5735 u60 60) u124 124),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2183,Z7284,Z2183,Z2183⟩,(R u113 Z2934 113)⟩,⟨⟨Z483,(R (R (R Z5026 u60 60) u102 102) u124 124),Z483,Z483⟩,⟨Z1424,(R Z6080 u6 6),Z1424,Z1424⟩,⟨(R u109 Z2317 109),Z7716,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3333⟩,⟨⟨(R Z616 u80 80),Z5267,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1595 93),Z6508,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2516 113),Z3763⟩,⟨⟨Z989,Z5460,Z989,Z989⟩,⟨Z1859,(R Z6811 u4 4),Z1859,Z1859⟩,(R Z2680 u124 124),(R Z4219 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4682 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z5787 u60 60) u124 124),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2220,(R (R Z7400 u16 16) u80 80),Z2220,Z2220⟩,Z3037⟩,⟨⟨Z507,(R (R Z5085 u60 60) u124 124),Z507,Z507⟩,⟨(R u29 Z1468 29),Z6216,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2336 45),Z3462⟩,⟨⟨(R Z719 u80 80),Z5321,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6584,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2532 49),Z3854⟩,⟨⟨Z1025,(R (R Z5496 u60 60) u124 124),Z1025,Z1025⟩,⟨(R u40 Z1936 40),(R (R (R Z6902 u6 6) u16 16) u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R (R Z2781 u102 102) u126 126),(R (R Z4303 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4727 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1344,(R (R Z5861 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2249,(R (R Z7450 u16 16) u80 80),Z2249,Z2249⟩,(R Z3237 u61 61)⟩,⟨⟨(R u91 Z546 91),(R Z5158 u102 102),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1498 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3613⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5370 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1762,Z6706,Z1762,Z1762⟩,(R u49 Z2579 49),Z3886⟩,⟨⟨Z1091,Z5544,Z1091,Z1091⟩,⟨(R u40 (R u8 Z2046 8) 40),(R (R (R Z6945 u6 6) u16 16) u80 80),(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,Z2828,Z4367⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4411 u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1128,(R (R Z5569 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u45 Z2084 45),(R Z6994 u6 6),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u103 Z2833 103)⟩,⟨⟨Z290,Z4917,Z290,Z290⟩,⟨Z1349,(R (R Z5956 u4 4) u6 6),Z1349,Z1349⟩,⟨Z2260,(R (R Z7458 u16 16) u80 80),Z2260,Z2260⟩,Z3260⟩,⟨⟨(R u91 Z555 91),(R (R Z5180 u60 60) u124 124),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6336 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u109 Z2421 109),Z3620⟩,⟨⟨Z894,(R (R Z5379 u60 60) u124 124),Z894,Z894⟩,⟨(R Z1788 u39 39),(R (R Z6724 u4 4) u6 6),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2602 113),Z4094⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4539,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1187,Z5633,Z1187,Z1187⟩,⟨Z2164,(R (R Z7192 u16 16) u80 80),Z2164,Z2164⟩,Z2871⟩,⟨⟨Z429,(R Z4982 u102 102),Z429,Z429⟩,⟨(R u91 Z1402 91),(R Z6036 u6 6),(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R Z2292 u124 124),Z7495,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3310⟩,⟨⟨Z599,(R (R Z5219 u60 60) u124 124),Z599,Z599⟩,⟨(R u29 Z1568 29),Z6400,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2505 49),Z3724⟩,⟨⟨Z934,Z5426,Z934,Z934⟩,⟨(R u40 Z1829 40),(R (R (R Z6790 u4 4) u16 16) u80 80),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R Z2654 u60 60),Z4162⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4619 u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5746,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2188,(R (R Z7300 u16 16) u80 80),Z2188,Z2188⟩,Z2982⟩,⟨⟨Z495,(R (R Z5044 u60 60) u124 124),Z495,Z495⟩,⟨(R u91 Z1440 91),(R (R (R Z6112 u7 7) u16 16) u80 80),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2322 109),Z7753,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3422⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5302,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1645,Z6532,Z1645,Z1645⟩,(R u113 Z2521 113),Z3773⟩,⟨⟨(R u24 Z996 24),Z5468,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1867 u104 104),(R Z6841 u4 4),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2731,Z4240⟩⟩,⟨⟨⟨Z181,Z4696,Z181,Z181⟩,⟨Z1307,(R (R (R Z5804 u60 60) u102 102) u124 124),Z1307,Z1307⟩,⟨Z2236,(R (R Z7417 u16 16) u80 80),Z2236,Z2236⟩,(R Z3046 u124 124)⟩,⟨⟨Z512,(R (R Z5112 u60 60) u124 124),Z512,Z512⟩,⟨(R u93 Z1485 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2359 109),Z3489⟩,⟨⟨(R (R Z746 u7 7) u16 16),Z5330,(R (R Z746 u7 7) u16 16),(R (R Z746 u7 7) u16 16)⟩,⟨Z1729,Z6640,Z1729,Z1729⟩,(R u113 Z2553 113),Z3873⟩,⟨⟨(R Z1036 u88 88),(R (R Z5503 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z2022 103),(R (R (R Z6932 u6 6) u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2787,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4442,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,(R (R Z5578 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u109 Z2121 109),(R Z7016 u6 6),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u40 Z2843 40)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4928 u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1354,(R Z5976 u4 4),Z1354,Z1354⟩,⟨Z2269,(R (R Z7471 u16 16) u80 80),Z2269,Z2269⟩,(R u62 Z3266 62)⟩,⟨⟨Z565,(R (R Z5187 u60 60) u124 124),Z565,Z565⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z6344 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,Z2435,Z3639⟩,⟨⟨Z920,(R Z5389 u102 102),Z920,Z920⟩,⟨(R u103 Z1798 103),(R (R Z6735 u4 4) u7 7),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2612 113),(R (R Z4112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4550,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1196 u88 88),(R (R Z5644 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2174,(R (R Z7200 u16 16) u80 80),Z2174,Z2174⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z455,Z5005,Z455,Z455⟩,⟨(R u91 Z1407 91),(R Z6048 u6 6),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u45 Z2302 45),Z7582,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3314 u126 126)⟩,⟨⟨Z606,(R (R Z5232 u60 60) u124 124),Z606,Z606⟩,⟨(R u93 Z1582 93),Z6424,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2509 113),Z3735⟩,⟨⟨(R Z960 u27 27),Z5433,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1846,(R Z6795 u4 4),Z1846,Z1846⟩,Z2667,Z4175⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4660,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1216 24),(R Z5754 u102 102),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2199,Z7344,Z2199,Z2199⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z499,Z5060,Z499,Z499⟩,⟨(R u91 Z1445 91),(R Z6144 u7 7),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2328 109),Z7821,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3451⟩,⟨⟨Z671,Z5309,Z671,Z671⟩,⟨(R (R Z1656 u80 80) u88 88),Z6552,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u49 Z2525 49),Z3799⟩,⟨⟨Z1004,(R Z5474 u102 102),Z1004,Z1004⟩,⟨Z1871,(R Z6850 u4 4),Z1871,Z1871⟩,(R u62 Z2748 62),Z4254⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4706,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1323,(R (R (R Z5815 u60 60) u102 102) u124 124),Z1323,Z1323⟩,⟨Z2240,(R (R Z7438 u16 16) u80 80),Z2240,Z2240⟩,(R u62 Z3169 62)⟩,⟨⟨(R Z536 u27 27),(R (R Z5124 u60 60) u124 124),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1489 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2383 45),Z3498⟩,⟨⟨(R Z773 u80 80),Z5342,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1735,Z6660,Z1735,Z1735⟩,(R u113 Z2557 113),Z3878⟩,⟨⟨(R Z1040 u88 88),Z5532,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z6937 u6 6) u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2817,(R Z4334 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4460 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1144 u88 88),(R Z5599 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2150,(R (R (R Z7069 u7 7) u16 16) u80 80),Z2150,Z2150⟩,(R u40 (R u24 Z2850 24) 40)⟩,⟨⟨(R u103 Z341 103),(R (R Z4949 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1358,(R Z5996 u4 4),Z1358,Z1358⟩,⟨Z2275,(R (R Z7476 u16 16) u80 80),Z2275,Z2275⟩,Z3274⟩,⟨⟨Z581,Z5197,Z581,Z581⟩,⟨(R u93 Z1529 93),Z6360,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R Z2482 u104 104),Z3649⟩,⟨⟨Z924,Z5408,Z924,Z924⟩,⟨Z1815,(R (R (R Z6779 u4 4) u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2616 113),Z4135⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4579 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1200,(R Z5718 u102 102),Z1200,Z1200⟩,⟨Z2178,Z7254,Z2178,Z2178⟩,(R u113 Z2921 113)⟩,⟨⟨Z472,(R (R Z5018 u60 60) u124 124),Z472,Z472⟩,⟨(R u91 Z1411 91),(R Z6068 u6 6),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2314 109),Z7690,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3325⟩,⟨⟨(R Z613 u80 80),(R (R Z5244 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z6440,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,(R u113 Z2513 113),Z3758⟩,⟨⟨(R u91 Z979 91),(R (R Z5440 u60 60) u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1853,(R Z6801 u4 4),Z1853,Z1853⟩,(R Z2676 u124 124),(R (R Z4180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4670,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R (R Z5776 u60 60) u124 124),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2213,Z7377,Z2213,Z2213⟩,Z3011⟩,⟨⟨Z504,Z5081,Z504,Z504⟩,⟨Z1453,Z6180,Z1453,Z1453⟩,⟨(R u45 Z2333 45),Z7847,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3456⟩,⟨⟨Z714,Z5316,Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6568,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2529 49),Z3825⟩,⟨⟨Z1019,Z5490,Z1019,Z1019⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6869 u4 4),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2757,Z4298⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4712 u60 60) u124 124),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1335,(R (R Z5851 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2244,(R (R Z7444 u16 16) u80 80),Z2244,Z2244⟩,Z3211⟩,⟨⟨Z543,(R (R Z5145 u60 60) u124 124),Z543,Z543⟩,⟨(R u93 Z1495 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 Z2395 45),Z3581⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5363,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1759 u102 102),Z6680,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u49 Z2576 49),Z3882⟩,⟨⟨(R u93 Z1077 93),Z5538,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 (R u8 Z2043 8) 40),(R (R (R Z6942 u6 6) u16 16) u80 80),(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,Z2822,(R (R Z4357 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4531,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,(R (R Z5614 u60 60) u124 124),Z1148,Z1148⟩,⟨Z2157,(R (R (R Z7080 u7 7) u16 16) u80 80),Z2157,Z2157⟩,(R u40 (R u24 Z2859 24) 40)⟩,⟨⟨(R u103 Z345 103),(R (R Z4963 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u91 Z1394 91),(R Z6016 u4 4),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2283,(R (R Z7484 u16 16) u80 80),Z2283,Z2283⟩,Z3284⟩,⟨⟨(R (R Z590 u4 4) u16 16),Z5211,(R (R Z590 u4 4) u16 16),(R (R Z590 u4 4) u16 16)⟩,⟨Z1553,Z6384,Z1553,Z1553⟩,(R (R Z2486 u80 80) u104 104),Z3715⟩,⟨⟨Z930,(R (R Z5416 u60 60) u124 124),Z930,Z930⟩,⟨Z1821,(R (R (R Z6784 u4 4) u16 16) u80 80),Z1821,Z1821⟩,(R Z2650 u60 60),Z4147⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4599 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1205 24),Z5737,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2184,Z7291,Z2184,Z2184⟩,Z2946⟩,⟨⟨Z486,Z5036,Z486,Z486⟩,⟨Z1425,(R Z6084 u6 6),Z1425,Z1425⟩,⟨(R u109 Z2318 109),Z7740,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3337⟩,⟨⟨(R Z617 u80 80),(R (R Z5274 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1606,Z6512,Z1606,Z1606⟩,(R u113 Z2517 113),Z3764⟩,⟨⟨(R u24 Z990 24),(R (R Z5461 u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1860,(R Z6812 u4 4),Z1860,Z1860⟩,(R u49 Z2682 49),Z4226⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4683 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R Z5798 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2223,(R (R Z7405 u16 16) u80 80),Z2223,Z2223⟩,(R u91 Z3038 91)⟩,⟨⟨Z508,Z5087,Z508,Z508⟩,⟨(R u29 Z1473 29),Z6220,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u62 (R u45 Z2337 45) 62),Z3463⟩,⟨⟨(R Z720 u80 80),Z5322,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6588,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2549 113),Z3856⟩,⟨⟨Z1029,Z5498,Z1029,Z1029⟩,⟨(R u103 Z2015 103),(R Z6907 u6 6),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R Z2782 u126 126),(R (R Z4304 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4728 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1345,(R (R Z5863 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2251,(R (R Z7451 u16 16) u80 80),Z2251,Z2251⟩,Z3242⟩,⟨⟨Z547,(R Z5161 u102 102),Z547,Z547⟩,⟨(R u93 Z1499 93),(R (R Z6324 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2411 109),Z3614⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5373 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1763 u102 102),Z6708,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u49 Z2586 49),Z4050⟩,⟨⟨Z1095,(R (R Z5548 u60 60) u124 124),Z1095,Z1095⟩,⟨(R u40 (R u8 Z2048 8) 40),(R Z6952 u6 6),(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,(R u103 Z2829 103),Z4378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4419,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1131,Z5571,Z1131,Z1131⟩,⟨(R u109 Z2110 109),(R Z6995 u6 6),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2835⟩,⟨⟨(R Z294 u72 72),(R (R Z4918 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1350,(R (R Z5960 u4 4) u7 7),Z1350,Z1350⟩,⟨(R Z2263 u60 60),(R (R Z7459 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3261⟩,⟨⟨(R u91 Z557 91),Z5183,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1506 29),(R (R Z6338 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 (R u103 Z2422 103) 109),Z3632⟩,⟨⟨Z905,(R Z5385 u102 102),Z905,Z905⟩,⟨Z1789,(R (R Z6731 u4 4) u7 7),Z1789,Z1789⟩,(R u113 Z2603 113),Z4108⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4542 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1192,(R (R Z5635 u60 60) u124 124),Z1192,Z1192⟩,⟨Z2165,(R (R Z7195 u16 16) u80 80),Z2165,Z2165⟩,Z2877⟩,⟨⟨(R u65 Z434 65),Z4986,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1403 91),(R Z6040 u6 6),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R Z2293 u124 124),Z7500,(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z600,Z5221,Z600,Z600⟩,⟨(R u29 Z1569 29),Z6408,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2506 113),Z3725⟩,⟨⟨Z936,Z5427,Z936,Z936⟩,⟨(R u40 Z1830 40),(R (R (R Z6791 u4 4) u16 16) u80 80),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2660,Z4164⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4651,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1212 24),(R (R Z5747 u60 60) u124 124),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2189,(R (R Z7301 u16 16) u80 80),Z2189,Z2189⟩,Z2992⟩,⟨⟨Z496,(R (R Z5048 u60 60) u124 124),Z496,Z496⟩,⟨(R u91 Z1441 91),(R Z6120 u7 7),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2323 109),Z7776,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3432⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5304 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6536,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2522,Z3793⟩,⟨⟨Z998,Z5469,Z998,Z998⟩,⟨Z1868,(R Z6842 u4 4),Z1868,Z1868⟩,Z2734,(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨Z182,(R (R Z4698 u60 60) u124 124),Z182,Z182⟩,⟨Z1311,(R (R (R Z5808 u60 60) u102 102) u124 124),Z1311,Z1311⟩,⟨Z2237,(R (R Z7421 u16 16) u80 80),Z2237,Z2237⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z519,Z5116,Z519,Z519⟩,⟨(R u93 Z1486 93),Z6256,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2362 109),Z3493⟩,⟨⟨(R Z747 u16 16),Z5335,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1730,Z6644,Z1730,Z1730⟩,(R u113 Z2554 113),Z3874⟩,⟨⟨(R Z1037 u88 88),(R (R Z5507 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R (R Z6933 u6 6) u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2796,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4444,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1141,Z5580,Z1141,Z1141⟩,⟨(R u109 Z2122 109),(R Z7017 u6 6),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u24 Z2844 24)⟩,⟨⟨(R Z298 u102 102),(R (R Z4934 u60 60) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1355,(R Z5980 u4 4),Z1355,Z1355⟩,⟨Z2270,(R (R Z7472 u16 16) u80 80),Z2270,Z2270⟩,(R u62 Z3267 62)⟩,⟨⟨Z568,(R (R Z5191 u60 60) u124 124),Z568,Z568⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6346 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R Z2458 u16 16),Z3641⟩,⟨⟨Z921,(R (R Z5400 u60 60) u124 124),Z921,Z921⟩,⟨Z1799,(R (R (R Z6749 u4 4) u16 16) u80 80),Z1799,Z1799⟩,(R u113 Z2613 113),Z4118⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4551,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1197 u88 88),(R (R Z5647 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2175,(R (R Z7201 u16 16) u80 80),Z2175,Z2175⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z459,Z5008,Z459,Z459⟩,⟨(R u91 Z1408 91),(R Z6052 u6 6),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u45 Z2306 45),Z7590,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3315 u124 124)⟩,⟨⟨Z607,Z5236,Z607,Z607⟩,⟨(R u93 Z1583 93),Z6428,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2510 113),Z3737⟩,⟨⟨(R u91 Z967 91),(R Z5434 u102 102),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1847,(R Z6796 u4 4),Z1847,Z1847⟩,Z2670,Z4176⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4662 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R Z5757 u102 102),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2209,Z7346,Z2209,Z2209⟩,(R Z2997 u126 126)⟩,⟨⟨Z501,(R (R Z5070 u60 60) u124 124),Z501,Z501⟩,⟨(R u91 Z1447 91),(R Z6148 u7 7),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨Z2329,Z7831,Z2329,Z2329⟩,Z3452⟩,⟨⟨(R (R Z693 u6 6) u16 16),(R (R Z5311 u60 60) u124 124),(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6556,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u49 Z2526 49),Z3811⟩,⟨⟨(R u24 Z1007 24),(R Z5475 u102 102),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u45 Z1879 45),(R Z6853 u4 4),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u62 Z2749 62),Z4276⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4708,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1327,(R (R Z5840 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2241,(R (R Z7441 u16 16) u80 80),Z2241,Z2241⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨Z539,(R Z5139 u102 102),Z539,Z539⟩,⟨(R u93 Z1490 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2385 45),Z3506⟩,⟨⟨(R Z774 u80 80),Z5345,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1736,Z6664,Z1736,Z1736⟩,(R u113 Z2558 113),Z3879⟩,⟨⟨(R Z1041 u88 88),(R Z5533 u102 102),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R (R Z6939 u6 6) u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u103 Z2819 103),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4467,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1145 u88 88),Z5601,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2151,(R (R (R Z7075 u7 7) u16 16) u80 80),Z2151,Z2151⟩,(R u40 Z2852 40)⟩,⟨⟨(R u103 Z342 103),Z4955,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1359,(R Z6004 u4 4),Z1359,Z1359⟩,⟨Z2277,(R (R Z7477 u16 16) u80 80),Z2277,Z2277⟩,(R u62 Z3278 62)⟩,⟨⟨(R (R Z586 u4 4) u16 16),Z5203,(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨(R u93 Z1531 93),Z6364,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R Z2483 u80 80) u104 104),Z3651⟩,⟨⟨Z926,(R (R Z5409 u60 60) u124 124),Z926,Z926⟩,⟨Z1818,(R (R (R Z6780 u4 4) u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2617 113),Z4138⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4580 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1202 24),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2180,Z7262,Z2180,Z2180⟩,(R u113 Z2927 113)⟩,⟨⟨Z475,(R Z5023 u102 102),Z475,Z475⟩,⟨(R u91 Z1412 91),(R Z6074 u6 6),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2315 109),Z7698,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3328⟩,⟨⟨(R Z614 u80 80),Z5263,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1593 93),Z6448,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2514 113),Z3759⟩,⟨⟨(R u91 Z980 91),(R Z5455 u102 102),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1854,(R Z6807 u4 4),Z1854,Z1854⟩,(R Z2678 u124 124),Z4187⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4671,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,(R (R Z5780 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2217,Z7386,Z2217,Z2217⟩,Z3016⟩,⟨⟨Z505,Z5083,Z505,Z505⟩,⟨Z1456,Z6184,Z1456,Z1456⟩,(R u45 Z2334 45),Z3458⟩,⟨⟨Z715,Z5317,Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6576,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2530 49),Z3830⟩,⟨⟨Z1023,(R (R Z5491 u60 60) u124 124),Z1023,Z1023⟩,⟨(R u40 Z1925 40),(R Z6871 u4 4),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2764,(R (R Z4301 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4719,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1336,(R (R Z5854 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2246,(R (R Z7446 u16 16) u80 80),Z2246,Z2246⟩,(R Z3234 u61 61)⟩,⟨⟨(R u91 Z544 91),Z5147,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1496 93),(R (R Z6313 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2398 45),Z3589⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5368,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1760 u102 102),Z6692,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u49 Z2577 49),Z3883⟩,⟨⟨(R u93 Z1082 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z2044 40),(R (R (R Z6943 u6 6) u16 16) u80 80),(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u103 Z2823 103),(R (R Z4358 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4534,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1152 24),(R Z5618 u102 102),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2158,(R (R (R Z7081 u7 7) u16 16) u80 80),Z2158,Z2158⟩,(R u40 (R u24 Z2860 24) 40)⟩,⟨⟨(R u103 Z346 103),Z4968,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u91 Z1395 91),(R Z6020 u4 4),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2286,(R (R Z7486 u16 16) u80 80),Z2286,Z2286⟩,Z3298⟩,⟨⟨(R (R Z591 u4 4) u16 16),Z5212,(R (R Z591 u4 4) u16 16),(R (R Z591 u4 4) u16 16)⟩,⟨(R u29 Z1556 29),Z6388,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2487 u80 80) u104 104),Z3716⟩,⟨⟨Z931,Z5420,Z931,Z931⟩,⟨(R u40 Z1823 40),(R (R (R Z6786 u4 4) u16 16) u80 80),(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2651,Z4152⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4610 u60 60) u102 102) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5740 u60 60) u124 124),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2185,(R (R Z7296 u16 16) u80 80),Z2185,Z2185⟩,(R u62 Z2952 62)⟩,⟨⟨Z488,Z5037,Z488,Z488⟩,⟨Z1427,(R Z6088 u6 6),Z1427,Z1427⟩,⟨(R u109 Z2319 109),Z7748,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3339⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u24 Z1624 24),Z6516,(R u24 Z1624 24),(R u24 Z1624 24)⟩,(R u113 Z2518 113),Z3767⟩,⟨⟨Z991,Z5463,Z991,Z991⟩,⟨Z1864,(R Z6833 u4 4),Z1864,Z1864⟩,(R u113 Z2708 113),Z4227⟩⟩,⟨⟨⟨Z175,(R (R Z4684 u60 60) u124 124),Z175,Z175⟩,⟨(R u93 Z1287 93),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2224,(R (R Z7408 u16 16) u80 80),Z2224,Z2224⟩,Z3042⟩,⟨⟨Z509,(R Z5093 u102 102),Z509,Z509⟩,⟨(R u29 Z1477 29),Z6224,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2338 45),Z3465⟩,⟨⟨(R Z721 u80 80),Z5323,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6600,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2550 113),Z3861⟩,⟨⟨Z1030,Z5499,Z1030,Z1030⟩,⟨(R u103 Z2016 103),(R Z6910 u6 6),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R Z2784 u102 102) u126 126),Z4310⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4910,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1346,Z5865,Z1346,Z1346⟩,⟨Z2253,(R (R Z7452 u16 16) u80 80),Z2253,Z2253⟩,Z3244⟩,⟨⟨(R u91 Z548 91),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1500,(R (R Z6328 u16 16) u80 80),Z1500,Z1500⟩,(R u109 Z2412 109),Z3615⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5375,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,Z6712,Z1765,Z1765⟩,(R u49 Z2588 49),Z4051⟩,⟨⟨(R u24 Z1108 24),(R Z5552 u102 102),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u40 (R u8 Z2049 8) 40),(R Z6954 u6 6),(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,(R u103 Z2830 103),Z4380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26115 ok26115)
