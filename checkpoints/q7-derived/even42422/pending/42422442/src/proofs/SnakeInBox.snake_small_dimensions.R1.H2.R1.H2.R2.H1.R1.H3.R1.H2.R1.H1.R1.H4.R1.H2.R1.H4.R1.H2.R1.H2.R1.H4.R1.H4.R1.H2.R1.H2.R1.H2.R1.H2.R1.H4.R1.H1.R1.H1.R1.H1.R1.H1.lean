import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s28918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 828752495148040224) (lf 57349)) (node (lf 86441664234464075638292494) (lf 900825489529700416) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4228309023) (lf 7527172387765978988572) (lf 4228309023) (lf 4228309023)) (node (lf 6510288977) (lf 882790748511567884) (lf 6510288977) (lf 6510288977))) (node (node (lf 92918464454789) (lf 11275624592) (lf 1098986069003108400) (lf 92918464454789)) (node (lf 101716168319113) (lf 138551552360572) (lf 101716168319113) (lf 101716168319113)) (node (lf 127556839309448) (lf 864790095776448564) (lf 127556839309448) (lf 127556839309448)) (node (lf 15638012073) (lf 1107986671658254392) (lf 15638012073) (lf 15638012073))) (node (node (lf 9731948680) (lf 774708756574732316) (lf 9731948680) (lf 9731948680)) (node (lf 12282405043) (lf 1135012668878323776) (lf 12282405043) (lf 12282405043)) (node (lf 134705007239381) (lf 819750798149206062) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135041812513849524) (lf 130851011411976) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7895918115861830975622) (lf 123156577386563) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543129) (lf 7379562404179991855128) (lf 4362543129) (lf 4362543129)) (node (lf 778333) (lf 1008906380545622070) (lf 778333) (lf 778333)) (node (lf 3326217) (lf 1044916484389994516) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3408215) (lf 12348489760) (lf 1335443)) (node (lf 53328528777241) (lf 1135012670153392192) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362477601) (lf 1134992876461064220) (lf 4362477601) (lf 4362477601)) (node (lf 1925351) (lf 882790749048438804) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 116561319952468) (lf 8560172056890246201400) (lf 13624254603)) (node (lf 15772016811) (lf 864776900026302492) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947140) (lf 1135012670488936512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484325) (lf 15838961772) (lf 16980484325) (lf 16980484325))) (node (node (lf 83418980840614172431630340) (lf 963859940924637212) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337380) (lf 117657408880726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713788950) (lf 7527091336166825705524) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974965) (lf 1044912086343483404) (lf 974965) (lf 974965))) (node (node (lf 31338296188937) (lf 1008900885470511148) (lf 31338296188937) (lf 31338296188937)) (node (lf 864792845361676440) (lf 9298113859841822457880) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810587) (lf 8265105220901695832128) (lf 1810587) (lf 1810587)) (node (lf 3359007) (lf 9002839851673342902292) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 16509747232) (lf 13221568645)) (node (lf 99517413531813) (lf 963882483530252364) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734143692805) (lf 8264961087021922041886) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693605) (lf 107762541953056) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293082253) (lf 92369916723224) (lf 13153992772) (lf 95118293082253)) (node (lf 130303739125901) (lf 105564391735360) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097415308) (lf 138549740421244) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1958063) (lf 81372987424776) (lf 1958063) (lf 1958063))) (node (node (lf 6641530511650192507012) (lf 810734798842003486) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857884217955877012) (lf 7084261376612771282968) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401685) (lf 9298077846437966217268) (lf 5973401685) (lf 5973401685)) (node (lf 2056435) (lf 118756651761676) (lf 2056435) (lf 2056435))) (node (node (lf 119307280490633) (lf 864790095440904244) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466539) (lf 711654511487467548) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 1135017065716875336) (lf 6241820749) (lf 6241820749)) (node (lf 3359023) (lf 9076897043945958047764) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 9003083054849314373668) (lf 11208302727)) (node (lf 96218610196615) (lf 116556688949315) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874309) (lf 918821193858514974) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 1130537658029604902) (lf 7986815079) (lf 7986815079))) (node (node (lf 96216999387275) (lf 963853888912908312) (lf 135254426697816) (lf 96216999387275)) (node (lf 131403384971407) (lf 95667176325166) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309199059) (lf 900814491930394668) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 91268592222216) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834835) (lf 1008913529518686238) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 9297933715856727310360) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973286937) (lf 9298023804341949300790) (lf 5973286937) (lf 5973286937)) (node (lf 1040449) (lf 1107963581577953294) (lf 1040449) (lf 1040449))) (node (node (lf 85835946946058649289785356) (lf 864791194952532022) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559221) (lf 7527082315773431414812) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 1008923972731666518) (lf 1826911) (lf 1826911)) (node (lf 3227961) (lf 1098960780235505686) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 828753594659684384) (lf 1106053)) (node (lf 855771350710796430) (lf 918839882200670272) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 9298059818845317169180) (lf 8523341855) (lf 8523341855)) (node (lf 123709958095064) (lf 85221547048972) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 110511187435657) (lf 107213927612460) (lf 15570108464) (lf 110511187435657)) (node (lf 828755251310133384) (lf 810731505474502680) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7181279307) (lf 1135006073419169844) (lf 7181279307) (lf 7181279307)) (node (lf 15906726091) (lf 16845930564) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 819744752848519196) (lf 10134659219) (lf 10134659219)) (node (lf 16308953267) (lf 1008916277358231624) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771093) (lf 864786794422992942) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523800691) (lf 9003074032256896827400) (lf 8523800691) (lf 8523800691))) (node (node (lf 7896026205551422750854) (lf 11275624574) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974297) (lf 8265006119719660945432) (lf 101717107974297) (lf 101717107974297)) (node (lf 761883) (lf 8265042170506912530496) (lf 761883) (lf 761883)) (node (lf 3162391) (lf 8707601874500905631764) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3539287) (lf 1062950674377408544) (lf 872488965)) (node (lf 303139) (lf 105561572532288) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 1008898686111711262) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 82471626735638) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 138549405024380) (lf 12348686392) (lf 1155085)) (node (lf 26941055131661) (lf 1008892088102420508) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939107644646129676) (lf 1008916278968844360) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484269) (lf 16375832692) (lf 16980484269) (lf 16980484269))) (node (node (lf 117108257235091) (lf 1008913529384468508) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573477) (lf 5829873772398985314328) (lf 134702322573477) (lf 134702322573477)) (node (lf 122610110881943) (lf 7527136372163099492404) (lf 122610110881943) (lf 122610110881943)) (node (lf 974953) (lf 8560036924712169029644) (lf 974953) (lf 974953))) (node (node (lf 84628054144109948558278664) (lf 94568939765804) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 417835) (lf 963853891597418520) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 1008911878103760960) (lf 1826971) (lf 1826971)) (node (lf 3522847) (lf 9932767252) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 1044953867785797664) (lf 11074183301)) (node (lf 99517413499013) (lf 112161125810252) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 7527136360068471586846) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 2056224) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552966797) (lf 810731500307120152) (lf 134153572876356) (lf 112711552966797)) (node (lf 1062952877763674276) (lf 11275468926) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783528078) (lf 7822230229749414133804) (lf 130856783528078) (lf 130856783528078)) (node (lf 15973843176) (lf 82472499068936) (lf 15973843176) (lf 15973843176))) (node (node (lf 7822230220957683957892) (lf 864777994370547742) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424767508519) (lf 8264852997332330070040) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348761) (lf 954862085505450036) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852565098911132447113276) (lf 135249326424076) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 972861642219094152) (lf 918833290969448500) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056363) (lf 900812294920405020) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 954875279644983372) (lf 6241755165) (lf 6241755165)) (node (lf 3309875) (lf 10066591766) (lf 3309875) (lf 3309875)))) (node (node (node (lf 747680011046158471) (lf 3359103) (lf 101166210285606) (lf 747680011046158471)) (node (lf 100617059360903) (lf 1135024764781297750) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 8265105202209998159902) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 2056240) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956871) (lf 1008913529116033048) (lf 135255768875116) (lf 9731956871)) (node (lf 1071952929991475342) (lf 954862086713409588) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1744981) (lf 8265096202707324796972) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 1098953083654111240) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171548823) (lf 86869874860062) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076626847213796245654) (lf 8264925054926368129048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 9298059833138968330294) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389402689) (lf 135249460641806) (lf 8389402689) (lf 8389402689))) (node (node (lf 85837127663780156267462668) (lf 918841538581725238) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 810733703289798684) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 85221278351368) (lf 8523604055) (lf 8523604055)) (node (lf 3506491) (lf 828744800177422358) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 107756703318048) (lf 1597573)) (node (lf 8191210140077751713934) (lf 954870336271843392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 9298077833243826683932) (lf 12819292335) (lf 12819292335)) (node (lf 15101296856) (lf 1098963530625744908) (lf 15101296856) (lf 15101296856))) (node (node (lf 7379382255801213173892) (lf 100065222352950) (lf 127550328799280) (lf 7379382255801213173892)) (node (lf 1044936279962468488) (lf 1008889889079164952) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13758980235) (lf 963870387090407478) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 1107993270875504708) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 878307490923020316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 1008918476381487180) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834406036) (lf 8265060175009817395246) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826975031351) (lf 8707529812508821061644) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 18143619768329) (lf 819749701120606252) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288703145) (lf 8265042148516679974936) (lf 106115288703145) (lf 106115288703145)) (node (lf 680011) (lf 7896125303430559924288) (lf 680011) (lf 680011)) (node (lf 3490073) (lf 9932505108) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 972885277557686304) (lf 2483134469)) (node (lf 1368227) (lf 1008916278633300040) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 8264925058224903012382) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 828744803063103510) (lf 1990819) (lf 1990819))) (node (node (lf 86321394720907) (lf 9664708675) (lf 134152767569976) (lf 86321394720907)) (node (lf 26941055082509) (lf 774706006990356510) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629957) (lf 1008918477992099916) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 127553751547984) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339658901) (lf 89620667678748) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025317) (lf 7379400274593406222360) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917878962176150) (lf 864790092957876276) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 958521) (lf 1098955282677366796) (lf 958521) (lf 958521))) (node (node (lf 84628054252200188107194376) (lf 819750800632234030) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548467) (lf 756691609286066204) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 918844283602698312) (lf 2056395) (lf 2056395)) (node (lf 3227941) (lf 972858889278717972) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 8560172045895129923620) (lf 1006706695)) (node (lf 8412490009117514285188) (lf 963886881576763476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747289221) (lf 7822320294045380313118) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 882795697320525860) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046286980976582794) (lf 878307490654584856) (lf 14496235600) (lf 7527046286980976582794)) (node (lf 1062952877763625100) (lf 900814493138354220) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 184723389907016) (lf 819749698637578284) (lf 184723389907016) (lf 184723389907016)) (node (lf 1933544) (lf 738665108095631368) (lf 1933544) (lf 1933544))) (node (node (lf 30238650343447) (lf 918821190502998046) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633159703) (lf 864783497632940056) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 9298167918430513791028) (lf 6510288981) (lf 6510288981)) (node (lf 1139548160517701820) (lf 9003074034455920082956) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 253979) (lf 963869282075697204) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 92369446748188) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 1008918475173527628) (lf 16980386013) (lf 16980386013)) (node (lf 3473717) (lf 6789140491931134230550) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1188989884648439812) (lf 3506559) (lf 9076897053841562697766) (lf 1188989884648439812)) (node (lf 8486322024707362447522) (lf 1135030262339436640) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745161) (lf 1134993975972691998) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 129752774836272) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671480971) (lf 89620399243288) (lf 1108013059601662032) (lf 10671480971)) (node (lf 167129056133164) (lf 864791193677463606) (lf 167129056133164) (lf 167129056133164)) (node (lf 102762089264516544363790356) (lf 1008900882987483180) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329169461) (lf 9002839845076273135624) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985488019) (lf 98967322124340) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558581) (lf 7379508360984463310872) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622493337) (lf 8265060179407863906358) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326211) (lf 738671705165398036) (lf 3326211) (lf 3326211))) (node (node (lf 990895282651873428) (lf 1008906378532012067) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091053) (lf 9297978754052024352796) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 16845438984) (lf 1843423) (lf 1843423)) (node (lf 3408193) (lf 127553416003606) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 130849266073632) (lf 1597575)) (node (lf 35736342749209) (lf 1008911880586788928) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 954848891365916700) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 738671711003901972) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793767399556) (lf 109964250185800) (lf 1108016358136594480) (lf 7379454317793767399556)) (node (lf 11745468587) (lf 92369446895644) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 918839888374759488) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 14496235547) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46731190542357) (lf 918841536836894748) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864357) (lf 1135023663994601556) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 9298167915131978907694) (lf 1761367) (lf 1761367)) (node (lf 135805928259766) (lf 828739301008474124) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 18143619751945) (lf 900827139401121836) (lf 18143619751945) (lf 18143619751945)) (node (lf 864792845495992488) (lf 9298077831044803428376) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827037) (lf 7896161332227578953792) (lf 1827037) (lf 1827037)) (node (lf 3440925) (lf 7231952420594004721684) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 14496235552) (lf 4630814725)) (node (lf 29140078338053) (lf 109964250038344) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663171) (lf 8264952079822667284510) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 90170355646496) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093899) (lf 878287699444989976) (lf 1098979471933440056) (lf 112710479093899)) (node (lf 90671650296583557193433100) (lf 1008893187614048286) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 990904631520952460) (lf 1135023665605214292) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1958123) (lf 1071984265065775208) (lf 1958123) (lf 1958123))) (node (node (lf 117110136316053) (lf 774708756708950046) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 702645113209454616) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951382) (lf 9298059832039456702516) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1024123) (lf 8707691942095406694412) (lf 1024123) (lf 1024123))) (node (node (lf 101715094462601) (lf 1008913530592428078) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 7526983236581629083676) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 9298122893429356281928) (lf 6510321749) (lf 6510321749)) (node (lf 3375405) (lf 9003056024455457079316) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 118758262374436) (lf 2617368583)) (node (lf 30239724199943) (lf 1135023665269669972) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670170696942895236) (lf 900806795349000222) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1098968479434702884) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750411) (lf 954852741401444376) (lf 16509747280) (lf 25840603750411)) (node (lf 61026184060943) (lf 1135001673762045996) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728595) (lf 864785694911365164) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1062924286098145288) (lf 16443662515) (lf 16443662515))) (node (node (lf 47830836371463) (lf 963857187447791646) (lf 47830836371463) (lf 47830836371463)) (node (lf 93696104703966975552176150) (lf 1134999475275661336) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973385241) (lf 7527136373262611120182) (lf 5973385241) (lf 5973385241)) (node (lf 1040509) (lf 9002686725987477143566) (lf 1040509) (lf 1040509))) (node (node (lf 1269899) (lf 1135006073083625524) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 774704906270769180) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 9298167936022699835476) (lf 14832803997) (lf 14832803997)) (node (lf 3408183) (lf 9002758787979561713686) (lf 3408183) (lf 3408183)))) (node (node (node (lf 92918464454791) (lf 89620667826204) (lf 1098979471933243440) (lf 92918464454791)) (node (lf 101716168335525) (lf 123153758814275) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595131529) (lf 94569275310124) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 12349300792) (lf 15638257865) (lf 15638257865))) (node (node (lf 79724190736521) (lf 711654507528044572) (lf 79724190736521) (lf 79724190736521)) (node (lf 3691421747) (lf 100065222836278) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400518164) (lf 9297969756748374245422) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664461493) (lf 9127460872) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118208171532423) (lf 112163273637964) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655833) (lf 7084369463003828371480) (lf 3825655833) (lf 3825655833)) (node (lf 1008925627905638552) (lf 954863185017077814) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3383707) (lf 882786895388737556) (lf 3383707) (lf 3383707))) (node (node (lf 18144022421519) (lf 1135007172595253302) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592303) (lf 7822284264148849655836) (lf 4362592303) (lf 4362592303)) (node (lf 1826975) (lf 738675560435449868) (lf 1826975) (lf 1826975)) (node (lf 3227973) (lf 9076770944255903072278) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3375437) (lf 11006148640) (lf 90119)) (node (lf 86441664369572614550798358) (lf 900825483422752832) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341879) (lf 7822320292945868685340) (lf 8523341879) (lf 8523341879)) (node (lf 6510288929) (lf 10403020812) (lf 6510288929) (lf 6510288929))) (node (node (lf 110510650499205) (lf 11275468867) (lf 1107993268392067120) (lf 110510650499205)) (node (lf 128105521160357) (lf 702645114417414168) (lf 128105521160357) (lf 128105521160357)) (node (lf 127557845983368) (lf 900818892795478068) (lf 127557845983368) (lf 127557845983368)) (node (lf 1049465172316979368) (lf 13153894427) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731932296) (lf 783715955829489692) (lf 9731932296) (lf 9731932296)) (node (lf 12148170899) (lf 105562780975168) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 7527136368864564609070) (lf 121510599237781) (lf 121510599237781)) (node (lf 1103514964915290292) (lf 134149546344456) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7896026205551489900690) (lf 123158389915744) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 11511056563710617616408) (lf 7527136356769936703512) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 761939) (lf 1135007170112225334) (lf 761939) (lf 761939)) (node (lf 3244301) (lf 1062930883167911956) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3424599) (lf 101160438923296) (lf 1597587)) (node (lf 53330676293661) (lf 1135012667535679552) (lf 53330676293661) (lf 53330676293661)) (node (lf 96716463925156082222497824) (lf 774711505488019486) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990887) (lf 10403086356) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 117657408553027) (lf 8707746009480191049784) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 900805697045331996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344237589254090412032012) (lf 105564391587904) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676941) (lf 16846258284) (lf 15906676941) (lf 15906676941))) (node (node (lf 83418980840616371454885892) (lf 963856087936163868) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337364) (lf 1135030261064368224) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856315822102) (lf 8264961099116549947444) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 7986913385) (lf 1062926485121400844) (lf 7986913385) (lf 7986913385))) (node (node (lf 48930482233353) (lf 1008900880973979692) (lf 48930482233353) (lf 48930482233353)) (node (lf 1007677) (lf 954846692342661144) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 9298122889031309770816) (lf 1827027) (lf 1827027)) (node (lf 3408159) (lf 9076626827968315326484) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 127550328799264) (lf 10000375941)) (node (lf 95119098552453) (lf 1008918473160097859) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412128261) (lf 9297978755151535980574) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 262171) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479126669) (lf 774708756306296856) (lf 118760409858116) (lf 112710479126669)) (node (lf 103915460010125) (lf 116559508013140) (lf 103915460010125) (lf 103915460010125)) (node (lf 15973728458) (lf 783720901618548780) (lf 15973728458) (lf 15973728458)) (node (lf 16040911023) (lf 8707529810309797806088) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822122132367603810436) (lf 819744752982736926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424645268) (lf 7379409281792660979736) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603545) (lf 918833288486420532) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056427) (lf 127552744914956) (lf 2056427) (lf 2056427))) (node (node (lf 119309428007061) (lf 864790088998453300) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466523) (lf 774711505353801756) (lf 1466523) (lf 1466523)) (node (lf 8389369941) (lf 7896161338824648720460) (lf 8389369941) (lf 8389369941)) (node (lf 3178801) (lf 747680004065984534) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134610055) (lf 3473789) (lf 828753594659766310) (lf 10134610055)) (node (lf 127005338443943) (lf 116561319805012) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120437257) (lf 8265096195010743402526) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 101165472088112) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956875) (lf 963877532842246168) (lf 129757942218856) (lf 9731956875)) (node (lf 131404458746023) (lf 864790094165835828) (lf 131404458746023) (lf 131404458746023)) (node (lf 14295916691) (lf 7822338316140471222316) (lf 14295916691) (lf 14295916691)) (node (lf 7852679253) (lf 882780298319101960) (lf 7852679253) (lf 7852679253))) (node (node (lf 118207768879251) (lf 1134996726899245086) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 774702707247513624) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 864791192469504054) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523620417) (lf 118756785979406) (lf 8523620417) (lf 8523620417))) (node (node (lf 85837127537679366701088780) (lf 864791188510081078) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953559213) (lf 7822230220953321111580) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 1135024762298269782) (lf 6510338135) (lf 6510338135)) (node (lf 3359035) (lf 1107967979624464406) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 972868784883023904) (lf 1138821)) (node (lf 999886538786652302) (lf 918841539252813888) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 900805695837372444) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095064) (lf 972862741059141644) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 110512261177481) (lf 95668451541038) (lf 15838576688) (lf 110512261177481)) (node (lf 1044936279962468516) (lf 864774701003046936) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5167996939) (lf 98967321821236) (lf 5167996939) (lf 5167996939)) (node (lf 15906726059) (lf 107762542051396) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 819740898585133084) (lf 12013707411) (lf 12013707411)) (node (lf 16308920467) (lf 1135017066924834888) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 8265042160611307880494) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800663) (lf 666609712812425228) (lf 8523800663) (lf 8523800663))) (node (node (lf 1253401) (lf 13087604862) (lf 1253401) (lf 1253401)) (node (lf 106115288719529) (lf 9298023787849274884120) (lf 106115288719529) (lf 106115288719529)) (node (lf 778323) (lf 9298059838636526469184) (lf 778323) (lf 778323)) (node (lf 3375385) (lf 9002749779680795328532) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1098979471933243424) (lf 1409359877)) (node (lf 319523) (lf 107215269642304) (lf 319523) (lf 319523)) (node (lf 12953567420) (lf 92369580965918) (lf 12953567420) (lf 12953567420)) (node (lf 1925315) (lf 738675561106538518) (lf 1925315) (lf 1925315))) (node (node (lf 42334217805837) (lf 138548129792067) (lf 118759604551736) (lf 42334217805837)) (node (lf 59926672416811) (lf 1134992877669023772) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114897932) (lf 1135017068535447624) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906480301) (lf 16846323828) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516339626131) (lf 1134996726765027356) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322573461) (lf 756690509505986584) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415255) (lf 7822284277342989189172) (lf 135804250415255) (lf 135804250415255)) (node (lf 974905) (lf 9002758782482003574796) (lf 974905) (lf 974905))) (node (node (lf 84628054252200188107210772) (lf 94566456254508) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1007659) (lf 9298167903037351002136) (lf 1007659) (lf 1007659)) (node (lf 1728715) (lf 1135012667670364224) (lf 1728715) (lf 1728715)) (node (lf 3178785) (lf 127553281785876) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221666949) (lf 3195245) (lf 9002758795676143108132) (lf 13221666949)) (node (lf 125906229502117) (lf 112158642372675) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 8265006123018195828766) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 118757658394656) (lf 16443580645) (lf 16443580645))) (node (node (lf 6346382602072256233604) (lf 819744752580083736) (lf 135253084520516) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 810742500590780460) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15973728398) (lf 8264952087519248678956) (lf 15973728398) (lf 15973728398)) (node (lf 15973843176) (lf 8707538817509052563464) (lf 15973843176) (lf 15973843176))) (node (node (lf 7822230220957885309060) (lf 878307491057238046) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424767508503) (lf 9297870665461944008728) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401673) (lf 8265105214304626065460) (lf 5973401673) (lf 5973401673)) (node (lf 1139548161054703836) (lf 1044912086343876620) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 972878684850667656) (lf 954862087988478004) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9224227824150015983770) (lf 918826693429919772) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369885) (lf 8265105227498765598796) (lf 8389369885) (lf 8389369885)) (node (lf 3375413) (lf 972859988789952534) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3383707) (lf 7969822193439333613606) (lf 1122313)) (node (lf 127005338427527) (lf 1135024762163740739) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333810761) (lf 963857190132301854) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 10402529328) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938927759) (lf 1134996726496591896) (lf 135256305746036) (lf 96217938927759)) (node (lf 1071961176664260750) (lf 1008905282241953844) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 954857687458938924) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 7231952413996934955016) (lf 7852564565) (lf 7852564565))) (node (node (lf 100615582834823) (lf 107212987940894) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651826838) (lf 783709906502271000) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509721) (lf 900819989488533558) (lf 123709622509721) (lf 123709622509721)) (node (lf 794689) (lf 8707538824106122330132) (lf 794689) (lf 794689))) (node (node (lf 103914386137229) (lf 954863182198366262) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 7379517370382741323804) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 882790748243132424) (lf 6376054815) (lf 6376054815)) (node (lf 3522875) (lf 9076626829067826954262) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 393248) (lf 1138823)) (node (lf 18144022470681) (lf 963875884313002048) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819292319) (lf 918820094346887196) (lf 12819292319) (lf 12819292319)) (node (lf 876647) (lf 10403037198) (lf 876647) (lf 876647))) (node (node (lf 7379454313395251101828) (lf 105564056191040) (lf 134148203872304) (lf 7379454313395251101828)) (node (lf 1044936279962452104) (lf 1134990678645768216) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1925323) (lf 1008906383364194358) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 1130538759554515012) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 900805692213452828) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 1135019265948090444) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 918829989951537198) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805995245751) (lf 9002677717688710758412) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 48930482233367) (lf 864785690951942188) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115288703129) (lf 9298059816646293913624) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007699) (lf 8265060184905422045248) (lf 1007699) (lf 1007699)) (node (lf 3522841) (lf 1044916484390125588) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 1044942872669356064) (lf 4630618117)) (node (lf 1400995) (lf 1008916274136809539) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 783713205037154334) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 1130504671606538262) (lf 1597603) (lf 1597603))) (node (node (lf 95117487743115) (lf 13087408254) (lf 135252279214136) (lf 95117487743115)) (node (lf 59926672416805) (lf 864777999537930270) (lf 59926672416805) (lf 59926672416805)) (node (lf 121509793800333) (lf 1135019267558703180) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 134148203872283) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 85770363232284) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025301) (lf 7526974227183351070744) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 7527172400960118521908) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852597305) (lf 7231952416195958210572) (lf 7852597305) (lf 7852597305))) (node (node (lf 84122774184073) (lf 864786796906020910) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 6346391615862070296604) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 8265096218100487585864) (lf 1663131) (lf 1663131)) (node (lf 3260709) (lf 1044916484390387732) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 9002893903664964468772) (lf 1543577607)) (node (lf 8412526037914533249156) (lf 1008922875703066708) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172896167502018) (lf 7896107270340352737310) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 11007123492) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046286980775231620) (lf 900803493190197272) (lf 15570108496) (lf 7527046286980775231620)) (node (lf 1433647) (lf 918828891647868972) (lf 1433647) (lf 1433647)) (node (lf 184724396580940) (lf 7527136367765052981292) (lf 184724396580940) (lf 184724396580940)) (node (lf 7986913395) (lf 828737101985218568) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836387863) (lf 918841536971112478) (lf 47830836387863) (lf 47830836387863)) (node (lf 93694038668630720082395158) (lf 918826693161484312) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287332377) (lf 1008905281033994292) (lf 53332287332377) (lf 53332287332377)) (node (lf 9335178535360133824700) (lf 666610812324053006) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1286299) (lf 1008905283517022260) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 7527046286976412385308) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 1135019264740130892) (lf 15101304989) (lf 15101304989)) (node (lf 3506485) (lf 747680004737122326) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1188989885655097350) (lf 3539327) (lf 882806686598234160) (lf 1188989885655097350)) (node (lf 8486285992611741450374) (lf 1135030259721961539) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12101532535098123517960) (lf 900814494748966956) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16577781927) (lf 134150821412912) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671480967) (lf 83571339976728) (lf 1108019656671526992) (lf 10671480967)) (node (lf 167130062790702) (lf 918834389206007862) (lf 167130062790702) (lf 167130062790702)) (node (lf 102762974726248130400632852) (lf 1135001672554086444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576213) (lf 107761266884616) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118208171532435) (lf 100066833752118) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813337) (lf 8264952076524132401176) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311307448473) (lf 9298077847537477845046) (lf 119311307448473) (lf 119311307448473)) (node (lf 3449251) (lf 747678904554356756) (lf 3449251) (lf 3449251))) (node (node (lf 990895282651873420) (lf 1008906383028650038) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980091037) (lf 819740902544556060) (lf 16980091037) (lf 16980091037)) (node (lf 15101321375) (lf 85221278613512) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 129752439291926) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3490133) (lf 134148203610144) (lf 1204363)) (node (lf 53328528793625) (lf 1008911876090257472) (lf 53328528793625) (lf 53328528793625)) (node (lf 35737953509409) (lf 963856090620674076) (lf 35737953509409) (lf 35737953509409)) (node (lf 1990885) (lf 85222083657748) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 112159850332227) (lf 1108019656671526960) (lf 1006739467)) (node (lf 11611234443) (lf 774704907478728732) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 954868685393788992) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484331) (lf 16846094424) (lf 16980484331) (lf 16980484331))) (node (node (lf 46730922074117) (lf 954852741669879836) (lf 46730922074117) (lf 46730922074117)) (node (lf 64325255864341) (lf 116557897252948) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856315822162) (lf 1008901982499110958) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 135805928128694) (lf 882782497342226444) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 31338296188949) (lf 918828892922937388) (lf 31338296188949) (lf 31338296188949)) (node (lf 864792845495992472) (lf 918817895323631640) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810643) (lf 8265096213702441074752) (lf 1810643) (lf 1810643)) (node (lf 3473693) (lf 828743700665794580) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 15570108448) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 954875276826345539) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1728707) (lf 9297969747952281223198) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 10402267168) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720901) (lf 734173610880778264) (lf 1107986671322398776) (lf 86321394720901)) (node (lf 90673421238059478307651620) (lf 1134993977180651550) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062962225558880396) (lf 117659019493462) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943791) (lf 76974940848136) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626117) (lf 774706001822973982) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 756691609017630744) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 900818889976905780) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 9076626823570268815372) (lf 1040507) (lf 1040507))) (node (node (lf 119307280507017) (lf 1135002774548742190) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 7895918118056491204636) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 963880279876485192) (lf 6510321741) (lf 6510321741)) (node (lf 3391789) (lf 9076843000750429503508) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617434119) (lf 3219847) (lf 134151425392676) (lf 2617434119)) (node (lf 10847144907794593103878) (lf 1135023662652096579) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 7896125284738862252062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 11141341222) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603750407) (lf 954846689523949592) (lf 127557845188696) (lf 25840603750407)) (node (lf 61026049810471) (lf 94567664697388) (lf 61026049810471) (lf 61026049810471)) (node (lf 5839167571) (lf 7527172396562072010796) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 1098953083653980168) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 963877533244899358) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 92369178312728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288969) (lf 7822284278442500816950) (lf 6510288969) (lf 6510288969)) (node (lf 8523849825) (lf 78068547059726) (lf 8523849825) (lf 8523849825))) (node (node (lf 1286173) (lf 98966986276916) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 8264925057125391384604) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 1008922873220038740) (lf 16980353229) (lf 16980353229)) (node (lf 3424567) (lf 9076545764274534137878) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110510650499207) (lf 85771571191836) (lf 1107986671322202160) (lf 110510650499207)) (node (lf 128104447402149) (lf 123158389571680) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906121) (lf 1008901985317683246) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257833) (lf 16845832248) (lf 15638257833) (lf 15638257833))) (node (node (lf 79724123619464) (lf 878288799225069596) (lf 79724123619464) (lf 79724123619464)) (node (lf 3557187603) (lf 900825488254632000) (lf 3557187603) (lf 3557187603)) (node (lf 119311307530437) (lf 810743598894448686) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664330421) (lf 118756383326216) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782210711) (lf 116559508168788) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953542169) (lf 8264961083723387158552) (lf 35737953542169) (lf 35737953542169)) (node (lf 977398781112287384) (lf 8265105215404137693238) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178761) (lf 9932374036) (lf 3178761) (lf 3178761))) (node (node (lf 34636696838159) (lf 1135007169977540662) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362592287) (lf 8265006121918684200988) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 85221546786828) (lf 1843297) (lf 1843297)) (node (lf 3260741) (lf 9003056025554968707094) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155659) (lf 3391821) (lf 1098968476816801824) (lf 155659)) (node (lf 86441664369572614550798350) (lf 900827140743299136) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228243487) (lf 7896107269240841109532) (lf 4228243487) (lf 4228243487)) (node (lf 6510223393) (lf 9396248588) (lf 6510223393) (lf 6510223393))) (node (node (lf 92919001325701) (lf 94568939913260) (lf 655408) (lf 92919001325701)) (node (lf 128104447385737) (lf 711652313672171544) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044953874296242312) (lf 954862088324022324) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449976939) (lf 13154607172) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 810737553593761820) (lf 1204243) (lf 1204243)) (node (lf 16308936883) (lf 918844284810657864) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771141) (lf 8265006131814288850990) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041811574325428) (lf 135249057988616) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7896026202252887867526) (lf 138549740724348) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 7822284261949826400280) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 7822320312737077985344) (lf 761931) (lf 761931)) (node (lf 3162383) (lf 1071938082556870676) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3473751) (lf 972878680487821344) (lf 7158066364012550996100)) (node (lf 53330676293657) (lf 1135014321366990912) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115624304824) (lf 864783498035593246) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 16845537300) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 123154966773827) (lf 9002893914660080746552) (lf 13624270987)) (node (lf 1417261) (lf 918820095554846748) (lf 1417261) (lf 1417261)) (node (lf 100344827885064449117683724) (lf 918844286421270600) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676909) (lf 15973179502) (lf 15906676909) (lf 15906676909))) (node (node (lf 86321931657363) (lf 1008895937198424092) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025196665124454420) (lf 123154967019616) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104422856248672278) (lf 819754096684089396) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986913369) (lf 8707601870102859120652) (lf 7986913369) (lf 7986913369))) (node (node (lf 48932092911641) (lf 1008913530458210348) (lf 48932092911641) (lf 48932092911641)) (node (lf 516147) (lf 8265105198911463276568) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 963875881829974080) (lf 1827019) (lf 1827019)) (node (lf 3440927) (lf 107762072190996) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 129749620490272) (lf 11074117765)) (node (lf 125905692598437) (lf 1135019264605519939) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 819742002056183838) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 1269792) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552868493) (lf 783715955561054232) (lf 127556503011396) (lf 112711552868493)) (node (lf 130303739076749) (lf 123156577779808) (lf 130303739076749) (lf 130303739076749)) (node (lf 14899822734) (lf 7084360466799689891884) (lf 14899822734) (lf 14899822734)) (node (lf 16040960233) (lf 9002677715489687502856) (lf 16040960233) (lf 16040960233))) (node (node (lf 7822230220957885309074) (lf 878301993499017246) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1499191) (lf 7526983234382605828120) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 8265096207105371308084) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 129751768203276) (lf 2072701) (lf 2072701))) (node (node (lf 119309428007049) (lf 900818892459933748) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056371) (lf 810740302372831260) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 8265096220299510841420) (lf 6241820701) (lf 6241820701)) (node (lf 3211569) (lf 82466593570838) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 1098969576328527910) (lf 11208351879)) (node (lf 100616656707719) (lf 1008923970718318659) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333745221) (lf 9298113863140357341214) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 107762541953072) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365063) (lf 1008895936929988632) (lf 134155988795496) (lf 87420906365063)) (node (lf 131403384938639) (lf 900818891184865332) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 8265060173910305767468) (lf 14430134419) (lf 14430134419)) (node (lf 7852679221) (lf 9127198728) (lf 7852679221) (lf 7852679221))) (node (node (lf 87421443301511) (lf 1134993975838007326) (lf 87421443301511) (lf 87421443301511)) (node (lf 7010591510958326464662) (lf 6641611576436974796824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764553) (lf 7896107283534492270646) (lf 119311441764553) (lf 119311441764553)) (node (lf 1024097) (lf 129751902421006) (lf 1024097) (lf 1024097))) (node (node (lf 85837127663781805736280084) (lf 900819985864613942) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559197) (lf 8264952078723155656732) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 1135030259856408672) (lf 8523620447) (lf 8523620447)) (node (lf 3391803) (lf 7231952421693516349462) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1071947978161569824) (lf 1204357)) (node (lf 999903581552459926) (lf 954868685058244672) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 7822338307344378200092) (lf 12953575599) (lf 12953575599)) (node (lf 15101313244) (lf 1044920335097200652) (lf 15101313244) (lf 15101313244))) (node (node (lf 110512261243017) (lf 98966986424372) (lf 16375513136) (lf 110512261243017)) (node (lf 1044928033423917192) (lf 900803498022076440) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679563) (lf 864791195288076342) (lf 1679563) (lf 1679563)) (node (lf 16040943819) (lf 1044942876092203076) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161191059) (lf 864780749122306076) (lf 14161191059) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 109960827486280) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406084) (lf 9298059828740921819182) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800631) (lf 81373255860236) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143619768341) (lf 783720904101576748) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719513) (lf 864774699795087384) (lf 106115288719513) (lf 106115288719513)) (node (lf 778315) (lf 900825487046672448) (lf 778315) (lf 778315)) (node (lf 3408153) (lf 9002758786880050085908) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 13153894432) (lf 2483101701)) (node (lf 417827) (lf 918844280247222339) (lf 417827) (lf 417827)) (node (lf 12953567416) (lf 8264916051025648255006) (lf 12953567416) (lf 12953567416)) (node (lf 1925283) (lf 85222217875478) (lf 1925283) (lf 1925283))) (node (node (lf 9887797112474035109892) (lf 138551552508028) (lf 127555697705016) (lf 9887797112474035109892)) (node (lf 24741897609229) (lf 85771571675164) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 109962438099016) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 16510050422) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108525670547) (lf 1134992876326379548) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702859493557) (lf 6346382606463792283672) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116164759) (lf 8265006135112823734324) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986815033) (lf 828739301008605196) (lf 7986815033) (lf 7986815033))) (node (node (lf 84628054252196339615170568) (lf 107213927465004) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94905178124558540946620442) (lf 1008889887871205400) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 8265060189303468556360) (lf 2056403) (lf 2056403)) (node (lf 3178789) (lf 134150351650836) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3244397) (lf 11006246948) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 112163273293900) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111478853765) (lf 9298023791147809767454) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 134150821412896) (lf 15638241477) (lf 15638241477))) (node (node (lf 7526974222789667537028) (lf 864780748853870616) (lf 9076770969544670511172) (lf 7526974222789667537028)) (node (lf 1062952877763674252) (lf 819749699845537836) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750395977) (lf 810742499382820908) (lf 53331750395977) (lf 53331750395977)) (node (lf 1949932) (lf 9002686722688942260232) (lf 1949932) (lf 1949932))) (node (node (lf 1237015) (lf 900827138461597726) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 711652312464211992) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 9298122882434240004148) (lf 5973401625) (lf 5973401625)) (node (lf 1139548161054703804) (lf 1098955282677628940) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 972878684850651272) (lf 954862082686738484) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548349) (lf 954855490448949276) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 963882478899740748) (lf 15101305045) (lf 15101305045)) (node (lf 3391797) (lf 1062931982679539734) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1188963496369373188) (lf 3408255) (lf 118758396592166) (lf 1188963496369373188)) (node (lf 127005875298439) (lf 117656200593475) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933703852041) (lf 9298167906335885885470) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 118757658394672) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671497359) (lf 1134990677303123992) (lf 1108004263508508752) (lf 10671497359)) (node (lf 1071961176664227982) (lf 1135006071808557108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 963864886713696300) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852564533) (lf 101164197019656) (lf 7852564533) (lf 7852564533))) (node (node (lf 118207768879239) (lf 94569275613228) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653868811560468630) (lf 6715425574329711493144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441666201) (lf 7822338321638029361206) (lf 119311441666201) (lf 119311441666201)) (node (lf 3187075) (lf 9002686729286012026900) (lf 3187075) (lf 3187075))) (node (node (lf 846763051944411276) (lf 963870381587324982) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091061) (lf 7896026204447548293148) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 9127026696) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 107762206408726) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 5369102368) (lf 1204359)) (node (lf 35736342749213) (lf 963875879145463872) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819226783) (lf 8265096193911231774748) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 16845488142) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793297612932) (lf 105562780491840) (lf 135247849717808) (lf 7379454317793297612932)) (node (lf 3154485291) (lf 83572548419608) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 100066833449014) (lf 1663115) (lf 1663115)) (node (lf 59930162339885) (lf 1269840) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 46731190509587) (lf 900827138327379996) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987412517) (lf 112159850741836) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 8265096203806836424750) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805189939383) (lf 82472767504396) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 31337759301641) (lf 878307491996762156) (lf 31337759301641) (lf 31337759301641)) (node (lf 101716973658265) (lf 900803496814116888) (lf 101716973658265) (lf 101716973658265)) (node (lf 679963) (lf 9298077853035035983936) (lf 679963) (lf 679963)) (node (lf 3375389) (lf 1062930883168043028) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 1062957271447273504) (lf 2483200005)) (node (lf 1466531) (lf 1008916280780783688) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 7379508364282998194206) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 10403102742) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112709673787531) (lf 734172511369134104) (lf 1044936275599687736) (lf 112709673787531)) (node (lf 59926672416781) (lf 900806796556959774) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 112161461354572) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324271) (lf 1044953869060997208) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 99516071190661) (lf 107212853723164) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460773) (lf 8264843990133075312664) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108004270019068054) (lf 7822320306140008218676) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 860217) (lf 828739302619283468) (lf 860217) (lf 860217))) (node (node (lf 101715094462613) (lf 900827139535339566) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548443) (lf 7084261378811794538524) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 9298113886230101524552) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309861) (lf 1098959680724140052) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 9076680879959936892964) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 1008922871206674499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 8265042151815214858270) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 16845668388) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980976582788) (lf 918817891968114712) (lf 15838576720) (lf 7527046286980976582788)) (node (lf 26941189316623) (lf 954857688666898476) (lf 26941189316623) (lf 26941189316623)) (node (lf 184724396580936) (lf 8265006130714777223212) (lf 184724396580936) (lf 184724396580936)) (node (lf 16577896691) (lf 9127067656) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447000599) (lf 954849988058832926) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 954855490180513816) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385289) (lf 1135006070600597556) (lf 5973385289) (lf 5973385289)) (node (lf 8523800687) (lf 9002677718788222386190) (lf 8523800687) (lf 8523800687))) (node (node (lf 1302683) (lf 1008905279020490804) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 8264916049926136627228) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 8265105231896812109908) (lf 14832804045) (lf 14832804045)) (node (lf 3522869) (lf 6789149499130388987926) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1188989885655097348) (lf 89620399390744) (lf 101160438923312) (lf 1188989885655097348)) (node (lf 8486322021408760414342) (lf 1135030264486920288) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906181) (lf 918828893258481708) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 135247849455643) (lf 1908841) (lf 1908841))) (node (node (lf 11745353871) (lf 107212585287704) (lf 9076897090125446414440) (lf 11745353871)) (node (lf 167130062790700) (lf 1008906381753581622) (lf 167130062790700) (lf 167130062790700)) (node (lf 102762974708232082422267924) (lf 7084360467899201519662) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664576181) (lf 882780299124572168) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782145171) (lf 105564391891008) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 9297969744653746339864) (lf 3825655861) (lf 3825655861)) (node (lf 123709622395033) (lf 918834387998048310) (lf 123709622395033) (lf 123709622395033)) (node (lf 3514795) (lf 81367081943060) (lf 3514795) (lf 3514795))) (node (node (lf 8117414155484147122316) (lf 1008906378532118582) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 7379562406379015110684) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 1130537656016338952) (lf 1827031) (lf 1827031)) (node (lf 3178821) (lf 135249997512726) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335435) (lf 3539285) (lf 135247849455648) (lf 1335435)) (node (lf 53330676293663) (lf 1008913531800387648) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362543153) (lf 9298167905236374257692) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 81372115238932) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 112163273441356) (lf 107764488110136) (lf 9597722763)) (node (lf 15772000427) (lf 810733704497758236) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 963875884648546368) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726093) (lf 15570526312) (lf 15906726093) (lf 15906726093))) (node (node (lf 46732801155093) (lf 954848888547205148) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987297813) (lf 1008923973939626070) (lf 64324987297813) (lf 64324987297813)) (node (lf 12617996333166656897046) (lf 1135002772065714222) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1112522164304265398) (lf 76971182915596) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759285257) (lf 918841537910636588) (lf 31337759285257) (lf 31337759285257)) (node (lf 833265998702641304) (lf 7896161310237346398232) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1810635) (lf 9298113881832055013440) (lf 1810635) (lf 1810635)) (node (lf 3490077) (lf 7969822183543728963604) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 15838576672) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 954875284275494988) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 810734802801426462) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 101165472088096) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743109) (lf 711652308504789016) (lf 8781623057767711047736) (lf 95117487743109)) (node (lf 90673421238059478307651596) (lf 86871083302942) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464460) (lf 1135030262674980960) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1958119) (lf 666607513789169672) (lf 1958119) (lf 1958119))) (node (node (lf 117108525670533) (lf 783715955963707422) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 6346391613663047041048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 7822338320538517733428) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007723) (lf 882782498147827724) (lf 1007723) (lf 1007723))) (node (node (lf 119309428007063) (lf 95668451393582) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564827) (lf 8264852999531353325596) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 9298167929425630068808) (lf 8389402717) (lf 8389402717)) (node (lf 3457325) (lf 9003074038853966594068) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 135250937036836) (lf 9597689991)) (node (lf 10847144912192639614982) (lf 1135023667417153620) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 8265060166213724373022) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 16845684774) (lf 1892455) (lf 1892455))) (node (node (lf 9961448981879698046982) (lf 954870333587488792) (lf 129756868477016) (lf 9961448981879698046982)) (node (lf 61026049777679) (lf 864786795630952494) (lf 61026049777679) (lf 61026049777679)) (node (lf 102158438002440724053245970) (lf 8265042159511796252716) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 90169080578056) (lf 16577880243) (lf 16577880243))) (node (node (lf 84022336846697872777953286) (lf 1008895937332641822) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 7527046284777389129752) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287234073) (lf 7896071254737473241142) (lf 53332287234073) (lf 53332287234073)) (node (lf 8523849793) (lf 828740400520101902) (lf 8523849793) (lf 8523849793))) (node (node (lf 18143888187405) (lf 98964502765620) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107757) (lf 783712105525526556) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 1135023662786642004) (lf 14832738461) (lf 14832738461)) (node (lf 3506487) (lf 828744798566744086) (lf 3506487) (lf 3506487)))) (node (node (node (lf 92919001325703) (lf 89620802043934) (lf 13153894448) (lf 92919001325703)) (node (lf 101716168335497) (lf 138549404876924) (lf 101716168335497) (lf 101716168335497)) (node (lf 127557845983428) (lf 95668786937902) (lf 127557845983428) (lf 127557845983428)) (node (lf 15638241481) (lf 101163324801080) (lf 15638241481) (lf 15638241481))) (node (node (lf 79724123619464) (lf 92369916755996) (lf 79724123619464) (lf 79724123619464)) (node (lf 7717953587) (lf 918839886764146752) (lf 7717953587) (lf 7717953587)) (node (lf 134704738771155) (lf 8264961095818015064110) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135041812513980628) (lf 127552476479496) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118209782145159) (lf 117659019796566) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543157) (lf 9297978751853001097240) (lf 4362543157) (lf 4362543157)) (node (lf 1008925627905540248) (lf 963870384271835190) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211529) (lf 81369229426708) (lf 3211529) (lf 3211529))) (node (node (lf 52228882882575) (lf 100066497904694) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523358271) (lf 9298023790048298139676) (lf 8523358271) (lf 8523358271)) (node (lf 6510338129) (lf 76974068727820) (lf 6510338129) (lf 6510338129)) (node (lf 3293509) (lf 9003083047152732979222) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 91262686642208) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 918839888039215168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 8265042150715703230492) (lf 8523341871) (lf 8523341871)) (node (lf 106389051217826615441096736) (lf 16845471756) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 92919001391241) (lf 94567664214060) (lf 14496235568) (lf 92919001391241)) (node (lf 128105521160329) (lf 774702708455473176) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663051) (lf 1008905283852566580) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 13154345028) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 810733699330375708) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 954873081829687368) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 9298023799943902789678) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 1098953083654373384) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 138551552704636) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107974313) (lf 7896071238244798824472) (lf 101717107974313) (lf 101717107974313)) (node (lf 1007709) (lf 7896107289032050409536) (lf 1007709) (lf 1007709)) (node (lf 3277077) (lf 1098959680723746836) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3490135) (lf 1044936275599491104) (lf 1089541)) (node (lf 10625756967207516225560) (lf 105564056043584) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115624304824) (lf 963862689837924382) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 1098963531162615828) (lf 1892515) (lf 1892515))) (node (node (lf 7453250302387237781643) (lf 123158389719136) (lf 9076680890955053170744) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 954848892573876252) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 963880282695057480) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484301) (lf 16846274670) (lf 16980484301) (lf 16980484301))) (node (node (lf 99516071190675) (lf 1008892084880957468) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593222676) (lf 138548129808508) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748119) (lf 7379562419573154644020) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913337) (lf 9002749775282748817420) (lf 7986913337) (lf 7986913337))) (node (node (lf 48932092846089) (lf 1135001675037114412) (lf 48932092846089) (lf 48932092846089)) (node (lf 1007679) (lf 9298122867041077215256) (lf 1007679) (lf 1007679)) (node (lf 2056415) (lf 9298167925027583557696) (lf 2056415) (lf 2056415)) (node (lf 3490079) (lf 9002893894868871446548) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 134148203872288) (lf 13221601413)) (node (lf 99517145063557) (lf 1135019269370642508) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 7379562407478526738462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1007648) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093893) (lf 810737553325326360) (lf 129755526299716) (lf 112710479093893)) (node (lf 846771849111306380) (lf 138549740568700) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15973564558) (lf 7527082324569524437036) (lf 15973564558) (lf 15973564558)) (node (lf 15973843176) (lf 9076464691784659927048) (lf 15973843176) (lf 15973843176))) (node (node (lf 7822230218758660702340) (lf 864780749256523806) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 7895918115857467949080) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 9298113875234985246772) (lf 6510288983) (lf 6510288983)) (node (lf 8389566573) (lf 134149814779916) (lf 8389566573) (lf 8389566573))) (node (node (lf 828746454143238280) (lf 900827139937992756) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1400987) (lf 864783497901375516) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 9298113888429124780108) (lf 8389369933) (lf 8389369933)) (node (lf 3244337) (lf 828744798566613014) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 3539325) (lf 1107976775717486630) (lf 11208417415)) (node (lf 127004935774343) (lf 1008923977362178134) (lf 127004935774343) (lf 127004935774343)) (node (lf 48933166948361) (lf 954849990877544478) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 1269808) (lf 7986798631) (lf 7986798631))) (node (node (lf 96216999387271) (lf 1008889885857701912) (lf 135255500439656) (lf 96216999387271)) (node (lf 855780147877691534) (lf 918833289694380084) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929188018558074372242) (lf 918828890439909420) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389566549) (lf 74772159791112) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615985504407) (lf 89620801896478) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 7084333434206809341976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441764505) (lf 8265042165009354391606) (lf 119311441764505) (lf 119311441764505)) (node (lf 1024065) (lf 134149948997646) (lf 1024065) (lf 1024065))) (node (node (lf 85837127663781805736280076) (lf 900827140072210486) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980123837) (lf 9297969746852769595420) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 698134917183275016) (lf 6510338079) (lf 6510338079)) (node (lf 3440955) (lf 101165136543766) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 101158828245024) (lf 1335429)) (node (lf 999903581552459918) (lf 954868679756505152) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 8265060165114212745244) (lf 12953575583) (lf 12953575583)) (node (lf 15101313240) (lf 1062934733606715404) (lf 15101313240) (lf 15101313240))) (node (node (lf 6198790635083801870468) (lf 100066498052150) (lf 16509747248) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 954846693550620696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772262603) (lf 900819992307105846) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 1130537660042870852) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 864776894858919964) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 954875280852942924) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 900815591442022446) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986667575) (lf 666609716033650700) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 810742501865848876) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107875993) (lf 7822320290746845429784) (lf 101717107875993) (lf 101717107875993)) (node (lf 778267) (lf 7822338327135587500096) (lf 778267) (lf 778267)) (node (lf 3424537) (lf 828743699055116308) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 107757508788256) (lf 4630585349)) (node (lf 1351843) (lf 918844288233209928) (lf 1351843) (lf 1351843)) (node (lf 12953551032) (lf 774706005782396958) (lf 12953551032) (lf 12953551032)) (node (lf 1990851) (lf 82471626866710) (lf 1990851) (lf 1990851))) (node (node (lf 9887797121270128132100) (lf 10939924606) (lf 129754720993336) (lf 9887797121270128132100)) (node (lf 33538393350181) (lf 92369581113374) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713566560397) (lf 954875282463555660) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 16846340214) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86321931657349) (lf 1135014318951071772) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973625493) (lf 7084252369413516525592) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568621101266) (lf 9298023803242437673012) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 958569) (lf 1044912086343614476) (lf 958569) (lf 958569))) (node (node (lf 84628054252200188107210760) (lf 810743601377476654) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564861) (lf 1134990677437808664) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 9298077857433082495048) (lf 1728667) (lf 1728667)) (node (lf 3195173) (lf 135249863294996) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3309933) (lf 1098968476816900132) (lf 1105927)) (node (lf 8412526040113757855906) (lf 963886874261880899) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377247941) (lf 864777998329970718) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 90170355744804) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046280383705464964) (lf 864774695835664408) (lf 9076843027138708570180) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 864785696119324716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513262256791060552) (lf 8264961094718503436332) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1949928) (lf 9076473698983914684424) (lf 1949928) (lf 1949928))) (node (node (lf 17044108140563) (lf 918823944785068062) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424633258023) (lf 810740302104395800) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287332425) (lf 963869284760207412) (lf 53332287332425) (lf 53332287332425)) (node (lf 1139548161054572732) (lf 9076842996352382992396) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 237595) (lf 963869287243235380) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 1008898685977493532) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 9298167931624653324364) (lf 15101305037) (lf 15101305037)) (node (lf 3424565) (lf 1107967979624333334) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205143286557491204) (lf 3441023) (lf 135251071254566) (lf 9740205143286557491204)) (node (lf 6715398561535624495238) (lf 1135030259721961507) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874249) (lf 1008893186406088734) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 127553751547952) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745239183) (lf 1135014318682636312) (lf 1099005860212703312) (lf 11745239183)) (node (lf 35737416622125) (lf 98965711208500) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632900) (lf 9298167914032467279916) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 8707691939896383438856) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782161559) (lf 95668787241006) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 7084360455804573614104) (lf 1515577) (lf 1515577)) (node (lf 123709622493385) (lf 7896125297933001785398) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293443) (lf 9076473705580984451092) (lf 3293443) (lf 3293443))) (node (node (lf 990878240020267148) (lf 963877534855512118) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12684992669) (lf 8264961085922410414108) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 10402988040) (lf 15101321431) (lf 15101321431)) (node (lf 3375425) (lf 10066984982) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 118753161773088) (lf 1335431)) (node (lf 53328528793629) (lf 963877535526600768) (lf 53328528793629) (lf 53328528793629)) (node (lf 864796144030826654) (lf 9298113862040845713436) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892581) (lf 738675560972320788) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793767399558) (lf 107215269789760) (lf 1099005860212703280) (lf 7379454317793767399558)) (node (lf 7181033515) (lf 711654512695427100) (lf 7181033515) (lf 7181033515)) (node (lf 1679437) (lf 900825489865244736) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 2056272) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 29139004497941) (lf 918820090991370268) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 1008922874427998292) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 963865986225324078) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805928259798) (lf 76969035431948) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48929945346057) (lf 900814488306475052) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288604825) (lf 8265060162915189489688) (lf 106115288604825) (lf 106115288604825)) (node (lf 104576584825608356753915930) (lf 918839885556187200) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3391773) (lf 1098959680723877908) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 655392) (lf 4630683653)) (node (lf 1351717) (lf 109962102554696) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 7822230222052832739358) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 16845553686) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049483) (lf 702645109250031640) (lf 1062950674377605176) (lf 95118293049483)) (node (lf 59926403915789) (lf 918821195066474526) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464516) (lf 1008922876038611028) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826438291503) (lf 1108004263508508699) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108257235077) (lf 92369916772382) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 9297861658262689251352) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568621101206) (lf 8265042163909842763828) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 729145) (lf 8560117989505461846028) (lf 729145) (lf 729145))) (node (node (lf 119307280507029) (lf 1008901980485607470) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056381) (lf 7379409283991684235292) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 954873080621727816) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 8707836061681529323540) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 11006509092) (lf 1543626759)) (node (lf 1368103) (lf 1008922877850550356) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 9298059819944828796958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1062939682415673380) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 918841536568459288) (lf 16375513168) (lf 1171471)) (node (lf 61026184060967) (lf 1008900884195442732) (lf 61026184060967) (lf 61026184060967)) (node (lf 1513262256791060552) (lf 9298023798844391161900) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443662547) (lf 74772159660040) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650327047) (lf 954870333990141982) (lf 30238650327047) (lf 30238650327047)) (node (lf 93696104730989123407855638) (lf 1008898685709058072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972287513) (lf 7379562420672666271798) (lf 48933972287513) (lf 48933972287513)) (node (lf 115457101795695841518534718) (lf 675618011578810382) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269907) (lf 1008913530995081268) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 9297933718055750565916) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 963886876946251860) (lf 16980353237) (lf 16980353237)) (node (lf 3359031) (lf 91269531746326) (lf 3359031) (lf 3359031)))) (node (node (node (lf 84122371432583) (lf 83572547936280) (lf 972878680487821360) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 123156242088032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502109321) (lf 1008900885806055468) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621353597059760200) (lf 135248185573424) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 6420178585566483398790) (lf 734173611149213724) (lf 9076897093423981297774) (lf 6420178585566483398790)) (node (lf 1466419) (lf 1135007171320184886) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 8264952088618760306734) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664461525) (lf 9002893888271801679880) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100615985488007) (lf 112161461657676) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543159) (lf 810731504266543128) (lf 4362543159) (lf 4362543159)) (node (lf 1008925627905638600) (lf 8265096208204882935862) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3547567) (lf 828743699054985236) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 1008913531129298998) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 7527136358968959959068) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 698139315498287116) (lf 14967038111) (lf 14967038111)) (node (lf 3195205) (lf 9002983967960930648086) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 882806686598234144) (lf 1597579)) (node (lf 35736342732825) (lf 1135012667535654947) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362543137) (lf 1008892086894460956) (lf 4362543137) (lf 4362543137)) (node (lf 1876131) (lf 828743703551475732) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 116557896908867) (lf 882806687403638840) (lf 11476770955)) (node (lf 11745452171) (lf 819740903752515612) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 1008911880922333248) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726061) (lf 16846225512) (lf 15906726061) (lf 15906726061))) (node (node (lf 46732801187861) (lf 954870333855924252) (lf 46732801187861) (lf 46732801187861)) (node (lf 93089501971846011145191444) (lf 1135024763506229334) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 7084369478396991160372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805122822326) (lf 972854491231813644) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 48929945329673) (lf 963864884029186092) (lf 48929945329673) (lf 48929945329673)) (node (lf 864792845495894168) (lf 8265096191712208519192) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2056413) (lf 954868682575216704) (lf 2056413) (lf 2056413)) (node (lf 3522845) (lf 8707691946493453205524) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 16375513120) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 963882476215304259) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 7527091324072197799966) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 101163324604448) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 878288798956634136) (lf 9076770962947600744504) (lf 112709673787525)) (node (lf 90673421238057828838834188) (lf 94569275457580) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 123156577632352) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 6051198663690790535176) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136348821) (lf 810737553727979550) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 6715326495137909162008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603593) (lf 8265060178308352278580) (lf 48934106603593) (lf 48934106603593)) (node (lf 2072827) (lf 9395896332) (lf 2072827) (lf 2072827))) (node (node (lf 101715094446217) (lf 819754099167117364) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056383) (lf 9297870667660967264284) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 1008916276150272072) (lf 6510321693) (lf 6510321693)) (node (lf 3506477) (lf 9003083046053221351444) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 9003074047650059616292) (lf 10134560903)) (node (lf 100617059377319) (lf 116559172321364) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852101) (lf 9298077834343338311710) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449944167) (lf 1044926383417786406) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365067) (lf 963859940656201752) (lf 134154915053656) (lf 87420906365067)) (node (lf 91277957943849737030778894) (lf 1008901983707070510) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430150867) (lf 9298059827641410191404) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 9002749773083725561864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87421443301523) (lf 1008893184392585246) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669479) (lf 8264916047727113371672) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288921) (lf 8265006136212335362102) (lf 6510288921) (lf 6510288921)) (node (lf 1040481) (lf 882783596853854222) (lf 1040481) (lf 1040481))) (node (node (lf 51129505521685) (lf 107214464335924) (lf 51129505521685) (lf 51129505521685)) (node (lf 8389107741) (lf 7379508363183486566428) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 9298167937122211463254) (lf 16980353181) (lf 16980353181)) (node (lf 3522871) (lf 10066722838) (lf 3522871) (lf 3522871)))) (node (node (node (lf 84122371432581) (lf 86871082819614) (lf 1044942872669356080) (lf 84122371432581)) (node (lf 128104447402121) (lf 138546921832515) (lf 128104447402121) (lf 128104447402121)) (node (lf 118760746287240) (lf 819754099502661684) (lf 118760746287240) (lf 118760746287240)) (node (lf 15638241449) (lf 972878682836893752) (lf 15638241449) (lf 15638241449))) (node (node (lf 9731948684) (lf 92369446264860) (lf 9731948684) (lf 9731948684)) (node (lf 92487031301390908245950482) (lf 1008911879311720512) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311307530389) (lf 9297978763947629002798) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513980596) (lf 129751499767816) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6715326495144419672198) (lf 123156577935456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639449) (lf 819738703521300504) (lf 3825639449) (lf 3825639449)) (node (lf 1008925627771322520) (lf 9298167919530025418806) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3293449) (lf 972858889278324756) (lf 3293449) (lf 3293449))) (node (node (lf 86440483642843358226989070) (lf 107214598553654) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4228309039) (lf 864776898818342940) (lf 4228309039) (lf 4228309039)) (node (lf 6510321697) (lf 828747552983023628) (lf 6510321697) (lf 6510321697)) (node (lf 3342661) (lf 9076897045045469675542) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p28918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ec273424d845e0932105c1d5041508460ea82108413075410447538e7e1d4a22bc43708ad114e21b8452a2af10dc8ab521f82be0092168c0df00490b2e16583b305a1486e2ce84c89063165c1d6921b106148762cc859d098947c632991f0a237104488d521b907a1fa290cc4910979485e24684bca42b010423b91dca427123426152119072205642f8814a41f449c2114661a2e216d408784e6888f10c422343638c76198433b427780ce08c41b18276a3c708ac8f1520d8a36208e2cb882310ae20ba905c66323d1216e31d865f0ced21661f0842a82bb06fc0ae44ff89fe16d2425c5d50a21132e42d884a898f131c2d284ca8f0b21643c25209856a18fc24f91f4a3f706f48fd46678456199a903c1c102bb00f404a4005800a05723f1c86b0fc60eb28f4c22b23d1481636a871682430c6c2768120a40706cc04a52018a1215fa28bc03d011d144e289859b0a2d47fe1f182c6a3fb17348c2c5f30c19116621b84588f6f17640f7466784b60bcc8c287b688f311e4333478990b21e228f8c437008e47c28fdc52b06c2060a8fcc3330a121c0a8fbc48d099147d63428698a3e70ccc0a2453389ca14ca8f8c4b508ad12ce25984af0b6947be36c83caa3db173c25e919f8b4a183213ac23104e9199e326868280eb006c069407384560154333919e800301cc0008074a3d71e5c3d1414983d605228f4c2d504b5479e2838142a3cb142419981468a53169425b45278a52149c2da51e385ae096a29bc6290df914d629a85a30a6d47862b384df0a65477e32b850522fd443621b910c84bb0d4412e477f906a1dfa8eec1bb06d7017c04a436986d20ee41b5471f807603e438f51db8c961a0a12ec22b04b94766006800902fd475e004818084bb198c02d825c86870a1c23d8096867f0d0c1d8833ea3ab17d429751d38b9a17bc30451d182d217dc29941878be218320c1c187002a060a768cebd1db60c7476851cf891a13128e6c10902811c162e6856f0c111c06382861b0e01472e2e8860c8f7b214c3de51c98dd21bbc6ce40a58996130c05280f6a38f196c12a40f181e200928e2c41106c9470e0848180a383103c214423d845200c415b823ca37f04240a351bd827e0cf28ddc6d123731a1c35851b7813a03da8dac5f50b691c7e04e80ce8e371c6c311871ea367103c215412d825a469a13bc67304ed46c62e79172a35b16648d651af8be218248d6c59d098518465c587591719183e30885990c1d1fae1d687f30fd51f6e42b87daa3571c3c3858b7ea35310dc32b845b0bb2142c87d51a78bb243ea07ac41501e907ce0e981f2a34b02740665095a12a42428d1c233053600928d0ca851506085c5485101a2020e5c0a0519f869209728cec40d0849466e0748100a333005c31a519786020f2a8b4c1bb22d146560258142a32708c43388634a32320fc3bd518f821e149c273518d8be213128b7c05d22dd462e8c58aed0dce2ba28c5c6e90dde2c628c4c0710f5f1ebc42d877c8f8f21543e35187907e21128c2c8590f85460e2378df0a303218440bc857102d42568498723212945fe21b847700821162222c431088945f6114823ca2f72fd45db8219166145e602f8090a2ef2a1410a8a8aa2e31d048b85175886218ec2308444a2e717c430451718dae16d28b7c299014603da8b6c6fb0e9d0356084814281a3034400580d4a21f104c887458583a210040a8820289571bdc3798634841b075410644a5894a1614255516b8a3e1d463b987a4885f176c3a8414b8e7e1d3c3a886d50ca218d20a2c145001a052a216c22f007e1964198828104a5026621783af0859025e04c8009012d45a602f8096a2cf012c22a478f90ae1e3a8b2c64d08a5458e31e823ca2c314242bc430986120f2a8afc04b028d457621b822f009a00928adc6530962114a8acc5d50b69455e32d804d08ad1ff641a87fca2ab216c3d743378212012419b8146814f076405351538b9e452e24684b88f43452c3d05151846209da8a7c10902fd1e762e9879ca29b0fbc0f8514b90d620da09ec13d025a009209bc129026e0092107c29905d507c62ec81f081eb17e40ea80f5041d44ee0e9913aa2930f9421551478b9e12e28a2c7f90f0721543c1513987ce10aa428c1d322711fee3fd878790a21e1a426c85510991f5636a86fc8eef1ddc3ea51438ba20fb48a0c73f0ea11fde42d87f6903f21ac40f513f8f2e20e23ddc85f0f75209e41e88268ee71dcc411513d904e20f43ee513383a644ca89dc5dd22730f940f940c98bba032289bc7cf10ae1e62899c5df226544d63fb885b108d44ce1f981f2a2631f3c42b8860a25f185c38c48658eea2192896c39321fd44ae1198235079544a614c82cca24f1fc43cbc85f0f2d449612083e9058d1f3642f87cca24710e421d85b4a2430be4191511f8a82136c279511d89b6147a88dc30105320fa41e55119839e172c0f2511787d604c487d47798ef2207c28f511583e607bc1f58146a2270be41ab5111871e072a887c1d502ce0832886c65708b120fe42c87b68edb1db441f86148f8321ac3e0510b82120092884c1d5041d441e26f8510a20b21ac3d0510390e21e9e41e87a690d321ac4345101872243fe1f08424a1fb0fa416440c983a603243cec3ef03e51dd63ba879c83e3074c09981f0a1f7074c0f8448f891e12da87cc4930985) (ReplayFast.packedGroup 6 0x30458452f9a5f22a3297ed2ed18114be697a92f8a5f71d6458552f987c61a2c04c83930c1e15ac2b881bd0e361c0497b52cf8b964b3a97bc75925ed35963868d64a5ef35a469c8db91b6a1c340ad86ef1ffd4bd61f192eca5e717448b952f18ad645ca09cc13906794b862e6857122e54b7637386e91a692a365f58a8d07c62fac96e92e117264bb62e892eb8d524502970c75917294b761f18b951722085c59892a50bbe1d6c5c94beb83160864109821b25b24b8496e8beb180e030404c818b08560eec9754beb83164b8c04c842b0776102c97580c1013217b42048beb02a24bb43ee87a7040e035c977d21d030d4bb61b78bc907222f7c3869112a5d703fc08182c700ba4a9e14092a6a5d31aac06282cca5cf1c341ab52e586661c0296ed17b25ba174c6c452e39816030494e52e184262a8c10d8b0925bf174c0c352dda5b245ec9528afb25b72ad410c8a8ca5b30f8c1f7917ba2f64b6410f821516854b665c08213188d4b5e2f9910ea5ab085c10a8d88a5a70f9c95f52d1a2e21c0a967c2f9259b0f64378811f06461f4c3e7877510c207a43a480a90d260b32965c11703c94b268988322a58f0d041e082c8a58b0eec16452c3827e43ea960c81709dd433621f853f21994afe206842a89fb13f42da52bd8ba648ba95dc15506ad4ae617c87e2a56f0c5415f52ab8bde4aaa95ac3d50b8202ac959c11f03d14ac62b892af8b9a182a956c39701314aae2b1860aa55303ac17542718cda09c2953c03f01294a9606081f2a5470794950c7970f1943fe205838521fd4a7e12f82e6849f193c127529d8ba621427ebc5d303e51a2e205868a80b73f5c770805b1d913f5e02980551fad00c63238030a537193c01f8250a4db067493687af8f5e0002885c06322154a6640984f6a52f01941725189805a462431e52958bee083291bc4ed246d210e0328842a5271f8c948c7cb06454a3e3f187b905794a360228250a51711bc33b527f8cb649fa944c357227a147a036c645063a01b43d7823ea4f7012493d52878bee442236cc6d9061905260218148800b07e400252859042146a941c04708a918f631e8030a503196c026845aa4bf0a8c1e5468f8d1e0a8a30cc6290c321c0a32fc63d0cbe497c018527f809a116293ec50722cd479602591e4a23709ec88d51e38cca478a93dc2830c9e49e61978252a4ef191c222527586020d9a939c5d1228149c60308094a2f306ec8bc526f89363292018c031056245f2936c037062e08fa935c8170fd149a632c8252a4cf0c042088366a4cb058c08851b580be06e404a47898c9e09423c2c4df236903762ea9216800b015c3c28789000a0372931c2870129498602c82d50cc6199a92fd155108e19da88dc66d0c9e09d413982532236094292ec65b04a5496e32d8250a4b317d48fb52578bf2083292ac13107d6177487d51878cc6461a929c76f09831f641ab44bb8976167426042e585ca4456338915085a3042416891c290870b944214503a22a21aa27fc50309fd1a2e1c6842485830f2c04fc2c10d16027a928c40b084d457e084915ea49f0c0419c524d8ce609ca925c5a30b561322924c5a90b661312923c50b08b5027e04f82a2a48b21ac24d84d0a28b18fc04d8033056a02bc8a28444905f103c41752438b9a45ca920c49922e9134691084d0a47f17443a5523d876607ca91dc5f10e09461e8c39162a473173c25b486b806621aa91bc643088d48d62098210a4670ebc1b652318cd61a0a917c3e521f548b62078208a4571b04263522988260822913c303022148963359204a4470c1c0885221901e1fe2905c653242d4796285910c9cab394c72a85b4a26b17e4105483380be20ca88ad1352229461e8c39114a2db445431d8037108e1fdc223516380b2482a12dc66304b5445631d867690d7126c8ba485f8b4616ac26248578162009242ac5f32211214e2e981ee908719c413948418b9a061a41ec5f1239d20d65c48b49042a2cd2419c181030a104c417c5f9221119868918660905b074c88a46378c6e19da415c1c323c9206e11491628fe71cfc8b641e5839e07920ffc1d103fd08160e882048e931ce43a4423b845208ea11fc229047d079e0e781e683d3073c0f441e1839e07820f1c1cf03c511262188448840f0744103420383a2080a100c1d10401096e115825a8eaf1cec3ab47df8fe61f7a3d4c7f30f511e7e3f9879e8f271fcc3c9480b907a206a3f6c83d10151e4641e87908ee31fb43b847818fda1e02003c835000d202642988089003214c40047cf90ae1f3a3f2c85f0fc91dbe42f876e900b217c40247e790d61f9a3ebc86b0fad203e42a880e8c2b210c30a4811908218522cbc8330b2d1fa641785968fcf20ac2cb47e5905a165a26ec81109b90eb63f483ac8f931f9c1d6476f8fca0eb217fc7c905fd001e3b780068ee31dc400347b783a61eda8e9c56323a50d0e0e28342a38f08bc8e3423d8c8208f28c7c43b231d10be39f842ea2cf10dc8b3515b886e456a8b2c43722c91e760e9879c8223075c08846df8e821b7a151c233054509ce118827284e308c413841ed83a607b20f7c1d303dd07d60e981f484ab08bc12a4253845e094a127c22f049d0946117825084df08c41374455886e115222dc43708b51a463a186908e9f1cfc3a7474d8e7e1d323a5c73f0e950c3611a830c89cf)) (q (ReplayFast.packedGroup 6 0x1a5c51890fb022604941768025195208dc03b83251ace0dc4890536f8bbe0fcc3a7535b843a4dbc6de85df07e64d6c0f88d370dde36ca9b7c21d0dce36cc0f883eb0dd234da9b6cb09263e32a2991c5df26454d9e32c8254a62b177c9ad4afb95f6280496a92cd26ce362c2ef9133261202c405d8125262a0092192c38f04ca0a22176c2bf07520c92174c2ed07760ba29b5c1330f6d4cfe1f5933ea6d303bc36082eaa6cf1d946c44c8f99062a346478215030e174496d5365852a0af29b1c6a7096d4d862e9860c991f320c96f932b191d4d7e3858c46a6bb174c88b535b82624c229acc0c322654c261f990faa5ef1d846e05131818607ba647d30917e9320e5469131255a4d3c64783e707c202641c68c830c1e15c42b581bd25ed4d5e37486ef1b69323e89892e3191d329e2b5860e991f2a34898934f255a4d5c34580991907183c1b781c50ad6040406b8c83191e329c17c9312a6af2c34898934f030e174497d52f78e021c6c97b8b0ca6ab0e3404c5353a6a236f43ac8dbea6a31d7c3b28dc0a69f4ab49a6cca90ebe32b29a5c6f106454d262728110a68f0f94345534587ce450299cc5ed08121c4499c534380ca09ba9a0c0ab05794cfe09881eca6770f6c95a86f10f3e219c9925337854e0c7a033c35d00ce453a898ca8d266e44c46058213172944c65469337016e44c499d85d1267a084c3ac8c08a67b1d645c9533b816e2a340c39130a673056c881c7572206081a99bc0b7151a4b7c89852538e1e3ffa898d33722622e4466e8dbf24a61d646de525387ca36fc204873b03a2177c3a792bf013210ac87d8d0b06de0ccc20582951a6e359c1ea870d02a20be4929533784361d7c5ca5131a2622cc410b8b90a263084c10d8c0698ab1f6c3e44321a2620c82546cc55151a315a99ad32510ca07a28d3c3e5234d4cce1f2811303d910a61f28428a6630e4404c532f8cb219543a9532d87ce4ca6353842ea277030c89d4c55a6523154995c5d1030d165619187cb0fa61f8c405859509e54ca63af8c58a64f154427953258d2e171c3a4532387e64502990c48d096d4c761f981f0a6371a4c8a0531981ce040298bc38f05114bb636080ef0991349e08984f0988f136c2a0851e976f17bc3064ab5892a349a05bc0b7188e2ad43b38c56956b311c05b83f125da31541118bb726022ad234fc6a50d3e18d2623c0b718b2311c3af8c54988f02dc62383e3262e4bb462b5317816e2a3297fc38b08494bf62ef92f987c64baa971c39301312a363ac8c58816f2a3405b92e31b124c8c98c52e3a5be4b5496c92dba642362a96cc3f125d918262e78608a27b02f489e528984820ce289ec0b30049349e07180a6980b169425e40b7842a02dc54692d51a4e0fc49844beb8ca6116205bcbeb016e301497a92f89e5b1ddc40e4c0581920fbc10e821525fe2e446d681ed229a459c20f842115cb41cc796849b20e902de54680b7042a087497180b7151a2b948bd92f525b52b9605b821525b2301417c8ae517be0fa4693c76725f92b961f792f50ba643ec0988ae4980b02dc10a92d906de349c97a860f080214ec2b58571180a300c2f5815b0e1e136c9444d85a27a0d5a693c0b7042a2a8c1f785d321f6070c69392f31615349e3ae8b0c992f17443a740b7951a2fac5c080b71a4e325c96a9323262e453496e8d8a9a4f0fa41f88d270dd2362a64bca8d016e2fac5c0931b192e1b842b88d850dce1d3c6c5531b951a02dc8b98c978b9a17446c286e71b1502de5468beb170202dc6938395192d4c5e1f492d502624c6a05bd317151a2fac5c092d9068a0c3c1cc80b71b0a453497092d4816f2a345028a0117d62e049908d8b07e24c8c2e8931d016e17145fa532387e24b542ef92a515f54c765468beb17024b6417c93211b160fc498e8a0514020dbc2e880b717ea0f5c57d8323010e1f4c3ba81e90f3b02a408140b78f3a43ec02180b7024a0092990c7591b194c7e0438102a63b044c08f8bf507de4c6e0f680c115f54c663b28d8aa62f2a345f5931517014c4e20085eb26254c5657d807723354c4e0ad870f040e0d5c988c7db0f494c362e990faa5b32a3498692d915f54c3696c8215043a2a8c58492f987de174c975876716154bd61f792f8a5c74bd496a52d9951a2fac971930d07d20fc41f792d926222fd46c593131a4d4c461f783f126294c365f58a8d25c64be48bd930d0b6e17342e89311262b085498453119aae2fd46c28d8b0712349c3789310a61b2a345f592e325f245ec9868d5707124c5469344e389c6044298ad2f917ea4bac6c593138dd2172c988c60f07ae14ec2b58571038a361c6c28103023e136c05484f303d24c3e3cf881ca61b4be410a92eb26131d9c60452f98ba64a92971d2e3170208745c852d5a5aa2fd410e8c06a5c74b549718d89180e4bd697f91330ece36f2971c21d1aae0e3c64b52cd940a087451a4a8da6124be454683e325ea37049868dbf25c6172c04c836f071a0e4c6b58d3b05f210ac1dd92cd25c236da986c3e3042e302c06081ed026204bc1f1809908560e5c1dd82cd058e4c2e32a8252a5eb4bd46df82172602302a984d2f916194c1e1f1842aa60b090419d530387c64afa97cd2f9151a0f8c215809907760e4c1cb93030ebe2c2435482cd05921d3405e9268a6071d643af8dbca603030489952ff980e) (ReplayFast.packedGroup 6 0x38d431d926d271239e2027ce8522aa1fdc750863b088e13a47118e53246e08fc754830f023a194400087030efe1b5442483631d5900a6001924900ca396c001924900ca09743108675009e00a4701404f8006013c038877b107e096c75282d71ccd19d6001804f1cde383472f8eb9005219d212ecea10d0e000c924806300ca013c12e8cdb000649240328017003201ac75081d30d3a18d432986550d4a1204310828d1c062f2463980ab194909763378e9d1c06396c71a8e951d5a00a4237899d04b9336e001924900c601940278e9d1c06396c71a8e95005211bc038877b107e0974756872f0daa3aa2310c6211d39331e0228cc68f63012c3d84cc78caa0b141284c7581f2000a600d177150520c60ea81d32341197e0eb81d90cbd07f602e924883f707ec0fe8830832b06540004bd38bda08125e1c21718912d7655c821315512c1664f8ad18ec232fa551c99b15fe2a6e3b08b2493371d7c3b58b0292c3233410989468f63075c0e991e68cbf187430f802485db047417640039cae399c001865f0b6616a42d085af1c06395474e8e45056218f43d887c708420bd2172cb05154602ac56840039d2a07640eb915d0b66168425c822f000600fc17280248ffb23a4494821312c11ed636084c285cb000c1da81d3077a07547018e85093624644a98e4503ba084c10a8e2311ae282c0df84248007000c172819f1d391ebe05b8e408ceb01c48c891e28cbf1b1400142e59bde188417246298c5211a474546299be611846f5462188de3a52172ce671bde380c31086750b6616a42d085af1caa462432f805500a2014c7528e5b1c2638d442182e506ba0a4a310c6750b66075c2d081d922ba12e42408e851d2a08bc0eb81d303b221ac24d87ff145e32946008781004a091c00080491a66045c71145038c521ac2275c04b239912fe3439192847b1184281419f8b6616a436284c2815f257410a8a18815b1d546d8406f8c421ac2001c99b09d639c46fd806f1cca02b40268e4f056e01046f48027047a1ec43da87830efe067c7378e6b093a11bc057800300e1067e026804b08ea37ec7388e4f056e386c1da83c7059a16cc2d083c3097a39ac8b2849d0a0a39cc1a0831d198d02b60208de91cda02b42368e6a815b01046f4804b1c3639b40cf804d1c9e1ebc11e406f89d637ec738899b0c7e127c25f82b71c9e00fc6f48bc30092386c01f8de9004e11143fc87ff0f061e043fe806f00062a6c05647fd8092386c01f8de9033238ea25fc5a10b6610f425f84eb1bf639c424f899b076a0f1c16687fd007e01246f48b5d198e091c63a4b5d9c3610f49c88bc319b51ff62d085b3087a12fc2758dfb1ce2127c4cd8027076a0f1c1668b5d1bd2393c24f863f047a1ed43fe84451787118c7354b5d83a62f4c01e8e1b1537077471d44eb89d63a8204dc09b015d13ae1da83c7059a266c72b938709d60ad42d985a1153612f46f9849d27252a6e27582b503a6010401e8b5d1c4239040ee8a9b01022f0a5aec5a10b66010425f82b5271513ae01385b3076a16841e18de7008200fc01e84bf1c02383c6fc8e091c1a19a4708938109d611ec8ed8085050e2d746ff833906fe331a275cdf71c0216842d78e0b0a1e13ac6714e119bee37e470083b50b420f0c2d78e11068214549c74e0990361ed43fe92411c1113462688444a70f380c9c385b30b4212f415a806b076a0f1c166939382062b4a9c8c1d317a616842d7811f022e338c5ae85730a1d451624f9144909f213c3fe8444a71f13b418e8cc8a71b45543e2538b893e31d40408ad2a7130d748ec537d8cda09ca745c46f1d15395e2d985a90985383e72b937d1c1d395e15882b51cad266e7338ea1076a0f1c16685b30b4212f470182b513364e1e24e8e94a70b022c9c1c681090126768c880709337075c0ec899b133a00929c0d381093a126470053819c12127c745537f81160a329bec2b31bf108060a982008fe7175c1f687f2a6f702ac0f3537984be0e3c148469d8d3a1a8c31a468d8e861a342da53778b7e4b2a9bad133008636b29b9c223044a2a0a9b8c17302f200929b6c4df0aca143a14fc29f05d54d6e350869b0c694c2637a86f90c694b5620985f702f60832966c6230c2e1c0a8bdc41302ce08226dec5f702d2082a69bc5f702d20832685c41302ee082266ec65723ca116406381f4995317942f38c4e991f118c7764c8384be0ba2431c0e9098d0bb62e186f10e92460451840b799062a3405b886305da4b7c8bd4afb80f20402518c4db0a8613ca431c21b043a2e02176cd8904322e4205bcc83151a02dc64792cd25aa2bec10e8b0905da33744318a3122664dac3804a3199ba218c69b86e1146202a405880bb26ce1d9c6de85df07e636b40898125004a32a403b87671b7a0df41e883251ace0be419187d10f7a4c6c89093191a1536b62ef930890c71b841e883eb02624cfc87d80a9018616642ce85df1b5a36f434b932510c61ef489092ed1a150bb657d92d5259a087466e83d116124db405480c31b5a4d6c9b78dbd0d2e4c9443187bd2242342c17685990b3a4bb2176c21d161202a405880bb26b64dbc6de80c31b5a4dc487d82ed026234da9b8c21d161202a40618dad26b64dbc6de869707a24c9443187bd2242342c1d7936587664da2890c3d105de4d92176c3d1264a218c3de88610f9e))) (q (q (ReplayFast.packedGroup 6 0x4fae0229268a7d301140218338a7cf1c343878de0a7cb47a49f1d1eb1bed4f866258b8902a2357a9efc68105254626004814284a303541284247848e46229eec5ed0812080a9edc3ed0df6175c3a94bd388122f4a92dc67909013ac675893da9c27094401f83389b6711747094b91972215842ac8db297232e7c2aa8b909d633ac492d53db9d62357a8fbc6c123ed4f66327864b067d479e2fa91e698d305540a88c68a7af124c3c2425186724f0c12853d584c60ba29e9c7110ead07fe3b781fe85d705dc0b8802484eb09d4175521f8bb61a9c90b468f87da4ca2051c0a30d1d396e72d921e9bab15646ea53d18d021b3a72dc7591cb54f3e36a912f0df94aee38792baa79b137c28a85110aca47c29e5c4e50b694f261bc870f217d3ab637d8eaca78f1e949e2c78f03554a369e1928d06714f0e19c86590679397e1808e5ea43f487c6d3537b822636b22c8c5eb0a864dea250c557087e13bc2c884a0a7830a2c149806122a14efe9d08baaa77b00f40a153bb8bb61a9c3a942cf859e0af28c8c13523214ee602e808ea76f17dc10853b5881e44b29d9cbfb27631d8460f53af8ec231ba9d6ccd527571d8467853a99a0a4e9e3b08d1aa74b171408c855909f14e8e2ea84b6835301ac0d453a18eb22eb29cfc3ff080e36029cec5f9221d4e6e38784db0a82056c28f5399859e0ae29cbc79f26094e56202840718dd4e4e0a681aa8d93464c3644a9d8e1e136c2f58a9ca5434a840d846c38b8a1b0a8dbd1b7001246929c8cdad06664dba9c7c16522694e2e2e283d30d8704640f242758d8609d4173432987820ca41645389823228c29c3c0110046050a9c0c3e90df21ab43a65325a64a1e9288cc3df22311a4634f86910c694dee26d8a9ca6ef1c2c6bd532786020d92992c78f035d4c164338748a0331d6468d419f833e0b1a803c20d00c644227add0071eb60b7480c52cb80be05fa961c67b0c694a962fa84c2a53f1bf41a0529b8cd61c6293bd30f146149ce3eb87948ef7059c939877aa37b17e410691bd221149ce1b3867304e60194104526d80be061292dc3791711491e3838756a48320543c6523780c209d288ac061222948a619782c6a23b150c88e521f8ec23792907c15106ad482e0a6820c9ccb176473251e98bda16128f3c85f0a61471e1e08340a38b090416551bd82be03c28d0c6ab05954666891814aa323091c19f5189826a0ce2287c0470a1d461e0de820c83ff1e8c0ff509f893e427a432c865096130162cc8c04a2ef0ee419c517582ca487a079c15f09c503c607980f085b70ea416d8354839715b40e5516b849204d419f515da2420b3e3de879a84970fa4352824b059d3ae6095813b00493ac61c0837716f50236340808c9d5b0fac8de4ea9a6e20832752c15503553a865d2815b16913a765bd8d7b02a6310274ac3050dbd1a4624986909d1b0c0c0124e8b998e0d02742c3fb07ee310273cc241051939c630d86170e3939be21c84c29cdb092c1654e6b808e116a137c06104dd399e05182a29ccb04fc0fa4de78bb2379a046c25f011a0a4272fc4130795396e3b38da89c1b0fac7064e5782b617ac10147ed8fda1efa72ac6b90d7a18d2729c237052539461f590fa9c9f17d42644e4585320b2271ac6bb0d7e18d2036c03500d9336e2dc932698eb11848c346458cae336a192c48d18e908fe322823e85db0f64176407d80fa0c92711c22126ed08062f582009c430f5c96544dd87d24c1202cc05923d10bfe21a84dc845b08b417f4df787b637da258c3df0961384e01c927680cf06d40334e1187ba4c92707c3ef254938362ec92c29c17103c42a4e0987ca07c21acc65506b11b6619586d88cef195c33b4e03809a496a700c3e724e537fe142929a9bf701348e34df9881e34da6fbc5c926f537ce2e4920f26f537ae2f985710c1537a60f99375019d379e87d81f3013a04f2699c5c302320f7c0f24ce384be471266ec4b7097616ac05485150226078266dc4530bba337263ad20b097131ce130828b05121b1402e82e89793030499f4b2982f648a254ed16b04052a261dd83af0591206e2f5815304051ed62fc87af81da44223bec411253d1dee0b3841306c912c62e581e6895b17740f9435b8d5e10ba1acc045058a09520f5c4ad096216d20a4c35b074a0d6203ac04303d601d40a446d982161b6233bc04b248d19d62ea848d0f0918a6109821b155108fe18e823e8c43018c07b45a9842a364a223c397051107f602e8c74804f009c6f781fd088e16cc2d487b4888f07542d985a903b2131463a80f686c703e4262419f8d560332013cea1033e009a12ec0192331096e111821d1651014610b8b2e805300a45448119153900a608f811d1505009e0358ea10052009c22e91f10c52009c0148ea108ba47c474684631d61009e0138e9c809f198c33b4027805201ac75081d51cae013c013802f005a00ac02884b504b901460e981d901a60b147288e170ca647c422d85070905013e74a804f04b61df4038800100aa01440298e131cb638d494b8e4506ba068473c425b9d4216cc0e985a90b4216bc0ec87f722aa111c1b19175092e096a223cea10b66074c2d485a10b5e076425a825b81a60a94162825a86c701ac0ea825d89021eba12dc81b1ca9013e0228043008e0754027877d00e2000402a805303163a147118e531cb6) (ReplayFast.packedGroup 6 0x535e2dc85e3146248443034ea9881e3aa2883c5cd0ac6441aa6ace2123d6206a09cc301071204e2365c67b0d95534e3af8aaca9a30f5c0f254cf8812081a9cdc5eb273502361c7808c995f086465754838802520a170c38f05c146461ca9190a3830f948e040f3825203ca6f5c5cd1bd508fe01a823e9c470f5c71143c7878e009c34983b5059907ee0e881fa85a3018c1684df387b637caa66c61d0d05532e240857e8617075c1854bc397861e8aa64c0ed0201531ea6388fb044222faa63c217043622e2a62c0d30036050aa61c225117542f610e90bca92f0f6c0f345e58bca179c61552c7875e0d9a528d2c7292d004e009800901a515162a2854f14a10c0e0938302a98317942f385e318d552fe32b845a9cd717942f38abc995f0fec40d45318bea14c2563cac70eb22b2222bc04708ad12d625a8e6a8d2316ec2dc8cae853b18d414e8690a97b125426254bb87720ebc19d54b98036003406754b7893e3c72a56c22f295952d62ef8752a96715cc24154b18b4e16c42614fb39f6607747a54e6587d63992314c5fb0c51397e0ea8e5e913322742668898a2d73ae487d46658ab632b2194c2d70cc909261f4824922d60ca419c54af887618bc31287190a7152b611982c8a9571d7c6c654a98caa1ac29a1d27f097549d658a84cd16190c0e2728302a49b4d0c9269274a94f455c22991670cae0cfa333c5df226602746f445378ca214dc35846658cca199aa52d49d08a9528e3268458a94305543878ff8950b04640d54a838b7e16ec2dc8c0c8c5318a45428221152d18a6314821715052fb63868beca93f2af410d8a9486530fa4194549d87d604ec02381ec8a07186c28144d1893218fc268452f84ee14ba5dac22f1769526e22b800f0c694fa69f480d29b0f156c6c35499817e0092932c61f0c5a1ac2181c30324c901be30b806e8a03060c088400b8016002407b44fd8a0213f2a4bc947042e2432963c21d044623da84fd09f216d2f0e3cb81e6976b08c41444b4196822f0c5fb4b41843a088c5dc425b87d24b1a028c25b00a2096c5a082211769096e112825a80a3086c02854958ca6114a735c6531cd54dce1dc83af06812e762af8b9c8f431e841014b9d8a8e2e72545d373154208845454d998a8e15446cc54938c9e48c2746c3eb03a644ac74683caa01b0b6416a900c960f15442ad8b068c47188c30b86fc895b030c25650bd84362332835d07720d60b5c85e548f8b7a16ec2dc8dc6a91b523ca4654918b360442a47c21b044a2acaa46ca85043a2a2a5cec5511739522e2f1851aa913176470746df8b361b7aa43c0ed1b795216076917aa90717ac0ad8206a90318bc30e8702a8ff104c3da43fd87fa0fec6375409839e047ca04925ca8fb101440d547b859a01249855479985a084c5af54778bae12ac3a754758dde50faa39d20f05f251343ec54718a9a054c9e3881aa8df2eb4a36cc6f0426307aa35c40328a51ebe2fc840f0f5d51a617c944ca64b074ca344e9d82a64c92634cc691d3951a62ef9198a8ab1004a2a54618cb21bfaa1cd46128723542a30c6e928c150f62ec81f29d4350f4a34863498d331a47505425825e07b2a0ad42528290c3612980150c360c329f7d3ef24d951a612e801f01ed519e08c8d449a9735145b985431a951b7636e830ca6231004988426d84da0da2959c3d70b8a4acaa32c1cf03a22ef29c7c5dd025e4e3a170c16105c1482e2fc920a9d5317dc7545463881e495a9e9c40327a5305608b8c14a8c31b9c6a2545f815244caa2ec2f9287d516e1e78322a71f031c0f752c9a5925122131c263280503c6078938f0049516626d843f09dd515e08e8a30a8a7514c8f454558f4a1f6c90754538f4a1f6ca28c70d241d513e20084091b01513614a83d50edd512e1f291b2a41f0be41b9920ea8930f643a454478f9a0c8aa22c3730645510e6d69375028d0c561f991b285771eec3b78315057551061f883caa58719fc961543f87ae4fc492e543d803a005c07b543b86e60d5aa1cc6ef1bb150de1ff92b89d4b1534752543587ae073c3e587d30fc61dd42c38e20a86744dc71053f387ae045c9f98e20a7c31aa49f6874ca39b2fec5c493e1022e3f1c8e68f76a82750cca098d2ca8670df41ba8d5ea39b47648e6521b8b32486a9bbc70d26ed0c2e3a0830b07950d6e1f8835aa7a717a49e95127a5aa368260ac11d1829090e893925c810b090c0428292a7e3047c9f840cd80760332a18c30706cd50be2079306a72714ec9c9542d87ee0ff46c0542b82a606aaa14c6751bb5509e34086d0a8070a2ca018290a84b0df41bf8b88a8231b84a0854238dde32daa10c5d70e9d507e3b08d04a83b34b4a0dc7611aa54bfe20592fe8ddb1b943768614a833047ca0bc6ef06455056696838116e5504e1bb8d22a8231a4c3a5540f8daa4b3438c540d8f9e1f22a05c3130571320e3608c82a78b4f143cc42e1860e338a051c2e1014550263ca87990fc61f3c99b540787160262a02c3b30849500e01f9366a8031d646a947918f221f4a9ffc2a707594ff618383caa7f70b249fcc04527ef193c12953f58c9e0b2a8f0c16f0bea47829a5c11f269549761eb85c5023e079272bc4011cad0136026925ca7e71e643e7831ea623056c2f583572622080a9f8d13706454fbe0068015011d4e5e2e583df272e12c29f6c2cd0592)) (q (ReplayFast.packedGroup 6 0x42ac13f865a806310dc861863704f200c485582870c2500c6018908706de107401cc099112d00c61b784372186196482c86470072095c31b8279210e0a2c20e82f30f8a45548be803121ba18ec7a042f385ea0bcc15882d51e8203e47b1465b8e6a436a32cc63704f20a1414090db0e6a42aa309c61321b518de22e86250c3a18dc34190da8c7703e436284c68c6f10dc861861388c243422d8c45d0b5b1894a6645a782a205544ad44d794ea1d6453d427984f2135a2a2c54514ce14fc52b44d79df610dc8688463218512e620a9108893f17c473744698be216d2212c1191efd09e613c8437084911262348ef8884b3bcc22f8ef884f3119c13c43c986020fa494443c5811211fa1b2c43727090cf621c85f901da131219bc49d206909e621b846d2181094e276844880b301643098698849f047408b8bcc847b32145e28119169d08ae0dc926c82730f9495f40ad8df604e204dc215043e2cea049c64122f901ce2e894ec800352c40398000811f169c2cf860c80e7196c21b8741045e3952026c56525010006047806b1d2e024c02680011d1201cc240809b1d46331c9378e0681373a240398e97011e01ac2408093009a000424c8ca480e7023c744802f1d2e024c026822f0c9e026c751863f093211143fc884d00e60a948fa80ad1d4d01ce7448e9701363a8c24c808f005e013431f84450fea20fc327843100021d0c3a0822f049e1e2400886350cd619b41158eaf1cba3aac03983311cf5023e74b8093045e023c3278e8901363a8c24c94b1015b1d0c3a086690c6a1cfc13c409b9d12193c74b8093009a00043a187410e7e08bc66386c51c0e3a9c24d82790c6a19ac33c80ad1d5d023e6f88e971d123a7c04d8ea3093200fc049804d00020edc2cf822f1cd208f470382531cba31d44bc8e1500ba023a129d4b10002094a11ec63b093e451411e8ea71086385204dce891d2e024c0268001198e0cdc70382a50066126c43587f90fee1e0c423809b1c2a08f4421885b1d4d08f6a77823c811f03e404e91a5011e009409290fa84571974334866b0cda3a9c7578e5d0d0a1b4c115876c866f1d0c39f94a884a716c42d3825284f329343ac8a4684a7210c262404f809e19e431a824d930e1d644c541a7996a1d646594195809249e2027ccad0eb232aa026c04d08ba013c8ab8df11d12118c74b404f809e169c04994f30cd2484a049c0010b62167c25c8cc7096d013e74f804d009d01c63148b5d1521013e8c18e96809b013402e8e32809b00fc22e8001012a013421b861d0c4a094c22e83b7078a0cdca7a804f23b63a7a026c45d000200fc04a83b7078a024c03881950099024e000845d007e024c0d3801b012a0edc1e2822f066e481c0e28279227a4a341264279800200fc22e80950b620f2404981a7066e07148ee83b7077e029c070842504f249349938e5d1cf639a47248e37068e106c64641a7800200fc22e83c50b5a08bc01281a700e31174000803f01260f241db8071066f3a2474d845f1d2d09e600083c9076e093412986550599069e8ee9207022106568ef804e80e3380c9749156809f481c0e2833c80030004027827b29e237c40388e9e80033a5c027827904f639ec74f80011d1253cc339872c8003013c1b28659032a3a8c13d8e9f253609e473d94f10e861cfc21e84810002125c24d86b1058a381a000c63b005e11143fc87ff101e1e0426b80010bf6062c0d3819d1d3648047124195809e09ec1b2865929e21d0c2d887410b3e1a4c0ca84b709023a2424c8a2f0d91065694d804f06ca09ec74f82791cf653cc32e863710921dfc0ca80011c6e062c0d3819d1d36389428283368cc71a4c368436586ca013c13c873286cb013c13d8e9e809f0d944ce804f23c61cbc730463986b2040a027d4f1009e267431c872f1be918e68f18364809f013c41f8845133a198c1b291e30e4618e47554723a5163a5a027c99d009e01c62378e96809f0d943a0873f28c22674391804f10921dfc747802f00e13a3e3918e88809f3a3c02751e38e821cfca3047239cd21c8c02a91e31d4d1c8e4ce836529e619bc3a0873f1d5e1c8c755946186625182719c5b10b4e13124cec36505063a7a1b2c36529e20a421b2c67b045e193c94d8e7b06ca53c43a1874129e618d4744802f133a53e4719872b1d5d38ce3a08e32933b1d0439f899d0e2e1c64295816f29fa3a6a4cece5d00aa3abc4ce8072a9fb069c477c8f50eb223ba94dd4f11be138ce295871686cb53c4148867b045e0f141df836529e20a44327929b0e861d0431a85a70b5a14e41e283bf06ca397475794fb06920d4471954fb93fe1c2c4f754f99d363a242338df0a5371d0494d47339cf61ccc755483580a220d4a7bd4f70432084c5fd54f79896087c5de54f59d2e1184744472d8e5a3abaa78c281050a53c474f54f38e861d0411784370cb618d2a78c7351cf553be3318e5c9d1f18ec31c8e8ea9db0f9c3a7517d856645f2a75d17d271b4e3417a54e987ca07b2338c6690ce20a32a73c119278a1b0aa72c5cf030d538e0438100a7d717cc207820ca41305442c28373278d45662469158a4070cc49f5484f80be00f490140c3818612ea038c05500e1127e24f8033109e4822a70d0572172537e18e8f9a8487090c211543d87ca50f28c4c015231153760f194dba27e181aa6cc3e70e99) (ReplayFast.packedGroup 6 0x187421b86c511f60a0c0ca86830aea15a42d388bf0c6629743ac8a628c67046447745a78032008c0bf86250c5e1c6432388ef042604642d3896b12b61c2c7b7404f8032007c13c80cf034a4c0c983840f0c4a22cc07b80f901321874027845d10b61b1447d82830d05013e00c801f04f2033c0d29303260e103c45980f701f2026445086c511f60a0c30e84d70c5e18cc315804e914310dc24080b7206d222600c801f04f2033c9819307081e189445980f7081645441dd809907c6183c30e8023002210dc16382cd02060a0421681950d8a071404a817f0ad222244508f0f1e3a3cf47a684ed0c8d228681b81dd1f512226312862f0e3210dc444849b21961c84864488991123ca43978f2a9113189431787191e2a3d241a894fa8dfb09e4067889705e6173426b81a50c561874008801f01a61ac431b861d0c5e1bf44568889114202ac34b88b98dce3d4231bc279019e183c312861d02060264368847b0c6d225e26b89350eb224ba32dc56b02fe52ba179c279030e033a0d2c65b112e196c13c80cf0c1e18943178437067a28ac45c81a50ad615c42ba8a170e2e0bcc3ac870b144a3a4474985f10ba2448a45cc65b067a252c51588b904f2033c3ca910517a6035c45948b984f2033c45c92d90eb22892459c4392319196e3b087671502135e13c932b019d0f16207913885e70bcc50243658a760f1426b42798ebe22cc13c83650c0a180419e896b11d2238c99194d9268a175ca4090ff25c6196c4ff436591d2238c99194d9268a24d42eb8a6329024b8c47a9387044204647be427991d222cc13c8a4d11ba133451c83651315237613c891f126a293449480ab11ba26b2494c2790022007c79f80d311bb1aa446e491f84ae2372488c3e1236523ee1f192c5260d11962a9846491d31dac3af8a2a84f309e447144b981d612e2471c75f11bb1d9454048d18936126479148bf9ef212647c148b9922226546fb8a0a8cb34dbc2848dac834b069432c88fa8d0b40bca5b904489fb0224080443b887210dc21d84ff09fa1a123ffc5bf0ffd169e2d389ef02a62512453c3d729cd21aea6d925c90b710dc426d0c10892434a424c6c302324a8241dc8091075211e22e857f00611ffe11087fe908b1a9c9914843823a48223ffc607227e388a1b0c36101311ff620294d48edb045c0d5465b8eca179c540893511ea05441bc85850f461e943cb878f1c4606ac4ef81190fe6298a31dd177084d135e2af854711c5095e9b786e126461aa499685df07e61874317801f1b5a04e46f4811322720264a2583f508160dbc9c891f90062095c4cc89b51472279c4e3894d07aa0a5439d82f903a24a4a12bc365078a0e72067c4d70cb6287412b8929019e382498a876c819f196c50e825712520f9430e862f09ae36b4899936f019e0264215939123f2102c018863b07391fe606080fe8feb17143c4c6ef223d1b4e2ef83f326464ca4369478387e21aa43a6477f87e24baa3b6d48126dd09e62ed82788da71aa46f44699a4ba4c3c279463b86ca28d212bc0990c76076c0118011086e095c0a081bf03861db212bc0990c76275c36989f705f21a6412b46d38716260a1b1c5d725f1095e04c836f0c76275c1eb836304ae1e0c19142578f9e21843e9877511d21b4c31d89d703b60d8c3c1877f04ae44647108a750b6e4d123bfc6d30c76275c1eb86930d5229d42e587488da702641b786d3137218ec4eb83d703b6073c1b1861d004600444d28255052a260c1cb838b028227dc17c83ff0efe1e0c19187cb0fa61f8c3ba85871c3a0ac40f44783886e10ec37086e90dde29d43428a568eff3864a06831e8da729ec969875914e919ce3548e448c774cc44c14363914e0d8c49481130ce618ec36988e886c71dfc3c481130ce623a452b811d13ae0fac21c8e5103da16641b1477f8ce623a4089877f125218ec369c11713ae1b4c26b477f82261874317843708761e0c52b85d90efe14523c4c113087610dc2ec85150c3a18bc3bfce0d0efd1e0e3c184370f1212044c187830d021e2633984e90afd1e0e21b876c819f004400f932d019e1e0635493228eff36b437f476d806211fc51a41f587e607d2399c38524a11cb62ee91308e470d4485946d3886e10ec37d86858bae1452339c6850ce51b2617c83750e1e4c4234cc39713051a1695689828ce7287432dc76114f519660d2894b043e22fa12bc2570cb223a410f942f143919661118221285e2342323c91f11ba087c1098a11285e255a31dca57023223a22d8c34103860cea232c221023253721e2c437078909e621c843726c506960d288d1042624420d2c219042a22e20aec40f250d00e61dd82c6806300c401c863b08ca117c869403984f200c401c845f0c8e16c201cc45d0c4a1874341815d04f20a1c01c8279010e10dc13c8287213a0574018902d034a02644684647850e1cdc8544637850e1a0a2a2c545083f107c21090728a8b407c20e901082bb00c413c854508ca117c869815d050e18da0aec0310a8a119422f90d302ba18de854841f206d151621b803104f218ec323863702bb004400c827908ba00c4312861d086e46d40ae91db246214d4289860f0a89191e31d8437050e18de31b841d20f918ee21b90c508d6430231bc4372139184e158939685e7282c21f8a1084af531c3fe403184f218dc018906d04fa)))) (q (q (q (ReplayFast.packedGroup 6 0x22144408397220221d437f8553022e3c4c7c582b11f2d184e1f283e10c3e18c4117879d10ca23f44b8898512da1bfc374861290cb0f9404c8b5d00d60f941f083cd0832187c00780210c6208bc1b78287072e0e2c88086ff10ca22344ec898f118e26fc04589c50ac221244e58613165a12c43cc878f035e05543b2872f139e274c2b19048965b08bc80182b12025184e80d86132009219630f86310dfe08bc4328b2d20363e1c802811705624e5c4754b2d846208bc2a98a35022e3dd47b98f711f020ac4785926101f23d4a432ca311f0e1cbc7c0479d87ca0f841e684190c3e08c400780210c6208bc5968289051a111c88086ff16ba21943ce888d167621d25aec92b16831d64498486588322d744328b4096bb23ac59d89d89683172c20c8749146a2cec59ec75913b52cee118822f1da2045c7ba8f731f06015436283291f092cb61f283e1079a220447e8971130a172c596879f10ce1ba4a244b2d930a172c3ce81e6888f08c41178446953b53949324a818dd224aa528c00f002e00740e980cb000522a64e986e914e1154e45486e9111910962a98424815f2944057892494eb29d44634a7b94f60894110890c94f7249410f8a1894eb047c45a419f87c6003c119822f003a067ca564a67822e246a233c4672071298e0438bb494bb1c445084a578dc20c8a526c119023a24124cac5eb02a62652523cec11f52118c7d24a4185ae1d5a51ec1d30e7e0fcc8954a2194421d8453e4a39931e1ba44d34a35918e1ba44754a31931e230c08b8900945f1d844c44a2b92e228963748984943b27643778a58942f1b9c4e54a1185f250ea505c37128b92816592870d15e927fe2fa91ce93ef4f1488c49ef82b60dd43878401222527a62a08a9c93cf1ce42e187e493bf17cc4a649d781da44d24e3c41501d608224dcc555087e170427c44a18b8212824dac64b0fa9260e1f285d31fae260c87d49ad8bf22696884900711d1267637784f293074fac0088e0a8a7b28c44c1881a897f14f426d8607242213ca107c299041e0b9c89484bf058d13ae28884eb0a1926662e8860a932b08641fd898ba78e080a4c3c3ed0e9d1a662e2811f0d3116460a985909307205c3d2497986960d1c833496b9fc60d247e9495b90be4752008c09d008600424abd10912a70ebc0f9414b8cde4504343814a884b0884212494d8b9e18323d0c16102d602d219ac5e70f42181a161c04505860cd49b3494b808e12d422d86570ea50046008910a928b004475449358022526a497c01122d50a76008829c92530044746491f802251da48cc0111d710bae00882ea81e300440784915802245d247ac0111ca923be00891bc91d300446f3469f80221a7a471c0111c6923760089370826f004409b48d780224d6a34ec0110d3922fe0089308827b004409e48b3802244f2168c01105a122b600891a2914300448c944ab802212aa0a5c011029518d60088634804b0044012489d8506524a31dc3e10c7522663a384ed1b8d225e024911a88cf3b54233902c91131d844de485b8cb2183a42bc507036e457a423cbeb097a115237ec04108a9196e0088bb525850186030827f240d191e336827f246d10ee21d947917a918de63f8377190118ce30b87168c5f4d5c96e8d388c57137c2b1850c8c4b04640f1461d87be02ac99a45ad87820ecc19c40b5802202d4a4c45a9802202ec42b424f849e2d441be8b4e849f0dfc1c08c80847b093c11e45a796762d4410a8b2a897f004432a84be89af00348eb44b98ebe1dac6cb449f968231742d48c0e887710ec5d98221167910ee10b821b165910e61c49266886f02ac78d43b781d645ea0d2c817100d033e2ba860e802300440d280ce86cb1054954433d8bee12e2067c8e9019d095e06b8256858b0b147b042f3a1ee41c416b909a858b419c16e909884af40347ad401981820b1a008c1a5019e238c00880190d521b32018c3db0d85007e204881a802300440d280cf265a238a008c1a5019e006431586250c3a10e400882c51132130c8d684c7067a17d406b83b7003e1ac41f382570e9e0bcc0188999145e28e405b894d122a4f8c5e942f3a3b64ab42be42c585e6435404c81a5019e18ac30e86b1086e00441b2803105e6009c1628397108e15f42fa843a886f00442d683b686cb1d7c51c42f38d26007e00c86cc8023004412b83648023004400f80d3086e0bcc1db847b020510de00c84c70872130c2fc862b0c4a18743178ea1034a033c96988e2876f006436742f386ca10dc23f80190c56189430e84390c5e130c26385f90e3e0bcc9698ea086cb0064315861d0d621b32179c0190872130c2fc92a5235a10dc23f81a5019e022442894c706ca40e2162c73f034a238c067427988de3bca0d2c019093d013e2f980238826083200cc279019e4b7c13c80cf29ca0694027891909ae09e4067860f0d66008c00c8011003e0b1417985990b9a28f41db80d3260e50bc2058a4d12a622cc4f480d72672196c52043b784f2033c04c836f148e0f7c307853b0c561874081863700d6071435888d7285e21241098952858b013c44e424d876e10aa027c89709ae09e406781a50c4a006400f82f30b9a1bf49819307081e102c8a888b301ee222407c804f0da20b14146824c809f225c37e81a504f2033c17985cd1112013c983840b081e026426b860f0c4a) (ReplayFast.packedGroup 6 0x1541fa89710e76074417c932b05610efe4d3946913b10ef63318055056a1e8c20585af109647a41df83bc8b5f01541fa840b0b6618ac0c385d113f10ad615a873b03a2015420583f50b5e2184995879c90c34cac4ec45af8c3e18c443089d913a6086c10b88c70b5e2412430c73b03a2015420583f510960be4158d44d0561212e3af89f28f3b269ca3489f8856b0ad4331c9d90ebe4cac4e942b580aa102c1fa861f0c620ad42d9862b13f2232c03982130e06216c484462b8fb21c34907932b11d516ce02a840b0b661f644f792ad0c1e15ac4be45b38c3e18c44fc807325c21c0a15ac2b5077f1d7c1df45af9c1212de381936e877f4ab44bf42b58fb20ad4a2883bd8ebe239215ac9f30436232a158c75f134107ae0f580550dc201cc1d782b10e9e175c3af89db0dde297a158c6e113a61bbca108a5283d71b8402a840d0816103c1fa8a3903720ac493282b514fa27644b189f913761cec17c81d1289a1f643af89ef115207ac53442b58dd22cf20f5c5d5077e0ef426f862b0bde07aa158c40f0816103425b81b907ea0efc1de82b5056216bc454875f0dd2276a2d7d1b123da4c842f884fb0965144e3af88a8856b0ad415844b7837217542e688a9056a11e63af8a7c856b18c43138719056a1a5c87483138dd2276c38689be856b1ba44e442b194fa27644b189f913761cec1ea81d10bda0be438682950fd621cc126c75703bf1acc36641438eb229da065c70d13f10156126800f0466005c11a801d00aa0f9c51e83cb004e000c349842f01a5015602a8313013221840a183e107ca032c313861f0cc60a1c341847b0c1e0ac2065c3130132050c1f283e10f3a218402a86930c4e187c31881c5072e1bfc06581b90a2611e436840cb8c3e18c437f86930c4e003c117801d056a032c04486830da1050e430809906260154349861f001e08cc00b8631046a00741e585af0b42074c2d9800314a2034c25b81430f3a1bfc0ef81c50112212c22c41df845e220430f86310dfe074c3ce801703aa00840ef88b902fe219451a48b9871628aa440ce39056638ea432c8650566385c0c68e2a90cb386c0c68e2c8287187c0078017004218c411a822f07220e4c04a844b02864a7a430c9a70eb226a23cec00f004206fc0a042b58f3a0adc15a904e8f3b3c9c1598f3086270154215809907ca0f8418985a2856300840078141045e23f44b888c112fe045c49082b08b4726143ac89888627187c00780210c62111c1c591010dfe106411783130b4628c43ce901b056640123cec22f10c21e7476f486185663ba43cec1990c2723ac3ac88f08b473e2c7cb8ec50c820acc01694ea8627005c010822f147228d43a389d912561bbc08b8a590562168c1098a7112c6474c0c293ea85633dd41598f7083bf00840e9800f028208bc7398e271cb20acc51841b9943a1ba450b4055804e44ac0dc861307ca0f841e68055088e25c422388fd144a02641c6844706de261444089730b960be43a4885d10c21f5c3e7934b12f61ebc49b821713de25fc8e9897c80ab184c04c83e507c218b430f800f004218c40a081df0dfe015448288b5150223f41c582b113be1ac47de81991e110ac648488b5002e00840bf88f702a23b340cc8f6c80ab0f840ef802107ca003c0a0861301320dbc1e68419002e1e741c5805511720c4c15888eb146a232c2e5874905f2217443087d70f9e4d2c46c91d3030a237c9f589ef11750ac654e81170c3e18c437f800f003a3ef47ca88650562246a45cc61f0c621bfc010800f028218b400b801d13b2263c4638213127e4fac4ef81850d62034c4e49107015622e44e540558042003c0a0862d0c3e08bc00e80550426240449f898f13be1ac406989c901563c9202ac231045e0a3430f86310dfe28d4825905f1dbe413c02a86c506524182480c61f0c621bfc11781171f163e2443292648f3b0f844b8898512da25dc46041df8c2602641b783e507c20f343ce838b03be274c47288a9124a29c44f981170b960be4964479d87ca24844bf45a3946a088454041b9804e44ac30983e507c2189c30f80990f3a06e4143868308f60224307897f03bf077c11087651255077e3b288ea8373009c89583e107ca184c1e680990f3a077c480896d06de18b4313861f0c621bfc4c88089037e06e40e2935511fa26144b985cb05f21ba43a4885d10c21f5c3e7934b12f6144c49a884b0b46137c106897d13de24da4c8c921118223f44c2897f12ef084c08b85cb0dd224dc30e89df12ed2486460822111f924061f089d912020714307876513a524061f083e51201077e013912b07c20f9430980990f3a0dbc20c800f0042021c1c5910103be240648288c704261ebc49f41df8c3e18c437f802722560f34316822f0626077c4808a351502219408b86b11f112406117905a862724044d38a311322172c17c86e92591077e316861f001e00740ef8a35063a0c4c1588a8110ca1ac448dc0d31e21219610982211152277c374896286271cbc7c941df8c3e18c437f802722560f34846861f0c621bfc118800f0466007415382b11e8e03e406982e710f20c4c43288b511d6232c46281cf03be1ce41ff87eb260921e67dc8f8d24c23d52432c627002e00843188117023a0634484891b0baa1b449e6818512421c74929479d8c3e003c0108631045e00740658879111a)) (q (ReplayFast.packedGroup 6 0x168c00e83e3110a08bc11982c9088e18ac2d78231001e005c010838b072205fc0a0886102860a34362861f0c621bfc3138719046206e41798755077a3efc0c68ffc8287187c31883910dfe111c007802102820e2c49e8231050e03e407b81b903fe21e40d98841028611e453841b983722104289462b923650bc00e45af877e16bc31549358b4608c4117894e8b5f08542d7893f1269253e43e93170b1d250e2e6857a927f17cc8e545a38b4628bc4ba87c9003924f6119822f23fe0072497c3ed0e05239649788e512b9246e48d8a2091cb24ac85e821911c924e61f584ac926f24d4158c2b1143123464688f1a926b1dac3b08a76926302ac8ae8df6925f42f4a61492b928e42f450c487d90fa021c2c743378d0a234419b41438eca050a48dc3bf1235249617c876e819729f431386310e32032c82049218e2e1c2c820491b8eb2289a486c41510c912de30f8631262a4c7425b4245848a3912484c5db0ea5241618393489207010423b81c524e124062e2811f09e51386270915891fb0fcca5a48f78c9619243a548f1871a1c6a44bc20b041216644a945a7866249a20c2c00d001206121e3c1d711660f1a04dc5a7112e2ec404d8c24912f084c10c8bc6841f104414c82e704d21cfc1f8820f1166075c9fe420f87e21cfc2088299078e0c2410740c38d4e030a15ac401056918962e286248c3b172430e40018002225a3fac11f0fe9094e01b82528893118422448eb843e4e2a030c47b00c102b61f680ac91bf17b4a6748d987b6502215dc3d50575233639f91989197175466e48c78e7e4c92124c135049123161f5892e853b23d414e48c386f24aea460c3791d490b6e1ff82da91773834a5248b98802483a123c395048d22d692486749153102c89c488f89be1594298488d8bea47da348c88d0b7e16e44478691108a2f32447c88f111a16fc3b58845265a2f1a447c5bf0b762f2c5a98e090ed63262446c5bd0ebe3302442d2bf137a1d644dd47c987e21f22440c0c5234121d61d787b490cb1cfca20401987de00622c7c8650b1e21d243ec97511fa085449b487591ee086445a486592c224321a4c34914f62332430c9671262262410992ad11e1212e34993228fd70dc417c945a8f931aa4a56467387e219ca0cfc19f00391e762b491728cc70ccc1cd462b8ec224c22d9c3d30b9207922d7c76112cd163e10f821511750efe3b0876714f90ef638688ca869f15a4307434994f622d411188e48673179c2c242c585de108a15ac15b13d10ac63af8a26855f05440f541f58a9a26520f5c55929cd06ce0d98a7511b106ce5268a67139501562ef81f4803b07ac00e8055081a102c20783f5075e189c00b80210c621c6415a89a9137a06cc15792e302fd0abe11882b1072226220d9c96703a20a541188235045e26244578391176a111c045833900d606cc4788a37022605441bc85611faa3f447f58e31035a0d3c157878f0f910ad631880550816189c38c81eb003a103420783f50462005c010809907220e4c0bf82b5126e17b44b788c10e1a05447ed82d505ae440a15ac93711821c340a88fe285630ac415a896b1fb90ad61a8897920c50ac683d89791fc506ce00b8021036605fa0f5c01d00aa102c998897281ef1d64425807313f1007607b801d131103de02a840b01ee00744fe40f781ee00763ac801c81ef03dc0e8801d0e7207ac02a840d07ea276c4d489bd07b20be414a83750fd61f2445788670f9e111c708832311e2292408b913b126107fe313861f0c621c6437f909b0462419400b802106a20d247f09079072e05fa07bc01d0e8a07ac02a840d0816103c1fa8939127e259c4a1893d01ee250c4b386270c3e18c438c86ff0e1a426a07bc2f9052a0f7443e844711760dcc07b870d02ad03de1ee87cb10ba0c8c7088117129e44ec47b401d83d60154206840b081e0fd400b8021003a24e44b1893f12ce250c49e829505f20f5449b92ad02fe22ec1b980f70e1a055c3e583230226045c6d688f682af1cec43487d70fc60d542c78a4081ef103c205894306e6259c39d82f907ea189c31887190e1a39d480e8fe30fc60634948401d803a29f407b8989088e22ba07bc055081a26f44d4829513b60f5420589fd05f207440f5840f07ea005c010817f11e2054407b82b101ae055c71481fe856310344de840b13fa23c40a88021002e103c0bf823102ae3f0c16a8f5682af23c4010821b042629dc498885b288503de20589fd11e20dcc0a88021002e103c0bf82f903a20fd471787e30f963f141918213022636b4498401d83d60154206801d01ee263415a89ba81ef0074158805508160fd4447873b03a2223444288750e1a51ca00ec2b100aa102c447863100aa102c313871903a217b415883bd081a005c00e840f01ee1cec1fa841904622234442870d06ea0be4a26886d0fb21d5c1ab83550d66055c19482c4877b015420692ad12dd0ac60f58055081a0ac44c689bb056a111c4b742b5881610344d889af05f20fd4462815106e60ad43ec92e6856b102c20689b106e60be41ea87cd0646044c08b8dad12050ac639d81d100aa102c1fa82b5077a0efc15885af0042102c00b840f02fe18c4313871907ea16cc463870d02a23f3a2d9c73b03a20be4a26945311850efe1df89f88563111c1de805508160ac42d7d32b1095111e04384468563) (ReplayFast.packedGroup 6 0x221a448c60f0ac6227c43d856b10ee04640ed88af08624fac96a852b02e62244458870d219646547d748d5915e17bc4a688d50f5e254246ac87b0c1e158c2f7894d14761714218853b086a15ac46a811909e220743cf82131a66246a43dc5ef123e4d8443d491f8bde4d84457860f0ac614ec46b891d11de1ebc99588f9126624b42f6863092374cac52249198b9e2eda38cc431086a1c62457c8d7122e22bc51149178bde472a48ac79f1bed23d651d8e0911a9128e05484a291df073c0e8887b121e1ebc47c469f8d3e24b42e48a448d3b10d434e48e98dde13d2472c4510049238e023910c91bb46144b448d78ec21d9c468d32b14fd16be2d79284919b17b43f3479d868a1e72463d26b09e118b62f586350ea232ba315c12501e1178631685e10c5625a22f0c5e1127e18ac46348c99a4e43ea463c76714fd23160e787e4917f11349b648bd8dde1a623cec71b0e224102315c7610bc31e74458862b0bc20f143ce875911551e762f087af0c551a762d788210a39178631689690c5a17843ac89648bc318b4315869d086210d42e880730f3a18344b4860f0dc225642f0870b0a7615bc2ba851b12aa22f4410881527491a76315862d0d3a22fc9958964917f0efc45bc3c512591a7634e862a9167202425448af8eb228a2449c75912d11a76316875912d20efc499462b94524cac511862b069e2852315c62d1292005c48781cf0c5617a42e185410d39149621a870b0a49222e2f684090e76074421a84330b921f9c43c879502a638844e846ff8bd6074421a84330a86279c37f4885886a1c44292487983a210d421985970f52080a3e4c7a50ee618d21fdd3dd04060fec51447a183a210d421985eb0a9a1f9437fc8210c691a7e2e585c7122d18b630781d10a7615a42b785750d3e238446d85eb0c5a23b4318c5c30d3918b62f581d1086a18c428d88210c5a17042e288d5108a22da34fc56f0ad214ec37f88150d3e17ac31a88290f5232bc3d087c910f22212444c11909e122162188a2900e61b8427a93a502264af449948798bd618d441487a9195e054c40a81d1086a10cc39d93dd0fca084c2e0887910fb282444a9359121d21e621880730dc213d408992bd265a245a3e4c5690ade1bfc40a869f0a7617ac31a88290f521dcc437815314c2102438588df0eae035c359889f0d9e11ec08047a18ad215bc37f88150d3e14ec2f5863510521ea465787a10f92218652d875914c11f260e884350866279c2e085c514462914496913b11551e862f5863510521ea4657881503a210c421a85af0e720e9c52d8a23103613c41098113257a24b234fc53b086210d4527869f14d61c6637385c309dd1a7e34f85c10b8a28fc42289228dff15bc2b4853b10421bfc2c08635149e17042e18a3f14d64cb450a876114d91bfe2b785690dfe17b42f58a6c8dff208429d81d1086a10cc31a8a4f0d3a29ac34f88130fce1cec536469f8a7610c421a84f1022604646d689228d3b10c421a84330e721b9c333d2c10fd118d621a81530a3918c638588f28c5b10cc21a89e711da174440a843109de1b843778987119118ae91d8a0e89f30f848cb44f589ea160c27c46279cb61dac72d87650ebe36aa30fd3db0df63a2a309ce2124e628422d7c433086a1f922d4c37706f20dd45b745a3a9764c9a2c7c3bd247a029a19bc33711a1154e09283bc8a2717cc158820c896f0fcc33344ab895612dc598811f171d12de08b811d180512ae5ef8b71023234d2007c00f1359083e007820e878f003c1e34011801e004223cc00f0f41052e007814a888f003c4d243bf801e260a1dec00f0b5102d600780b48693003c4a24313801e231214ec00f05390bce007891e85d7003c48c42d1801e231a158c00f05d503c600780f08517003c48a4257801e23d211ac00f11dd08ce00788cc8463003c474422f801e1a7a0ffc00f11c506e600788dc826f003c09b41b3801e235a0cfc00f0d3905fe00788be827b003c09e4143801e22ca07bc00f05a1032e00784aa8187003c31a4025801e0092057d1ef0e9d02460f681ef075e00862cc820c803b1a049bf400f801e03da00bc5f326c1003e2d180af001e007449f8936801f168c057800f002e12dc0654017803a4b7c472892a801f03dc05785a3001e007442d8936801f12dc1188021045e510c00793910511003e01084b7288636b489983f3003a08c40078017046a08bc9c8828b06761a048f28091018603e499186c505d2050c444823104ae3d6c20e8f5c828708c45068a07140226cc21f82571ebd03de2d180af0197246c00ec61f0c6200743e48099072e0e2c1c886ff28964c0c0658017004205fc318861f046608bc00e80190c5a189c75086ff0462222c2a981ff0286184c457815101ed050e7ac82d51fb103de3ac8962819703dc4fe40af8b4602bc0a1801d07c652b4349893d01521f24313863125fe02641c880cb0e3241045a08313272d050e05789370286246c3138631239617bc51389211425050e99583be82831c3c82040af8b4616bc05787c9003a050415887c9003a224c531838f13c20e544e082f9010e0dbc2e8810125e2035c5099313127e251a0a0c7c9003a0d2449f858e815f02bc0cf891a815f16bc2d18231045e18ac0a08947015e21f42c7893505120e544f0836f1382040417c80d72626329c50941418132))) (q (q (ReplayFast.packedGroup 6 0x16e4463400f801e23cc011875f11cd0e9e17684130bb2082488481710b4a0ef42c7842e85db0394685400f85da054c00788f902aa242c209920a801f0bb40aa8153001e0e9c3b5814d1292278c20ec41324ad0e9e0a9841c85db003c1d383fb05da1076a25875f12d10bb6176800f07f610d42f1851d1042201425184310a4a36b420e936f141e19642859030883b10d42f1851d10521e4c6d6811303564dd49b783f30862107442291a9202114963b58524894708942ff860509461496511875b1451128e21884332266128c43e44478d2e12a21fdc75f12650e9e21a85e30a3a20a43d481d10436080c1d3869d0b7616f410d93dd07f6292c9968a7e801f0bb4011892714aa003c53c442f827a1eda007c0231c1a275422389f5001e257c3168a1b08164522007c0231c1a275422389f5085e29cc1f98413001d111e2f484030e220554442837305f23612217c5f9004621ec1e0c3e5081e111a176c0230a4a1a7c411892712be1e84452802310fe290c2178a730b86221c2cc859f0782275417686970eba268ca178a1a878313a49408431086a0faca4e88bb23521fa440984f102260d040f683b9078202c480389288fd317a421a881f0a96147472181910fd1221e2e18023086210d42198e0f13461a5c17689d507d639440f98113015213c40d284a890ff008c2178a73114a44ec43dc75d143510be27483f310b644cc25a842e90b70fcc2ef894b00aa012c33b845b0ca623f23d0c0231046249c34f887b0f42216c2f4873b086210d42a5869d102613c40c690308f43146427487a090f710c4741485b8b82170c5218a7300464d6445248238ebe1a7a3f4ce9908ee37b23d0c0230af100862078021245d1a7e292893300461a7c3d0876514f11f7e01187c98ece286a3d0c965004629cca2586ff8ed6288a34fc431086a177c1f986350b72232440c880926461a4c34f884514951a7e218843328be12a231ac02314f1178608e88e88a4b008c21a843303a218b42f581530c6a1bfc41088290ee620543d4852504060e9c3f485b90b82249c50d8a7314860f949944525804610c410d892714e636b4089936f0dc213d21adc7af1161008e01185b7030d008e0c3835b0ba2008c411860f0a76008c46b85d311de21ea011c5e111ae174c47785d10c1e14ec011852514fe22c43d7869f12d117861ad8a6c804714941ad88d70bc210d42198a03142a14fc01188cf14521cec2f487a1129217cc96b89e30e22146c41080170c1a243c2db88c48f43074446b8a290a4a539450485c111211a7e2f586308047235c1ad8a150046243c0e785250b8a046421885e1140614fc21a84f1102628a42a5c43508661cec2f487e6804714941ad88d7142a1784501853f086210d40ed854b0046208440a84f10b82170c43e8a2280470d6c46b8a15145217a429285e1140614fc21a86350a3a25240a681550be6008a2a5c5d30a4a235c089811d1ca2270a292c52511ae28a429292df0a9624cc2e6843122e615c4479869f14fe01cc1e287f30a1214144b489dd0426045c7bc469f8b9a45cc2b888f306b629b439c85cb0f4223722d7c4350b5d152e5308525a5be216c29287c90d3e0d6c2f08435123a244c49188f90a961c2c28d88290eb21f7c49683e70fe6241c4f7890b25fe23fa42dc5250f920efc3ac88b68f93149446b8a0f121e235c3ac885b14451a7e1ad85e90bda248c1df89588b2f17a420487c910ed008e01189e28a4b165c0ed81cf0a4a152c43d94e526561a7a292c5e10a4a53945164879881221de109881a8b2f0d6c2928a3f149e0d6c46b8a150b2e25641e288228b2f46c41ad88d7142a15c447085970b964cb45354597842610242f681cf0e7610d4219859710f21e7c0a88e2113da43fc4e84525839e1cec1ad843508661724448887f110e0f8c2928a4f0b9a21dc4ac85ed0fca45cc3d1857111c2084c445858521fe27b243bc35b039e1724448887f110e0f8c2928a4f0b9a17cc43b860a8a4b22441ad85e110f614942a5854d029a234c9f580b70f3a1a2c4f2488786b617844cf8887132d22461ad88d70bc2280c50a88878a9621ea43fc5c9039e0d6c43f88870be64fac4cc814d0a4a208e3ac8a6a8a4b1cec21a84330bd2208c292488790fe17240e7873b0bc210d421988870bd221ec2cb854b0f3e02dc6fb488786b6490c527487f8b92073c39d835b086a10cc29d887710f6293c4ac85710bda23842cb8213122921ee39d8435086617a4385920c90ef14ec2e481cf06b64fac0a683a30f5e228a1d1c73b0bd21a721adc8af06b61ebc43b435b90f6183c2b583a306b6245c08c887e86b70e8c457887b06b61724307856b0ac6236c4aa811704262734530873b0bda102443c815121fe27aa1d1c8af10f60d6c2e481cf0c1e15ac2b1843508660e8c46d89550426298439d85ed08121f9c43c879502a253440f289eb139a0f3439943a390f60d6c2e4860f0ad614ec218843509e2204c40e879f122e21fc1d1889312c921fe476875911e50e8e43d835b0b92073c21a8433042634cc36183a30fce17b4468487790f60d6c2e481cf0c1e15ac2b1853b086210d4219889f10ee224408c887f09e2084c409881d0f3e1b0c1d188cd11610d6e43d860f0ad6158c29d8431086a235444d889f10ee171408c84f1103a1e7c448887f042634cc01888ab06b6) (ReplayFast.packedGroup 6 0x14441e089d50b3e27d401192ff1301167e20481d10e76008c17c870d11721f64a2692bf136d14460118431086a10cc52a8131118d05760118a6502ba14442d288e707020de41bf8a1b0b3e27d22d2c5df02ba008c2d2911713a91696011837d1436145695689808a23008c539802314ca05743ef851112be07442f6851511ce0de44fa837f0b3f43fc4ea45158046111e70484468a23008c6fc92d511ce0de44fa415d80460574251c76114350f0626f85d90a221bec9ed813f1cca47c428a415d804605744af85ed03a210c41e088e71c12128c5398dad2266167c81884b52645167e0e190208947008c223c63114a90f06011815d12be17b40e8873b086210d421983c10946229489d8dad29d2290c0988a73015203043f389a31006111a2c7c14d0a71128e8d383c1804605744af85ed02260f0452a813f13aa48244fa84a30a0e40941c589808947008c21889810716407a217c75914e50f060118431086a13a421783c109e110be2f681d10e76008c21a843310261f9c1e0c131227622920aec0230bee05740898761143600446fc840f14e60f04473820d14aa05342179241035510be21884350b8613c21d1c4b511f90576011815d143636b41a4c75d14e50576218815d29d202741a4804720590d6e0118a79094600841d1876b06b617642188a7f14524dbc0088e09265a25a4479821b245e196433b903086b71dac2518021074610c421a843314fe28a4530936f002216e4370896906b613bc0e885e71026391c3f340118bee057420791331b5a0044106435b885e23cc10d835b12d110be6d681131bf238244b48a6103a2179c21788b12276216c2ee45118bbe137c37d813f0aca1442272c5df01da082c4ab9375016206e2251c00f14d90e8e3b28634846b13940b9812b244d076633a88b503b2075c72080e911c9003e007802180460fec493400f80460084452800f00421dac44a92ad1105008611a800f00460084704931d229a07c49b583b1075e02ec05883a30946147452285bb14e5147601185bd0b8e290a251c0a9004610c421a8433094629cc521895f13461ce40e885eb0d2e1f9c40184a8894702a421a84330bc6128c0e886ff0e721da43f388030b49142e0b0816b0779128e2ff8964874703cc292828b041100860078235074600848998dad26ea02c409281310946142c4aa8525051629849168763141d142e6d69133022602a42188435086613c440c88090a1618b44a8450b9b5a44cc05893750c55128e6d6812502264dd40118431086a29544af84f10b3e204c53c89f5103e17a4388851a8263008c3338a550b82290a010c023004216dc2c08589291e445c2858a728043008c21884350042044c0978125026225945398a5b0b3e13c44fd881314fe207c388948a82630084092812f022610c421a843310c213c440c881d10121ddc09880a90182128c4a884471275128e06080b10152008c292828b245a17fc2d2851d148504c60988125025e044c011876512be27542cf83ef0de227d40da87eb2382286a1f7c525112d008601183ef14aa296c4aa802129d21da45074021817602c401085fe87df008c2518a731486257c1f780bb016214740108a1a87df008c2188435267e07b44ea83ef0de2268c27791811c2114760118431086602a405d80b101820a2c4d189c70d2e26dc25487ed2241128e251851d12ca163c05d80b10b5d163e43a81ec8a3b178c21a85ff267e1a74410851d029a02442c7469d886210d440a84ef0de21da44e145ff817602c42c785af8516275a251c431086653a405480bb0162030401089651276254434b84a9100e205c38c4021851600821d1c00f046a074425185af0cce17fc34f869d0f260e8c53f479382b64d1c4fd469d8b5e199c21884351b5a216c08984f10d3a204a34fc5ff046a003c2d786670946062c218843314b623d4899885b01521a74401862c8d3b17ac0e88435086617743f345ff846a003c2d785ff0ccf16e42dd8a3a8bff003c11a85af094617fc40188130dfe10c421a8433226636b4054811309e228ec316c84b095117fe25185eb03a210d4219854b0fce177442d8a7e8bbb10c474345af894617ac0e88023086210d42198a7314aa290c6d6885b0b82044c27888131d0e1f9a251c5eb03a2008c218843508661ce42519117267e2f242db80a90fce200c97185a50ed2268c2238a428b4b10c42198993088e2822251c7450e7217ac0e884350866142ca4784a30fce1a74409815b0e320f9434589ea8a17008c52a850b13a9149607285248b3f45ec176852581be0092251c1d10ed2149211ac00f108a128c11a458f8ed22522251ce090046189a11ac4a30b1e167c2d28955271e1da411a8a0e8b4b128c2c7859f0bc649549c787690b5e16942f1850b0de218143808eb28b5f1694721850a8b4b270c11a89408b3f259437f938f046b103c11a458f8946163c52d81d10b3e1cec53f459f8b72178c2188435086616bc3f388130e4213ba2c7c1d10bc6177439c85bd0d3a056c92a87390ed214941f2868b245e27ac089842e8a4b283c28589c28947008c5398023094617a453c44a38046177425187c88a171ce421884350866170c37886668947008c218843507ca382488b868b21f629544ea89f502260f6437882f909ea204c40e881f0eee147428d834b064510be21884350866)) (q (ReplayFast.packedGroup 6 0x1d946e948a58d0201362418481009a0a32451c7650ebe2eba184c40b0611227e2de85bb0ebe374a44dcb990eb22e6a44bc75f0eb922568a0874d0bae4b3218cc31929bd224e3778c648f0b1cfc2eb8784912319249fa45298b3214a2357c61b225d031e24686af018d16b612085ad2249222e0ba89048ce30a343389150910f45bc163488596fe2ddca2e8ba291074fec166447d88fa120c02094be90ff1af4117487d859a1954163487b8ada14c2435cd9f1a6214746b148658bf6189a430c7651a0d153e2df854f10d50c86190944890ab0be408b94448abb157419a483b8abe2e322a8c5511b3d208e6ad8d59087e355a40cc257242520462af8b9a900f1d7c6ee424ba38e092a119cdc902322e6a092c1250465200e6cf8d3124ba2ffa3f6c29912191fa62fd87e883af075c9e547e98afe1fa236bc6d70a711fa60a28b071efe00a60148aa7151e045c57447df873616a481247c990be14e23d0c06b03611e4e30c88fc8b531e4c2d487a08f6f05f40ba80248f430e041be8b6c8f2716a45bc837f1a3d1e068e48d2f0dce34aa3b8c6811cf1097638a871304b905b637384f2814f1674053416382da058a3b4c6a922511d762a8855f17451b6e2dc86da8e3f0c1c43246db8b763722363c6c70db61c6410b94d28e331d7c55e46ff8ebe2f020b1c16300491b6e36d92fd0df71d7c3b28b268ddb1d7c3b28c708db71dac3b2878116011b1ea17899a8d3f1d7c581469d8ebe2e32342c75f17fd199e3af8a948cb31d7c59c464588164c1a31ac75f183518c63af8d4e8c5b1d7c5d4462b802a00240a3410b8092095200dc01b0216497a30ad36706b223f22ffcb9d1baa2e922eec6f502fe095c92d84c70e3e01742618055092a0baa2d2c5bb0a9e10fc303883b0949167e3af8da48b2f1eec1e783f9052a502ca2644e7983649746eb41938ab2064a087c6db021e139a2a5cda50e1a357228ec2f906ea51d228acc910e1a32ea0f3c3d703cd144e1a48dde8953001c254451197da306a27dc7611bc50c263a08308801f003c37644f7801e1dc2254c00f1021128e0078614800f003c003444789f6456221acd651b7510ce8f68beb22a510c61f092be866f0cdc342442f890e12f21fdc5cb1c410e8e6bd871b27ce41021adc76506931d7c6f1433b8ba63f5c87d80430826144c04e885486634e4404c41f196421d6458f932b16421d7c58e41a38d260cec11b82be832f51542c24193823a2672098c7830d524e0437a8257053a19e436340c9877a5092063c5db0979008e32b8452801f04c40cb932d00461d7c525800f018e4d142eb80c90325003e0cb81310046003c10b83c512d1031e00780230b7e10c421986930d52031a0c9c0230ebe04c40cb932d29b24d1437085d703462984983819301320eec4ee833121f90326011875f0191068e00780230b7e10c421a8a4b14c226ac277930f1bed065e0cb87650045065e011875f14fd04c6011876b00461d7c51440c7935602ac6fb88b30f35008e0118a79018e128a097c0a9243d031e01180c70a2a239a063c131004629e400787af12be031c532854d0b2d031e007802302621ebc4af8213018e2954218812f0b9617245398a430e7e0762097c00f004604c43d7895f042629e40638a55025e1e5471089d50eb21fcc539413180462292063c023114a003c01180c711ce04642e28431086a04bc409855909e104be0118a79025e1ebc4af40c78046031c97189d4818f003c2e2802314f2073c377811f018e04c4409895f0a9637e45324193801e10d445e415d8a4a4422092c6892281031e0078431086a047c27b400f8046031c53c80c70046249c007812512be05741f9819303e2239c2a68a650022128a0c9c023018e249c0ae936f26461944092895f001e14ec52a85590a82239c532931525aa1c0ca0786d723a1057601180c7085d04960638023085e008c063892726de4c8c1f985df024a239c21887611436382488b91330d1612d44fa940f0e1a432a092c0c70046128c01180c7085e008c063892707ca003c2b08a330a9a29942ac8a550fe627544529489226604b44d183bd0b3e01ec4fa817d024904c62188435253204be0e8843508661cec4664125824a064c0cb8ed4824b3f240d18ec8818f0fec3af81250192003a010c3f3004219141d18054817302e40638024824b003c3b2875f024a4c7453f41258abe23ca064c55114c102460488dbd025e0494292409182d234dc6de809107720ebc07290fb29220ef2010c04b23ca2fac47e400f801e1d7c1ad400f86b60084007802314ca057406488e7088e286c45280230692008c2188435086636b48999375262a4c749809359022602a42a989d514aa290c09884f110322074404877709521a4c47e86e126ce1fac4fa807d1301111e011802106b6003c532815d004603244738df912be17b40e88e090e76111c5398dad02264cb42884447804603244738df912be17b40e884468193008c2d28a730bba286c06489a30a3a257c3d788a48a3b1cec0118431086a10cc0e885ed114a44ec521851d0d2e1f9c40184a901522144a7485d902261442064c0230bba286c39d80c9285e257c0e885ed114a522406093330a21177601183490b4b008c2d28a1b043222944af85af8bee13922d2cdad02260fcc2ef873b004600444af81d10bda2294707913b1346) (ReplayFast.packedGroup 6 0x1e9c1d688430e72201a033c52f052a10142f381d103ee235446b855d07aa16140a882f907ca17643d3854f075a04b404c922f26a238a41ce806725962292297c4050bce17ec20590ff2292228c46a88d30aba37dc44b87950ffe4414266820504064d4406b814d098e479c0d4871304ae19f436886532996022c45a40699146052c3af806911160f841af852f11b6452406083bb013248a4a7448db8bce234c46b88970b0a05443d2878f0eca0de45428ddc8ee31d945f8452f89be10142f388d70b0a05443d2854f0f1e4d442b2855f06f206bc035852f0ee222d2445c06911aa0d7c1f1888b112e236c469914901820eec04c8533058e0a0408148db8bce045c90488d78eca360a445d4890abb234c2ae88d480d310142f3840b21fe452445188d311aa15747108117112e05143ca8799111644143c782050406035c0a681a900d20d7e3b28cf280d3102c1f1842706de06c4035835f00d123563b28d5491a71d94610455d880a179c7108795220a080c0a6888f0abe4d4426687fe8a9f13342ae453387ca030400c947b29d113ae266854e828f4dbc2ef85f5229213ac118922f081602649ba857f0666051c8df940f0a652346203873b28d1099e99186a125fa01249b7869b01960f948a4840b013244cc096839d077a19ec13380790519028e05190f91ccd233e8a0874f0d361a8437a817f1193095c28648c7877644e2462c6e129b122fe06b921c90d7157c5a647858abe2daa3a1c6a51cd91b7634986cc80d303f403481428ce32fcc6fb8cd08a1b19e436744eb8bbe48bc118937509d50cae1bf876c83730f6c055829507ce16ec08c819319b613c461e86e1093243fc3a7874d057e46b490e823718561b14074808b0ce105ee26f91d5111e175c1f3873f03aa103c0b9817b0f0a1d0c24a82a303720f2c226886b0dba0cac28648b786121c0a448caad01562b6a435c5d7117d0d361a683ac8aaf155c46440c9801a032230fc3ed0c3d048601b8120897f178c25f485587ae215230ac0450c2917862ac85e089f3102c27c479d8a321e72270c74109c120ee201883a8ed30fc43b4427d84fa240a129c64304a516e61c8870082af101c0ab44bf8b7212fa42fc54929ad20ee0aa8a5c847b062c11e47fd84261ff23e4c21329a90b461f982d08daf0fc4354875288cb1bcc37b88b682971dac0a5886483db102442f414b83da11940a586d7016e13344488b828daf11940a58051291a08c49ba8dad09d717d41f9936f26460f049668619036646fc16886d684630fcc2ef81d30e8623141f988630462131a0d4c5f50f91052e0a5875f1b2d052e2328ca90bea052c3638add16062acc567840710be1e546fb88c71541052e0f684cd295613ac34e875f26de074c2ef93230d420f0418685ab07e617d42328ca90bf63424627883b080a052c06b80e9040a1e943c782311a620dfc6cf8703023a1b542c781aa82970f0469893230d360fcc2ef84c7119e1af40a586c5029a0bcc4ad820310b6367c3d294cb023a1e3c0d443c1a6461a6c35085df0efe4dbc2fa83c110b61772275c1ed099a52ac3af84ea90bf17d48828869040a080c06b814d098e217c35992470a71200e06b814d0d1b487446744eb88ca1a746548d09189e20ec34684df0bae1fcc44785650fbe392c27591d48d1b10145ff8d9f02321a3406b82050f461e5c6fb880302623362346d21d098e1ae435e88bb028a3dea232c68d10d62e0c110846490d71a342fb81ed099a21ac3638a8b118f1b4c25b94bc90d717dc07685af13ae231c262849510d5231e5c0822117e921ae080808303711a3625c899b03da1334a5580ed165216bc34e85f703aa4874263885f0efe1a3435e88bb0ebe0e6c6848bff1ac620ec66c83791bee1e5443588c70aca39fa45dc3ed02fe1d3a435c86b17fd119657e85af17ed07b63b584e50ed621940f684650ebe22ea275c4eb0e2a1d0c06548bb9b2e16ec20285e710760cd4303814d106e20e48828797040a035c45d85df07e6233e2fa84c710be052c29c48bb97fe22ec466cdf719b11196232869e919310fc2f048c58d7a0bca45bc257098d11962fd86270ed61194272c75f1a110fbe2dd83ee88cb266c46285f703da03b42728b29097216ec34e868508ca1fcc2d4839b116e39f43ca875f118f073c6b18cd91a620ffc14a83db2571119625c869d0d0a1d7c2dd8cd91b3e37dc05581190f361e642328809102e16342c58cdb094e4874a0848c5933603b445dd21d0efd22de6fb8e2119890fbe0558464846b0fb437c874c8417046469541ed8ed607b209dc14301fd02ee2fb8235027602ec05885250372082a09dc5f7046a04ec1f781b90a4a029a34fc75f189d07b62fd86270ebe1a7c34e822104362ffc2d78c4e82770fac09d81ec9123086c62440a7a2120eec053895680930954024804500a90c362fa878525a109d618682748a632244368452f8bea14bc29846c793361b1c1b186fa8fd3157c54a46c793361fa4971899b0fd20f8c34586c70df64bf43af8b1b15de2ab428e8af88fd3266c1f1930701320eec3f493310df61aa445b82cc8fd3266c98383bb07c61b1c37d92fd0d524f84a1387e880db2a5455e8b1b15de210c57c405380a6063c03647438e864f5a45bc6a90f06480c87e48b58ebe1d9466048b382c621ea458c8ad058d22be2c28d009157))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10a6a4484290af21c6c0c190411f9605540a9870b18891806074860088530304a748113081610a41b787a1020519c61bc83d505f20474a0b462982861da2312c67f0d61188604581028c0301ec08045fd8bea14e22eec75f185d163635f93d48acb1d7c2a7c76b19450eb63af876b19b10d7e3af835e801f0eb44cd83ad001e103489c86fa8a5f1924358450d8d7e1432135c26b05d113e607080e7004912de0608768846703bc2fa92ed01fe040424a8232894f1d7c3b58c4e894323345ff44658ed62ffa1f7c0ef190504b61f2943d025a0ef21e0c75f18410eb6007834d81de48aa186c22104362f02184ce211bee333217fc837107244143cb85851c423492151c40d053f03bc14bc6c1053e03fc08082338076034a0d4c1a9168a085c59941a98442086c5dc414b84360884050c765177d01b63af8b6a801f052c03683c500da003c2fd81a9046618a43638831096e1b4c2ef932326de44cc05086a10e7e17d48b885b504ae492a119c1a9029601b400785fb028e028e3af80a284530f9c3c186a9059a0b2490182830da106a600781a90ebe527a0d4c00f029601b42fd814702f7088410d86fe80db052c03681258f5e1bea036c06d001d028e59c8217169901b6451821b0dd9019e6fb84cd29b5003e007806d0b76019a036c75f1a25019e00780670ebe2b82033c00f0022052c2fd83c5028e00441f3875f16d61e145ee8c330bce019c2668d0f00da330c6fb8795220a161468092ff18f901b635486d10d0231f2033c5e70c0e1ffc41b8cfb220a43fc45740118eca1d7c68e400f801e00442dd875f16290046008800f00da1fcc0a5826700cd01b63af86da80cf003c2dd85bf00ab1d7c6094011913e003e3af800f162a052c3af800f00ce08a41f386c7152a015493a85fd0c02028c55681d30bbe0044991936f07821a6c350830d092a0a8c09288b700d90496447862108c9028e2fa829507ce1cfc0e781db015637dc1ed80d10f2a1dd4882802d157a07542078125163605ec57c83ff06f2539c0a6821101460f2c17b8e05075905ee0ea85f51652028c72f83cb15de0bdc1bf9474824b15940bd402d880a00b202ac14b0ebe003c033822904662ab40088abd080a4c8c3508693029600447358abd26de177c0e98a9507ce1cfc3f48607066a20dc41c814d02a24414402881515f2081406b812500aa02a404f84a709f2121c18641258bea4dbc37093230d421a6c34985df03a61cfc36381130cee119458d84a119b62c3426c85dd0b6a06a49668124846702ac6fb879b0f321e5c404881710722a543f486070b1a162c2538693268a53642eb86e11636046466d42298d8e2b6a033c6fb001f1d7c0078b9b00ce052c1e28c610bce10144088229182645242058dad013235d4089836f02a2262a114c75f00ce003c408814b078a31842f3840517360f9c1148233052e43fc6ba82df82a20de44c542979b92350c28e820284530f9c3f98d43022e4824101cd7525fe32d20dcd0ff1ae906be98d82ce801f052c03383c50ebe17ec0078b4d10d606c461781af028e2f020d7c3c51bee02ac3ca879b0f321dd43e087bd10121e3c3e78817035e30f43f990ff18ce311408c8379035606e41f7858d0b16129c66d8693118906e60a683c521fe31141ff87f318ce0f6c0e7829507ce133462c88cf0d1a46b406b81b90d66164c0fdc34d05bd06be1f381af18ce175c3a786e110aa01320d8c3c507ce4bf41b187830d5222ac5e08c67187a06be28e804d988a4bfc615400f8296019c1f3875f0bf6101400781af009a2d8c6fb81471671013697e804d167106be2f381b0809b179c1f383630f061aa402688ab16ed01365d181b124b9003e2f3814b00ce0f9c3af85fb001e07ec3f990ff0eba0a5c3d291050f1e20dc114860702a213341988c0b06f2233c90e81af235a01ac35c86bd252e05fc3a68bd10d8a01320fdc1fb080a179c2fd8203052e1e8c11481510a9e0bfc1338dad01321d74089836f13150bfe20285e703a22f645f48c0b0abe0a541ea8843032e0be45e88c190e521dbc34085651d6908a62fd8228852f1614114c14717e5080e1f3840b25fe45245e841fb880a4bf40fd90ff17e605442a78131181507ee97e836318321d742f38be9108622a45f9400f880a179c0a5806707ce1d7c45f800f0fe643fc3ae81fb0b0a05441bc87a313161e5c08c8df719d507ee0ed85e7036219c2007c5e707ce003c0fd8ccd0a5e34920fdc4050bce38840d8c795220a00b610288030405003e1f392ff19160f9c205842706de10142f3873f0a32045c71083d70f2a1e64882878f0f9e081410180d701b2036c0a7855f036201ac07e86250d26027c0138309079606cc17b865d28ea4fcc1918229005a1b9427b800f05fe1cf4244829703f518969a294d90bae189245fc14b00ce1d7c1b192f90f061aa43ae862511574e04452c6f51117095c36646258dc210142f388a51a92222c3d191050f2e205441b8625274a126c303488b880a222a452c5e71c42225e3ca9105111722fc102406780ce19f63af88aa859f37dc05582ce87bb0f7434b87391bee02ac3ca879b272e1f8c3de92b680cf052c03387af0dd901a63b28c4280cf228c0a5875f00d2019c2ecd331116915762f388d711a614be9f1858480cf14bc14a84050bce074446a88d700ce0f542c282f9112e) (ReplayFast.packedGroup 6 0x1b449ee92cd0c96053488f829d174a1b542fe43c1a77e0d2496993bf07822d24214c3c506910f065af93bf06922e5c1e08b730fe62e7c54890ff16f60ad45d28bad0bda051c59a8df7084b07b43ca43c196d210140e883c116f60dd417c8bad0e1a17b4468886d0f461f643ab8bd305ba0d521e0c3e725fe2d5a1a8c0ab273237da1a4cb89066b1d845d6431581da03fa185c56908fd0b8e1f8875327b64fb2130c29904c20b8c1858142848b0fc43568244861b0a64208871e85ff2cbc5c2811f16dd0b161b9817b82f63882150c2c51c41080e2c18778837305540a98c3e835306a45f0811d181906a608b81191a790156026875f054206a402682a100aa0bfc02684b90ebe013463082a1001e37341018d430fe6372415a81b884071d7c02682a100aa003c6e68c6107e61b2410142ff862a12e2150c04d0cf906a6112821b1b2e0f1463040518e7e4c04028831280ab015402684b9009a0f1433e4055854201340d484b90cfa0f9c02a830905fe1fcc3af8dc9056a1ccc6ba43098ebe318217fc1530a921d7c6a18e23058b045c1bf93c48543003c026875f1b990a5e02194c484a30f441fc82c4809b1dac026424b87d2092a0f7c37b0ed905ee08b93c482631d9467f41258b520e6c7e3405181d607ba026c051001e17ec092804d26de04c418a855f0b3e36b44cd916105621c6c331875f2792358a098c00f00a20494026936f0bf604c410d86031b5a129c8b091490816060c38d875f18d652846224131801e5304028804d0ebe05ec2538051001e167c2af8125009a4c8c34d936f0bf604c469887f302fe15e412884cd1b1a19e423e42519b3e4dbc370937b097d04c62dd837f0262367c08e878524821b92098d36f26461a6c2dd80cb04a213340988d8c84a3054c3038335106e10148828d090a9e080406b858c82f7003c092817b04a21fcc0f8871916360ad487f8af884a3003c09283f302f607c438c8aef0d922be497f8ac882f74dbc2ef800f0bf64524969922f0132102c8b086770abe4e440c1871b073a099c3158fcb20824b3439491512092402c340828706a2119c6b54131a6461a6c350830d26dd01360078051024a013409882210ebe0f145ff4131809a003c02881250ebe04c42a4817b17fe12842fc87990f1e205c4cd80ed04a234c41f687f31b3e136c08c8cdb0dc248743a74251822e0dfc46081ab1ac6053491a417b801e0f140924131878a167a026c17b001e01440928131009a129c3af84a10f2a4414100881b01ae0fd42028d09052e266a026c00f00a2049409885490bf60f9c3af804d1122034478f85790afa13a42eb845d268a1d3c34d91610a0a032c7858f1b0cba19e48b68f20809b04942fd804d0fe643fc2bc82510e360a845e08c19056a2fca150c5490b760a846fb87950f3244143c7881705fe319c622811911810bfe0a98e571ff235e439093888543177467582b519a1013609283e7298201345e08be90d920d245f9404d85fe13341f385490b760c243ca8799220a1e3c1e083db009a30f469d815310360fd4202842719f60dbc286936929ce0a841798d48809b0f9c08b837f11821b9402643c18bba333408b837f0dc90bfe1f385490b76181c41c87970dfe0c240a982ff06934bfc5e8430d8de6232406541318db6167c1f3875f19da306c6358df70f2a441419c8d7d25fe32ea092c125026106c61e0875b11a504962fd81250c4d04c61ad85490bf6189c1af86ed0436054c09881b11c1a15e487f84e683630d7c1ad81310ebe23541ea86ed06b6054c10d81d10bf6189c8a4813907ea102c008881b0306235c14a87a31c522492098c6ed043617ec313813107c206c4399855c8363086c3ad801f27c60f02098c21b0bf6189c2dd813111a6157446a8e21022e102c3fe879900221e3c37d86e526d20dbca0241318eb610241e087c90c3d014602881b10d524c8c0988221285e1a12098c00f00a20c340d8877f0bae2e743c186e10d524c8ca17875f17fe367c26d81190d32217c69884cd02623632186d42f0b3d06c62fd942f0c4d03561dd93e080a30d243bf85d70d524c8c00785fb173a15e421481b100a2129c0a98fcb09ae03543af8bff084a367a0d8c77f0bae003c2fd8579173a1aa4991875f061a06c43549323061a003c0a9864509cf060c7e544298b3e1aa499186db0efe175c2fd8579173a1e0c37094c10b764b4c3af8c1b18d6375c68b8119080a10a42668dbb0262353c0a284e71f6e1e6424c8817274910a619a87ff02a2353c87f8d7c8693003c1a442ff861a181c19a82ff08022fca1a4c5fb0c4e1d943d083c102721d943d083c10dda0d242a4821b0bf610a431347a18eca17ec31385bb26061bb41a481530a9217ec31394c1002210143fe88770f4a1dcc30f90ff0ebe360c38785228c3f1d7c46a44298022101440d87a50f1e10a437d4385870a493a09fc301027e399475683870c3d09461f0818309ae0c041c292ff04a11e4e1bf8ae28f0b1bbca2b475d8af23f2a39ec3d1079e333237fcbc11c4230f2372c549043650aa17fc8390f2e388417f8c3c8db7088410d8bba85631cfc8999375062602c415889c683df104c88482090b3207ba1d3c6bd0d9d07be17683a702e20ef441680fb007a07ba189d133016236b41f985df03a6104c17683bd027a0c4c00dc01b0d361e4a369c70f1889)) (q (ReplayFast.packedGroup 6 0x842303c39b00920a4a301d47f106901261f985df265e012214dc07d0536049a0bfc169026a1aa43c186cd0d7a1ae40bf941a8aab181c03f860289eb1aa4455878288534e6c3a89482839702240e54135854605a41f886a909ea1dfc2eb84290aaa1d846c08ddb026a31bc2ae87d30152202c16687f5077634dc6f045558f061b843bf85d7042a1d846c08a0b1bb513d60b482a308521dfc2cc910f275e1dfc2eb87830d5208543b08cbf0dc2376ca13811f24ba36fc3cc8555087e205c27a436da40a09cc1b6453fa59a4812214d301276105a61a68168875307341bb856d016e529c2144377838e14ac0e641a385ee0ea41f681a30e9904d609a8d808217021c1c7825f26f2071c144867f021508d62ef83f321f644cc2a98077263105a69d382a3046a05a43b08d53197e4c5460f83f919e20bbc6c083771be608541e78c6e894f08dc9ef416982d24eaa1e7c087299105a611a82a3094e1d846c082f905460fe4187829505de14fc10a8c6f0156076c0e783cf0aba376c2eb8169251e1a4c43a914082d3360465f80871bfa198c00981691b7a159c06f81370391198e9f3871b1ced129e3b083cf183e36042ef931d07e643ec8998ddb022602a42538615852a0bbc3e887bd10960af211ac2a30c2a198c11a93aa8cef4c7ca7180e327d108d63b08d5306020e2411a8c6f05da059c8bd84130ef6037c0438127038d08d61f68215046a24c2331d3ab0ec20fe41778663042a5214637466386fa37ca30ac2a30c2a0a8c32ed3b1262a506a30ad3b1061e177c1f990fb226618542a9807d15a108d63498235114a1d3229fd4131be5056e2f6815b27a64ce443780d70ee61c4426d851f0a7e13f46c446078f6a275c1dd815f02ca0a2c0a18ab48c07275c076815f02ca050c07d43718b9202aca4b87990f9e1dd41b882f9063e4ffc6f9460187ae50622fec2f92626035c08045dd87ae4acc37793f08b7736842c1d2b3261e1fd22bec0770049157609a9137256504d608f84a6824f049c09a8024851f0da4912828e894f1bbc3f543bf85362ad21a4c12700490cce66a80ab17f50cbe26d854111790a8e1a4819505461d6454a42a3a6562a4a0cac3c106920a8c0ca87af065e17bc8e5860f0ad202dc44d85ef0c1a174c8e9860f0ad211f48e58759174210fc199933116b10cce5d08b370e0205145ba86ef023e3e9a197cb9b0bde18342e991cb23a602641b78ba3175e2ce425383e3260e0eec2058b7f259e0efc5bb419587821ebc2ae834907824cac0ca857d0eb22e620cac60f108215ec30081870b364b7c04c83e3260e0ee41dd840b032a060c38d814302220514199832f1d2a0b2443f91ac8afb21040c392df0afa43fc8d692ef0d66035c30185830eb22e9a2c1c75926722df22bec75916ea2e9c5b08b370afa2e822aec3c10f5e0f042ae83488afb1fd498792b48abb2e6c0c388411746166c9958baf169a2ea496f80990c1e15ec3738601094e0f8c98383b90776102c0ca81830e362dfc0a1815b0e1e04448f98ffe894f0efc2ae416d89b605b21e0c3c1094e0d22286c0ed243904ee4eb80ed2992017c09d4429887e429a1e0c34905460f0449f84e687834cac96f87671696085459b4349a77e10a454893a106922eac89c8099077608a45d58b5f16920d245d685ed2272102c5bd809906de0fd49698b6903a21c341e08b5726622dcc46882f90a0321b43ec875705ae0d521e0c34916be02641e08b7307222d5a1e0c349175a44e42058b7b0e1a4b4c5b48295169217b439d809906de0fd40e88b9707aa234417c886d0fb21f8c1ab87570f7231a435981470d9a2cd43499340827705cc09d42c781d22bea151c3c10a1a0a8c16385008a5f061c36f82568a032a5496c85dc858f02641b79307081650bc96f92d90a5e180c1f1860f285e026498383b90776102c0c3859b032a02a496c92df06de14bc42083f50bda0b1c998858316b2225c25842c78b061d645ba8ba10a3a2df20cac2c7020603fc43e8ab5007e01749538281032a00942b485008a5f210459c8baf17461b9c44283bfa6622d6a151c50d07820a8c44d92d3077d0a8e28683c1077e0a8c5b192d30b750a8e28683c1077e0a8c969852f01ea180a297c3bf02724b4c2c18df70f2a44145e980d70be21b0426486cf0d9a124c29742a38a1a0f0454a83bf02720a8a1dfc3bf2656226a1dfc3bf0afa4cac2eec759152515f654a83bf8afa0efc2ee85fd0f5e180e3ac8b4a8bfb24fc8e58b3f0bde1e745a345dd8afa0efc96f932b0b0610242f692ef01ae08143d187971bee16ee3ac8b608b071d6459b43dd852a0f721dfc09916b60e442c183bf16ee2d345bf8b390a3a46142e68ba2877f0efc5a6458381320e442dd8b392656160c5d745bb8ba62ddc5bf860d0d9217bc5d4457d8afa02641c5840b22721d645ac458383a22d8c5b58b77052a10141ee457d8816452489c90ff108215765b18baf16ee2ce499d8ba28a9f19ac73886828a1b0f0428684a7971a4cac253450da656139e3b08767175d12fe37a81b2894f1d645c5447da92a45943684467836645021f5c3ed0e9e450437c86f503fe06cc367866d05d107ce1f58e5102560ef40f943c1a77e0d241e083c516921e0c354846711562dca233c7830dc20d8c5cf92f90b6e166c97e8b350d520c3c92e811f0f2a1e648828817175a) (ReplayFast.packedGroup 6 0x36a40b48dd08037006c1e28125185a04346678ccb265a0a8c0a38267087651ac6784147824a006c99682a3021a333c1e28c2d02a2332c1b98ce90ab2051c5ea843b114d051e00d932d054604946748559021a0f142ef922f26de510c678940f0212051a092c12500364cb415183e7078a04340c982630bae1d3c37082a717ca1c7c61c8d3f27ca354a153d46505460f5417c82a70e76100c15492bf0e1a164c14a87e30ef21f2c42a8bbc85530aa442a87cb0fa644143ba91e91bee3172153c2a328de307c153913710a9098e0c9932d05460f9c1e2826305562f9438f8c391a8a0ab61ed85968557100c39d946505460f541b982f905564afc3868593052a1f8c3bc87cb177a180463142ab85521a843ca8799220a1f3c8f488550dde318a154d46b1779098ea378d5306e616ba0c9d32d05460f148a485df245e04e49b7932304ce503c04c913326ea0fd408986e10d2646fc1b780a903260aa41318d4485530f5417c83230f961f443eb87bd02ae30c438688b882af0a5415e870d02ad05e62ff81788327354c68d8ddb1ba20f5417c82950ce217042ac8192824b006c99682a3078a04340928753265a4dbc6d68d8126ea0f141518267281e35dc8df82638ab2051e0a381798af24ddc6348ff8824b006c086932d1ae20a8c1f3812502f2175c9a2874f0d36032c649867b074d05e65f78df70f32205c3568d2307aa35dc15585590bc2155c1ce8849087a359c035868129961212092d32d1b02051c36d401ba75a50740bc8b8900362fec08b81cf021a357c092839b1b520aa4682833d04c50aa638684030e762fec08b81cf05f20dcc1ea829511a21f8c3ec87950f96230c1ab82f310aa36840a68d930dc217dc10683af2775098e6af8da90e1a100c39d82f906e61c6c6d0907b10760aa43ec4179803610940bc4231843e4ec20bcc1250036043419a839b06261d841bd8263057603ac9d882ad022e073c20a83f70bae0dc49db814d02e605e41d58231095b1a9c18f43ab85f20eac2c394350c261c8442a437185f21c6c9f38de11d022304154878c85770dec9d882ad05de4e9a097c12f05750c4e19a837b028a305470f82ab07ee0be47c793b111b21d846ed42ab982a05141ea8bef1aee1bbc2ac925d28ea21247ce87990eda01ac2bf87cf0d02394c19342a987aa1f3499b876e8463307c1b88dd0824b006c41a810d1d620e6c8e6810d003620d40928eb1073638fc71e873f066a403c09e82310cea3a14a3283d504c60be43f187950ec20a9e60f8df71ba1098e3b08d8084630aa415582a71e3240a41ac9000827b051460a8f7680374eb4582810d003644cc05893751b5a4dbc991869b04c646fc4eb401b87e608c425683c1021a012400d850907e612b41e09133016236b41cd8eb126de4c8c639914f027a503c1898d5f189636a40a8870d1fd5006e1f98231095a0f0400d85099852086464f401ba26602c46d6810d0736012420b801b027a01e414480650201006e6d683f303a61cfc00d944284c7032c09e867b00f2181a118c10d046250741f98509185214fc5688d5f28d636a2118d41d021a0fcc758839b0a1208c429f862b26de4c8c37b86f30d36030c33d8262824b31a40c181248c5716bc301c7611abe51ac62545af9bb631bc6c0811d0ab205443388791035514fe99481948a1316bc0a04231821a0e6c118936f26461bdc379869b018619ec3039403222a1b3a118c049021a0e6c9b792cd27821a045c8857f0fbd04364548231021a327a212c761175a087c60f431384324eba118cad1021b0fbca0a810d0626180c118431f816a0c7a104c41305da082436f80fe85e72fec19985c903d108c63b08cd51a5a2e246828bfb07aa045c11892d518960b446fb81e1025e364a168c5ed084908c66968bfb022e101c6d094711896104c284410d80920fcc25683c1226602c46d683130ec20bcc9ba8dad0bbe1cfc11885f5288646fc08681d709264dbc96682d10a710bce0288c4b07e6368438581530a9a14fc315826500f20a3433d93230d360bca29fcd2d027a470c6cd85790dde3fdc29f8ff88a1334b45fd8da10bd21c2c2a68203084705341fcc0ed0411080e08b81ab040605ea189cda9175a346c678873d1aa60dec3bd8c6f25aa378417783f90e7e0c4c60f821f022e37cc2a684230cfa3dd46e890170fe21a9c28385090f2e232a3bdc2ef07f21cfc10c84231c761fbc3f891050f2e1eec6578de1202a1dec60f85df07e644cc25682310152252c6e89121093240423bdcdf311d650a46e8467d828a19f460a8f748ef30be40e88c5511711db664382f919251d6e2ed92168ea731041098bee8ea30dcc356471f8e3e2dca2c9cbdb042630c20c9c7d30b2a202c2c981928e3f30e41098be48e3330a41098bce8dff021c88843a399aa2fec19981cf251d05061d186db0e3605046c0420384061e2a36fc17101691b6e38d937720811ae699092171bf601f405a44918b0a065c90487a30e4a1242356c37f1a451a860188df71b8919f62bc8d4b202d165e0a8837903d512ee3f98d9a89231f3442a42ad87ee0f4421187f1039e045c17c82ac88a31fd47968600863f12ec25e84510922009215dc797292e07842c38596855b1f343cb81e503c20c7c1918587056e0ab415d4663a8460c8a0fac38103e90dc610f81cf07a2045c1b842118b32))) (q (q (ReplayFast.packedGroup 6 0x22ea0a3c195027f538c092413797f60f6c14a840103a221b43b782f7193e0e5433b413587b60a542f6840100360fb46fb8795220a21a45e9875701ae1acc16c921b035d039621480d729c6327a056c0bf189602b407294f71b522fec6c98df70f2a441400f8da1025f17b40f640ad81ca02b46828411053d02b66c980e517f60ccc0ca801b015a366c1c483db1b52102439d830103a20fb414a81351b4205bc097811305e61e543cd87990fc61ef440b81a30dc226e40e58d88826b0a5400d80ad1b360e245fd83db066636a420485ed0e760c040e883ed0e1604d4089924f025e08dc0a6935f104e20a443887bf0f521d5c15c82d911bd04d65fd85c907b60ccc17987950f361e643f187bd102e068c370911e825f071c0438e1281cb006c6c99315078236b408985df003607cc09f8d9b0b8236a40728da102fa4dbc99193910df21bd434d825d04da06ca072c5ed02a61c2c6238821102a051c88f40bf846a006c1e080e51d6202fc41a876107a21fcc6378d81183e0abc6ed40e1a6de1bd499181b30b1a038407382eb1b59043607783ea811b4dbc37c86f5011903ce36c82c081cb03943b08d1b07de32fa072c2ef07fa0f0405f88350ec2037e6e88c1f070237ca05fc01b26de1be437a801b011b177c12b886303e5006e00d808d017e4ab463b40bfa75a023600d808d017e4ab464340bfa83a023604685d700364c7405f8419078a0f9c04c932d22724afc9a2868b255a0dbc1fa8bcf197e324c349931d28ca31ec38682f90e760f5414a88d10fc621b43ec8c2919621ee41aa85ed01560af412c83290ead02fe00d810d017e0f3c64f40bf80360434046823515a21a9c04394e3263e037c07280bf026e055c14580f30392071c1d883b9230e4eec2828528821b04d400d808d263a51940978c4b1abe100408686a71b5217b40eb81df1a09075e38688d110da0932086c135025e312c00d808d2826062c08681251abe021c98e85d70bfa36842b384df263e040407081d6821b006c046931d025e04d46259465282634146af85d7021a1a4c11cc74b0dee1bcc445410d852a4c746c982f908020f540c5810d0e7617b438688d10a020e8a097c34d0036062c046931d0ec2307c0978d1a846b062c0c9c761021904d600d94850269055e2eb84ac826b04d404685d70036055c682841103261a9c90f847902520c7c073826905d20b9c35d86bf0766032c9dd41df8bae1d2c36686f70de607fa0c9c157026a341404681930035075e00980d3026e143a0c9c411263a0a7a0abc761026a02342eb801b0316346c08686a7197e021c1c7825f05c24de4144831f0cfe002412a4135811a4e5409a801b263a062c097815706fa327c62581d70bda0df464f873b039e021c1b782c70206538c06b809d01a604dc02381cd038e15cc0a68d89040e291c3d183112899055e00d818b011a04d4097815700364c740c98c9f03af1a9c2eb931f08f21ae4094c3070252138a0c9c2d3193e0e3c0438193058e538c98f80e301a604dc02281c7051209dc85940db852a0f54167835117a61a5411c80db01b212a20c9c7070e1647846d0415783161d84097c1cf07aa36a4637810d05de0df410a8251025e1fc209ac01b011a4c749d9408d8036055c04683c507ce02649969139257e1a2c956836f07ea321ca328bcf197e04d46888cfd1a2a02ac0b3c2f90bb904d614a873b07aa324c17c87e30f96180465b408da83a0234a09815700360f5409a81671b362fec6af86ef023e073c17c832308a21f2c6d08d37067a36a41fa8d050e760a543f141678ec2006c0ab808d276236046ed855d01524c7c65f413587aa0234a098157026a366c6d48c4b17f6357c377811f080617b417c870d064617743e5833310d2364c3ab86a703bd04d6046815727624ebc10a87610217360428e8dda811b507400d8135011a0edc9d4408d826a055c00d9465011a176c35381671b3634146d48c4b17f61cec2f682431b4205bc0858c9e82cf1d8460f8c6f1bb6346c10a837d0dde0cbca1f8de1197e0bdc0b7838f19c502360c5810d283e1d846cd8d9317f61bbc95a811f0f32205c4dc8c9f011a362209ac1570036062c169813522f6059c887841325aa0bb42cc81d70d4e4ca460285290e960ec416180f9259a08d41b6413582ae006ca3281930e7604d42ed86a726521d2c1d883af0c321d846cd8c4b17f617b41218da102de327c043838f0da20d9c389865a848717142c187f509b602a4409842f0fcd04d60ab81930036062c09a87611b36364c5fd86ef256a047c3cc8817193e021c1c789b91b1215b434084851bf60a4a11ac38f0dfe0a4c23a857683af04343b08d9b046a364a05ac5f503ae02d20c9d39507aa36a460f8c6f1bb60bbc10a837d048504d60c981351b3608d65fd83330b75064e24f8c0f1b8a0cbc6e541578036177c1f98dad2266044c054819301324ab49a292bf0d160dbc3498c8718f60f5464982f90cc61f2c3e887bd02ae32fa0c9c01b03b6064c32e8d2c8327006c0c593590326098ca099133015236b408983f303a61cfc1ea82f9046a04349d4873b08060a549b793230dc21b6404f832307961f2c3e98615082e1f8c4058d9b012216243c48da0846b08d400d42639abe05a46b841938092006c0c59359226636b42a9807d0249051e370936e824b327c0b48cb0821b) (ReplayFast.packedGroup 6 0x1b63b5806c827f1d7c67d406d96ce01346814011802201540364011a65a004209ec76b09c904de385870f1a49039e3b580e70216103c89c861e826b1b9c5f1410b8ebe34c2073c76b01ce042c3d780ed8ebe03b4a718ca28257151c6c341258e16152a085c0e7276a266a084c70f15f103ce2fd8627262a1a12073c76b01ce0fb41e280f1a652015434e40e78bf6244431340c98e1e360a053c0ed0bf21ed44eb83af02be05941de80c9014e03c206fc0c50d564d0c44040db8d7a12342708257033e113c9d140d981da17e48e740d585f20ffca2684c0818f17b439d8405052a0f546fb8795220a21a43f193dd17a60bdc17e82fb029a0d9c38387570d6e1ad416c80da818717b420487210ead02ee0b09430815b001c313408d876248ca004c00d00120622028ceef205206647cf401b82124652003c00700a2006a02bc66f0185006e079801b25a6001c00d930100ae062c0468363078a02b467b8d231aa62f946a28c390e3e4e7c1bc8559023205442f6898a815b001c3c1836300ae062ca079301028a1d4406a80570316001c1b183c52602031c0568c1525f202ec1eb85990b361d4c6bb858f03d5035602b818b000e4c041b183c5018e30545f780bb8e1a02ec7d140c7983e51bc085408d800e191400dc0070036015c0c584b701ce50541cd80d50ed219cc02280e705320fc40ea836501d610543f686bb05ce09d413082451141006e09280df00ae34b400d8da90256001c35480ed0f6a03fc1dd80a9011a0364063412b831620d430140d58efe20d42eb80d4824b001c35483f1024a037c0958c4a81bf015c00d82310ec2037a095c41301da0fe40bb817102860b2c16680fd007e22b2092c057031607dc0928d051a5a364c00d8bfb106a0f5c08b85c90ffa07946d082d11b5104963b080570432037e00d80070d52015c6e88d53183e045c2d987990efe1b4440b8cbf0bae1a046ed85571b7d03560c58145027a3ddca338be480af001c3548057000e0fc40ca80df25c64ab406a842a821b01dc2b6847e81bf037c079c4f5000d039e10780e70c520f1c18640df81e6037c64f40f381be05fc65840e182d603ca06fc195000e4c0435483f10aaa03643c1877f112a1b4430c859b284e19fc06186d5263e0b1c05480b3017a050c0708577021a023406f8140821b058437f40f382c2050a06fc17f093d036635485d701be1b5c37b80d881c317d40b1853881bf175c37986d681b30a7412b86ca818f175c17140bf813202ee4638228811b2fec6af8d9b2826059c6964057818a1d6a028c0c5018d006e980800780360fb4994801b000e01440c580570fe60f146748c2d21fe0cc46678bd5087604640a884010ab20de44c585ed19e1015e00393ac80a3001c672801b032a4b8c0b48cd4800f023400d805125c60a8c87f83c50fe602ec1ed80071b8a35dc63185c90156084c5e191e8800f01441e2801b06624b8c151800726621c62003c01b00a24b8c151855901760f6c3f9808d0d421e543ba9105000e0de48f481eb069a1f0402883c518620a540a6808d0806006c3f992e321fe0a8c056873b0662519407080d701d207ec35986cf18521a0433d83910afe454483540078176006c02887f325c60a8c3508799102e1e544349105078a43fc046833128ca0c3c6208d7117a602fc003834d19f9001e384910527ba053c5e98057081227c41ed873b052a03643f1822d000e1c8422193a4817f035c00d90ff078a310420485ed0eae1acc05f80e519f902fe35983db052a0b6436e82ce8177006c028833126622f3a056d377030631a42bc871b1ff215340bc408d8036014419892e3054643fc1e287f318de376c6c0946d055a307a028c01b011a01446c980ad03161fcc6cd8559017e3ac406f80bb17f60f6c08c82f30f321e3c07981ad00d65322079c0ed029a038600d83ed0d19037e6d48d5f0e1a366c2ac85c10e76062c38d8da10af217a40aa84db1d6e311c41087730fca21bc24393d30d6603b42fc84c8817f006c3f98d9b0ab236a4158841317f60f6c08c82f30f2a207c89385e90e16136c211851e815b02340ca80ed027d01463b081930316006c3f983d1011a02b47588051285a376c6c08c1f043e037c1778d1b01d610540f5814d02aa4edc6f0405183b60142056c01b0fe60f441588413183e37446ed821f1bee0e040f58797029a1fc41288d1b01d608441f540518316006c6e88c1f0702014405d8e0d1b5a360438d8de127ce376c2bc885b025615340aa90cd217e3fe46df822b08fd023600d80bf011a341407080ad29ee177c9b7932303e61be437a80e7036607fc13540ad817e006c0468d05015a357c6258195262a043400d87f31b3636a421480f302b504361198da081c302fc0468d05015a357c6258da90e1a364c00d810d078247a43d187971bee2fec0708c9e821b17b4200801b262a2fec6fb8795220a21a45e9875701e7035c35980e5a4360432046c0bf015a357c6258d9300360fb439f82d3082e039404694f71b5a44cc0e9936f01e64c8a046cda90e1a006c09a808d17f5039605f801b097602fc6258d93015a357c6d4870d0036065498a8bfb026a17b439d840107da03946d08303026e1d5c3598863028e038c093802500fe055c1ca812482af17d42748d9306ee07341d4856d0e6a3624a538c9f235a43e421f90cf0cf6)) (q (ReplayFast.packedGroup 6 0xc3c0c58df9116a4cb405f913907ea024434885e501960224073818901421d7c33240a18ebe036204fd2cd23b5024601688b500da37e418780cb042e039c044d3551c124dbc6d6940f036a070c29a406d805a00441ad932d00aa18b4016801106b60f14044935511e2024403682170a2a4102048d133014e36b2044c01101b901b60088634809b045c08f8b54805b1dac2fd86270022167c01685db0e7e487c2468177016900b600885fb0c4e00b4085802701de1b04072402d8022013425c859f0bf6189c016875f00da2ffc0449487195204fca55855b034502263af8bff02ae154428e88bd1ac613642c5816f09d621eca55406d802201342cf80911952004402684b90b3e17ec3139323263a0434899869302ae52ac054806c805b0044026859f0c0a1d7c044948700590226008804d0972167c2fd862726de4c8c98e810d226636b4370869302ae52ac0548113087e26e40d284a4809b003c0264069801e03bc446404d970e01346c8406787624b1a016c121042e2ffa008c01100ce4b4c0338011013e02242a48055036216fc110802d0c3e388408b80af0f2a1e640b391050f1e03ac37682010dca035c1b788b5233a0ecc3be4067802203b4051806700aa4cb404c838b1169019e008809f01da028c02a932d00ce187c0a580690d921dc409885bf0ff901a60a58549029e0284057806881db4b8c07940a3802202241f380a326aa4bfc3af8b5a8147004404483c5013e03b4051875f16ee1d7c0a386c916fd03b600883c50a324ab438d80ed208204dc078875f0d923252078c5190e3641043af86d281db027c065821701cf1d7c5e840cb8ebe30aa044c8a300224ab445a40678f5e004643280cb0d1e0154008876b0d3900463b580e710ca032c34787f3013e2a0c2f1851902ae366434284db002213d41d640118fe6055c34784b907b6019c0558df729561e6c04487bd01da1d7c00840ed9bee1e6440b86e10dea1be42778257087a496c0d986cc802302241f6874f0e9a16642ce869325da004414a8ca3057e0e5425340e7813e039c3b1822308c9039e065830f013e1a14073819e81b332d463c80671959032e3b58865013e178c06c85470d0a03b434e80550442175c353874b034652ac225848f019619e436840ed8216027c34280d90a8e14642fd81450af2055c07680f10c0a3ec2078c4db0a8e22f2076c2ff01e2082a06cc0d901da02240ca8681296503b643280d9013e1a142f18519025652ac07681a38bae1dfc1d6806709721a9c11c40678b7e019a0c9c70b0e1e358a076c09f0d0a03b40cf40d990ca027c28c81930bb61a9c3a586e11b32055c34284db02161a6406c819e8327219404f85191b32055c26d868503260eb43c186e10aaa067c34c810a833f085c3af81208327027c3428157097202ac3af85831a61055e3af8d9e81e3045c08e8bf8815f0554162409f8326177c28c85fb108a027c1e2914906622144917809900aa102c053826702ae15e45ce91ab0e36181487640a78aa606fc8cd409f8ed6064c07880a703ee064c99185df0efe4dbc32883f3069a074c98e9315226636b40248703013e154c057841700fa15920cac75f1945029e3b58193014e03c61f980f0814f1dac053869e832717ec313913b00aa02644518397116903ae07582088313022427e810301ae02a410291eb03cd00ae2e0802a82db170c0b6417f843e07ba0bcc5c5271105de07489fe805b062c01640f3861e03ca013c30f004d00461878010809b125c026416981660efa02ac18b00a902be3a080ae82cb1bbca2c415982b213da086cdad2266154c98e885b021904a60b08128827f159c09f4163a52e46b20adc70b0e1e2fca09ec2f906ea1142090cc4f04462f02083c10704a61fec090402d805a0154007813d11461dac3f9815721fe1a720abc62d02ae051a016c68f0bf6189c1878431005905063858c94827b0c3c07a802c81e7039c01680f3114603cc09e8147042e0cc432c413d828e087434e40f3843603cc112821b0bf652340a0804d189100b601380e7005a04f445187f3028e43fc0abc75f17460ad45bf41478ebe2d3209ec02d07c21ccc01685d901ce009c28c8183005a03cc0a985490bf61fcc3ae40f3828e1bb2016c76b0d3a056c02a4027805a4b8c01340dd8ebe31aa013c027005a0d6c99680550c59009e0168027092e4b8c0074027804e4b8c016402781e600b4007802704364cb44514027805a003c0798163227604f499690ff114606c40b381570b7e0ce43d18797004e02a4062949706bd009e2ea85f501ba452c349843d004e076406d94b082af003c99688a302ae05920b3c75f11ad055e89d932d036210142f389ff01ae08143d1879700620d7c0ab930682cb1d944034163805a003c99686fa81e700b407380f282bf01fc2be40f386124cb4376402d8ed6167c3b5815f02b604f4007802d042e03ca016c5fb02c600b427a8626805b17ec31384b907da179c3af84a10f2a44140164163801e17ec98a862682bf1dac073869e82b71a3c432415787760ebc97486c6829f16f42df8bbe827f137c2fa808908fe1134459849501c7038c262402b888600ac278413d802204fa036c4cd0b49004600892e302790046036801116ca1d9467c8147a65a0152036c0110ed633d2008c01100d9050649c883480db01b4347876b10c1) (ReplayFast.packedGroup 6 0x50212ed0a3216e126c79c40df81be455a12cc1b902a2316a12bd0bb1e76126c85342559b8635b43888dc884a7213486284631df909465f58455221a2422126c59d233d09260868780848f0dfca384245823207d20c9c5d1130d049609281931b4906260c48bd70eb22f620c4d32b031109062e7932083cb22a41ce41318e1a0792059c0af014602cc96982168167036404480b30346512c0ec821b06ea074407282270e7603540a88099072e055a059c0af25fa028a042c37305f21bc4964405180a2021476c819b1d8502160ce81a11f0501f60988241010a0f24059807d0691090e32686530da108be0568099000e02b41cb822e8473053c11ac759028d02d605a82108467188c8ed4231a1e23d3c24d90ce845f06543ac8068845b01dc0438272805f00bc23184d0801f003c60a422b801e4eca003c00f000d08a600782a2844f003c5024225801e50e2111c00f289d08860079394843b003c537421b801e2bd210bc00f15bd08460078d18841f003c6e7420b801e3072104c00f1621081600784d48407003c6b341ff801e35fa0fdc00f1b0107be0078b1683db003c5cf41eb801e35da0f3c00f1bb107960078dda83c7003c6f041df801e089a0ecc00f1571075e0078da6839b003c6c441cb801e2dca0e4c00f1a8906fe0078d50836b003c6a941b1801e2eb20d7c00f166906960078baa8347003c56b419f801e33ba0cac00f197906260078bd482df003c60f416d801e301a0b4c00f17c9059e0078aa882cb003c5e7415b801e134a0acc00f099d055e0078a90829f003c6364147801e31ba09fc00f1ba104ee0078de4826f003c68d4133801e33c2095c00f1b7d04a60078b0881634dac09981290ae202c4285815f039104562b191b081fb120c24080df8ade4a02066c09d01f20332067c02b0432087c5df4031960200ae00780311b4e051c0158da30ad62e2c0678bfd0426030c6264031801e369c6d5802b1b46030c62684090061030e2f7812a8063003c6508da7028e00ac6d185631b3a04fc6c580cf17fa17142b58b8b023236ac29d85ed05be358407e80c30f2a38840188d2f19ae0c041c380df09ba365437089b88187003c6d380fd028e00ac6d1856b1716158c6ce813f1b16033c5fe81191b5617bc882886917a6035c06189b9239e3652061c6e10f02030c18083870d66137472792590d9e1b34249862481fb003c6d381470056368c2b18d9d019e2ff42e2856b171604646d58813103a44143cf8bd303c6035c05480fd0102003c6d381470056368c2b1813f019e2ff4219813a8057003c6d3802b026e3132015c1151b5636540078da700562e2c0a7887925be2ff20a7c00f00562e2c6d387a3102a21040a3853b027e362c6ce80cf09b610fc2e0888917f9052e1bf82028277003c6ca8da7028e158c09f84551b16367421f813b086e335a09dc00f1b4e051c2b1813f1b2a11540078da7028e158c2b5813f1b16367421f81db171604640a7813b02d2052c626414f828a1e043808fa68297003c6d3856b171614ec0a58dab0bda102416f8d610f6e0c046509125070e0eec1b3414b801e1d0c6d3856b171614ec0a591c524621b420a5cdab0bda102416f8d610e261c541174147801e183c6d3413f828e04fc6264147801e051c0a78da31b4e17c42ce92ed1a0e17346ce80cf17fa10140158b8b0232084c0a5414f801e0d3c6d3414b801e369c2e68d9d0b6e17ac0a985430b2214f4393898a828f003c0c38da6819f003c96f8da68057003c6d381151b2a033c0154115801e53946d3402b9b160d346838dab001e369c2f892b11b3a10fc2e0854109b61024385873b0bd6074450f851b104220944148773102a1f9440087a910de059427884ef0912122c3ab8d2f0dc61bac39786b30d6e4d7425184730c1a486c5fe802b01ae04540ac88de827f003c6d381378be604aa098c24107d2449414d924e810b0fa41ca80850492091c33d8305045d02b600780ac8257143430641218ece13ea086c761021604343b38de2821b003c3b0810b0ece37943b3810d0ec2042c61081210be64b5c9588d83027a3772090cc71042a0cbc9708ddc821b1d8408587671aa9042e007932b000d04260848c370dce30ea084c6e9112503ce2f7856b133103c600787611b7d03be0778cb90dd23212077c6e70dde3222076c3b9085503ae3858d5481cf039c3ac87611941039e6608767194503960078b2481bb003ca0040d9801e2baa065c70b021102fe3ac8c4e80db4b7c057806c816b003c80c40af801e1d6459240a78e8a189a050c54102d901b696f800f1536028403640a3801e2c8a050d2df01234ab4044c00f158901b6580932b001e2bfa034c00f197d015608e81171831009e3368368801f01a4036800f0df6009c996805480db003c956875f159101a6007899a805b056c2884027801e199a008c05f0301003e008802d004e01b495680690c3e0244996800e80d300b403692ad002201a49968055011101a6016806d255a00441ad88a3001e44ec0d885bf0442388c3ca910500d21d7c3b2855f06fe34740bd814d01421bb42f38405040a12342fa80d709890286207929480d300b403692ad002201a41ad406d80da00b400880270ebe322a048c0110c61009e218802680db01b404c802c8113003c316406d805a01b4044800f265a22d2044c06d005a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d0c03986e10f32205c0e4816d0fe631440bc891718a506be09481ab00e61b843cc88170f2a44140ec81c902da075c3f981eb172a36dc14c81190b8a13cc2c58585035d07ae0d581d70f2a44140ec90ff037e47a4996822883af06ac00f8795220a07645b88d3b23d222a40df41cda65604a20d7d0ff037d06ae0d781ab039a04a20e5c1c902da315c6da8151150906ae0d58049003e07240b681af18b2370469d8db707be43fc2cb81be835f06ac024801f0f2a44143ac8d3918ae43fc0d741ab80921e643c781290be6183430785cd0a7604a49f5814d03b207240b6857b25aa14ac0df904106f21c340d581191b6d03068e98128803f04a406091d3003d012609481d902fd007e024801e818304a418781d903920514027801f0e8a1c043748f86803f072c094830f03b2072400f804f028a22a4380862f1f0d007e0e5840b227204a42e681c902da1e643c78795220a07645c9811706fe007c2f993eb2726182a00fcdc118ae07645c98129003e03020e5c1d7037e0be40e4816d07ae0c3c3cc87cf025207641ba851d03d6013c0e58db483d7075c0df81290f321f3c3c787950fae07640e4816d0b9a07ac114811710aa23043708073255636e20f5d32d13be474c62b89ef1b71075e0df87990f9e07640e4816d0eb21ba442a8b948253075c09441d9a69e02641c681eb0292076405b41eb994e4d3a0ecc40f0be6461c30740498eb201220e6d1d30091072696f81c901e207341f2807125fe4d320ebc00726a503c63b081d71b8203c42e88bb70091075e3a28268835f47a40df417fa9ca08a2095c12b0e421cbc7dd412b9f721ca47e040c1a3a636e2058cd0d1b160a74585404f82264af42554049818236341348dbb01622e54024816d018236340b481af03ae3164095804f0b66277c6d8404f83b234ec0d7812b03ae31642a687990f1e05fc460814d009e06fa0ecc1af025617441e983ed0fe61d3c6db86e10b8a49dc36141af822e04640d741d78ece07d41228dc1022e06be6db87f31a750306024816d1b7602c45ca854d02d204ac0d78d3b022e0f5c1bf80c118b2054ca38832b13ee0e943c68dc10f9a072e52b8072818302c45ca81af1a760dfc024816d022e36ec2a6816902560f149f580c11b8106be0b490ff029105a6058812b016e46144a1860e816302c40d780b702d106be095944b078a103c0b68dc1260e277c6708deb225a36c46db933b1a7505a69aa8148816304ac058932b1b8102c63b38d8c809304ac02480b7289617cc6c691cb04d101260a480491b1a0f9497f8cac809309a46dd812b07e60cec62c804902d22e52024c12b07e60cec05b8cad0ba601b40eb911701620e3c04391331b5a012469d8db70a16154c1be86ef04ca0a3c8154169a6f607d2058c0b100d9059e0a981511921003e00781af0396047c0f6400f801e059c0b4416d83b23024995816c83b31d6460541d7a5ea01b20dfc203037e4cac6b441bf8eb235aa0cbc219043e2a5a0abc1db0956446469c41498e36410421a870b0e1e35aa098c22f014503ee057816e81cb02bc0a340d983f602be3ac8070814702bc0388aa301ca1d6405183e704ed03060a689f681230f841c24089826207aa038c08903ae022403881a501320e5c0ca408980e203040038157000e0242038c071011203060038aa28113075c038c0710112053c3d780a2816750cc42a408980e20f9c00391b303b101c60c581f7015a030407d808900e20cc40594089811203942f6821b01b2089c0cb4089a5a6039420485ed03161fcc0f7821b042e05442c287a50f4e1f6c43882270ab20de40a4875701121acc16b839127a215fc83b40fb814603060e8800703fe10040a88267037e0be41b98263042602641058139229208441dd813b0bda0aec1a987d90fba23443d3819f040e030400c853301ae0a0407d42bb8bda08440ff815108021c3450887dd0fb61e9c437820705ba1d5a131c00703fe098c133c00726620652056c0ad1545098e0df946b02750986130826704c63bea064c70b0191096608b8119042630da0dcc259037235ba15cc10904261ba415ac6ef182d0ac67b681911d89047608b811d00aa1d6460b42af83223b0a156c14509fe4aba155c61b0c650a76206829c81d703ac6a642a98ba2001a153c75903610a8e3ac8c66853f104414ed3650855037606e81be8537173c246846883af075c3b0813a853315646db42899b2a1d646cb42798232363a13acaab0eb22ab2135d2db04d31d9c97b4209a35a061a0f4c701028a00a48c58fa083931d6409541a38d462062099c7590265059e08c81c881eb059c07a87af0c4d059e07a80af014503d60038aa3000e09a40ab826b01b209d40b3811707ae0f9c99682090b9203d41b185d703461d3c05586e103d21e643e78855043609de97f808881eb001c13a8167265a08242e480e50e7609ac06c826902ae0dfc08b83d703de156437780f5042e101c13b8873103a24042c592d50436089c17c88550eae16543e587d705b509de3bb885525aa086a13ac00728962a8a135c26b04db1ebc056426b92222a8a134c26b0ad609a2135c60f04d337e4a438aa2810b0474042426784c2098c2358efc84c711bc23690da84c33be4868847121a5097e08482190f01006e283801a84a7094c426844904f1063e7e68ed9031e3e0a0a0c5150e1e) (ReplayFast.packedGroup 6 0x7340a781a504260b440518177091a17d413681cd029e084c08b8e2103c249742db80a903ce000c25e84e10345031e063838b032903760e680dc847309b40e6823884c71914056400180ca0002078c6d1020602dc07884b50ae647c2130d4a3040f010416a41ffa6164fdc36841db8e421ca47fd413d83fe0a22013c6832462009a065c75903b603cc09e80cb040e103ca17885904c200a48c5861c840f1d6409e80cb04520f7c55e8af9040e2c6a065c229014603cc2e48263157a084c8e981f10306054c2a682a103e2054c57c8aef01961c6c1bc8feb07222b22131d1fd014504f605180990726183c2b5857103e22be4577813d163503ce58a80f315ce0b5c57e82b5154a098c55b80a30eb22c4c3f992d9161e2b4c87f83db15e6081c971822881e703cc16b8afc81e703cc11482db04c62adc58a946b05b10b6e1318ab7014603cc114821325be2a9216ccaf30eb2102c89c8b1281e7028c0798b0f0ae22c543ac92f3162503ce079935515e503ce0798b130eb22c52079c0a301e601b40f8813d1549098e58a82d715fa0f1413142d78ec22c5216ac04702050b3e3858ac884c309840f88adb014617bc3ac91cb15b109861678acf04c22b2c9988abe859f1d8456d426184c22a1c036818901464b8404c8ad5071a04f45664261859e098456c42cf814601cc56d82cf0312211494e92bd26ea0264a5c882b0c1d0b3e1eb80b10eb22ac41e28ad8859b0d849f542cb96262aac0558ad8858f1744233426d84da028a0bfc57502fd05ee2bf817a857f0564910822e856b4b7c05141f383e64352053ceeb03323e6200bc0170146029ca3f8070814f512c05342af8b9e486213cc1c524c509a61348cd283e7431c10d8efe82f70af40bd41bf9d76127477f414b8ba607ca058c21302a617ac2a680b1022e0dfc0df814b074a1e34390944683bf326c64e8bc70b063202002c1f9000a1eac0ef41af835e435a12ec1b70a16214a115c2b517cd075e9ec833f0c461a0a0d7d0c904363c0a06fc5f3016e03c4a5380df230d030612e81d70181063e0c781af0332063476541af855e3daa0b7cd4702322f9a0b2c1af0311018687f80610396055a06fc0df08a649f432b937280c3059487f92d50b9e08ac114816f03960b14030421983c6084c10c8bf880c305942e785cd057a40b481b8165057e173c2e682bd041643fc115822902de072c10d8ed500c23dec163903d093207fc13c8276858f05942e785cd057a082c362820880c308ac0b285cd02de072c2cc859b2312481c03093bd070e0a140ba8539136a168a162c0cf05871d9c3ac82c197fe084c62742bf8c1e059215ed2830dfa040a115cca702c9082e81b903b042e40b20b7c5d302cb43fc0e5862681f708ac07d816525fe0f9c0b787590415003e380800f028a08947d042bb9f66410a0d8c17f04524cb40d8875903490aa68a5832522fe040a151c17f03610a66273861082d305140b4428f862e3ed213bcbf9009e2fda121c24308ad09c664d86e71941067e099819e836b06d4374813a84df4c1c1f183bb110509ae25f819284d31d8467340b1842602c2133d4e518bd098e3ac8b1284c31d6456d41e38546042c632414784e209bc05b413783c6051c09b947d0361015e36a805684a715ac08642478dc2441c0774215955e2a6410a8ac082f7437c864817b21ad038e2f880e2848b0aac91840ed876203b2057c0af00d1081622e8204845f1174222415988ba056200fc441003d089e2b0801e8437118c00f421788c2007a108c46f003d073e0e783dc840f084c2cb407d871e01f20f7c47503dd068e2fa81a281eb1184922401b836e006a061c0c301e9001e8e58006821f14b4087419383260732063c1cf018d080e1ec832083ff1d843b38dd283f71d9c638403d8ba6214c01e882c82f7117c00f40b38426045c20081510166160424840b386fe02cc0bd87250c2507de8a0892f0e9507d6031853880b30acc32082d505e21f143e184cb107e01620f7c2290ae2459209fc759027d07b61c08792832f2b043b08ac8823f065c55982131541025664d8bc7023e320200ac00d002a02520f5c1431161076633680b6822b045400f41d7893a427a02ac05517d1073600380a283970aa42e880a28393194c8bf41bf8a9a0caa0d7c117023233220d5cfa120560664778416d8486116a065c0cb03e105a6380823d01de3e820abc12902932c9c3b08b0082531d643b38b02822b42a4647909c81e3120c130801e8183097479984991e6902de2408253003d013e21f801e8093148c2c58520803f007c0e6826a803f007c05b87af0092007c0b4801f016e0f1497d40498092007c07a80b68093007c05b840f039207641e291d310b21c0402781450c5e3eb200fc1290092277c02483c5003e07240b680f11b5e37dc06040f18092007c0e4816d096203c4a1782e481e31ebc02440c1a85e337a024c12926560122058c117048d0126024801f039205b406083fb1c4217246d7925d1b6a0dfc08b8a8d025203c40588405022a51c46dc40c18182007c09481d9039205b44208156818307640d58b9503560734060801f039205b40a48dc0835707340ec933d151a073409480c121fe06fc8f487a50f1e183c04c853b06de1d640e541499a6636da060d0ff0182052200fc01f035606bc1e28c35025206ac0d783c503b2)) (q (ReplayFast.packedGroup 6 0x35410d816f016e010c0ce867b255a1b147808ed50842045c09e8d9704d606cc3aa805b05521b549b7419d81aa086c21e86c51e02192491882a90eaa32d20b7c1c50216051a0a8c6c503cd051e04c813c80b7090c02d81c5010e026464c405b8486035410d80e5020602a40b792ad01320a749aa8147037a02dc36280431dc2016c1948f008247035404284990486086c08180a901ca0744111816f02a2026409181c31d8105be13b8d911b1e160c69441238e0222640d74037806e0904042857b045204bc0cd814502de00dc2bd812f0246066e05880b4824700dc042857b02464b54120822903c240b40e58701035e1d1c08482130455048e01b857b025e0904114808502460e741cd81510b7201e40f081d1035e1684058820f0e8e08ac0b7902d0426030c084416f843612640d48ec0824702642d480a7a13a086c77640518e021e040d74043a0fa086c7724037820a00be01784750da100be0bf8101020600dc02880dd01f603549c18123005e05bc04c824f203e06440538fe5008603da0b7c10307420e740a8840b03a24c1c2159149044601d411e870101de3e9a091c1010206048c0a880990e021b440e8839d04de088c205842b229203bc11e80751f69048e1d0824f0246408c02180f703223fa2091c1231f3606847be412383320674811403780a203ec06a810302fe00dc0a880990e02509c36881d1073a4fe423a826f0446102c215914900ea03bc78381231ded047608e816e8247126414481a91d7d00de07d80d5018a042c091803702fe03ec380819b0f020e042108ed283373b6c0d5819b1d89048e06a9427074100de07d80d5018a3e4402880d5284e1b4423a8037024600bc0ee81b1033240520eec3a1049e41d2091c12303620e8412790728247066480840379dce3b8c24c863f006e0afa028c0fb01aa0144062c019028901460bf81050206048c0828051032a0744a1386d1020211d4137809d0446034a028c10501aa01440c783a107360d74340801d016e03f40628dfa8247041406e80d52992135c0c7410588f61b42042c10503e602248b294a3008e0212082ceff21aa08448714041820203ca01acfab042e3e92008d0e70022436410b90ca8023089c87082b30022023c37e4011a082439c2838faf025a13a415991df0082062c0c6819b21d63fd4859921522f209f4140801120de41748478105063a00d411f87ad0f6620fc3c3916302463da40ee80f91e910ace87382af9e0a084486c42ada1b20aa6782821b21950a9e93f864f016d0a867728eff05663b72090c1211b4a1d64015429f81b202bc94140598932016210fcc430eb231120b8c74700550046419852500210576209817102b904a6094821f04e904a609480308537435c864821721c90a560cc818d1d99047e08f8c00842b026410a428f86320a3a144c159244236ca136c49b2101000e166800284cf0b1c0014263855e000a120c241000509768a1800284a748fc001424d84ba000a0a5c14b0005091e977800281bf037c001417f82fe000a121c253000508e6133800281c7038c0014235848e000a0f7c1ef0005089648c8002807b00f40014223a472000a110cc97000508768d78002841f0ab40014209a31a000a0fec29b0005079e104800283c32edc00141d1849a000a07ec0fd0005073e1858002839b14bc00141b5869e000a0d2d32b0005068e91d8002833f25340014195a57a000a039c0730005061e304800282f746140014177a6ba000a0a8ce010005053e94e8002827f4bd4001413ba3a6000a09cd1cb000504de38280028267454c0014131a28e000a097c5ef000504b62b18002822f15c400140fb8ade000a072c56b000503762b4800281b717c400140d98b9a000a06ac5750005031e2f98002816b183400140b18ba6000a057c5cf000502b630780028147000c03c91b10146000c2e7914b01f220f2051c0030b9e17c441e80f903fa111c154408fa9ca000a044c841000502168f6800280f3023c0014071a61a000a034c1870005006696f8002801f203c0ad4003800602b40079331015d003e001826d01ca0364056807101ba006407d80b3001e0a9a00cc003015a003c00180ad014602641b78071227604fc2e381cd027202d406e83d904da03940e880d900321ce4153839d02a201a43688693016204043fc8079026604b406a8085011102c6051913b039a4a5c05880f9011650f4112870102f502c631c828c80d3000c05680a3013201c489d813f229200643628681050e0a0c54481030266090c34b81f28033000c0388739014609b40e686cd0d9e1a4c05680e501b207441118131054e0544057933101ba0f6417c80b301f644ec8a48139027e0eec04c80b50b8e0a1c14181010032035c0998295289a50dc3d1885d11be06d43a4400fa55a02ba001c0ad21fe02b4205914926aa000c00782a701f609b41098234801f028c056935500060a9c205914901f6037414f826d07f61e54882800f0eb204da007c003039a02b4051829f016a098c0cf840b229203ec136822101ba073c09f9355054e0fec3cf88670f321f3c3ca81170b960f542fa8239025e06d41bf8327289201a434982b307161b3473180db001d000e05680a30816452407d80dd04c607340cf83d526aa09b414f80b5029e087409d81a50162084c2898003018e083a001c0fb04da) (ReplayFast.packedGroup 6 0x1b8402981930125014e06a8117057a0394078804300021cc43908115055a06f40e1889d00963ea482b8053063a3b5c77a842109da34ac9aa92ad0a9d024e07280d5022e0af4078809107120e54390854f0559024605b811501221cc411981ae812302dc08a87310e5619fc0d787d50559023605881e0804300840c6803480fb072410540219fde00847f6407783a20672039c28f29c10136209815d0419012e7f78ec904363fb2010c2171fe1006e08482b904262f8c3738be6801300ec90a8077011200240be81750036008401f401ba4fa006c42b804b05d602e40394021807601dc00480e5007a0224089927f00fa0a8c0108b2b009a1d845a7809116a100860108195053101f60898ac302322a640ca8196807f00fc7d54077811200ec01e9215011e114c1558077056501ce5f5826280c7036c261403f9d8208447d440098076022400481e122b61b42004c00903a200fa004c03b242a02240e580af08aa114c01181850012186c30b80df0e3a01f201fc079007e00ec044807300c606144234073a21a00240ea80c70cc1018e01d81bd036e4854044927f067e018c039871b028242cc157863721ea0c6c7dd4063837a022401d927f036e0cfc0318e7100f9018e03c84590012075406385b5021e01f201fc03d0076022493f829f008e47c494188e3095e116430d918f00f2018c01f84b3018e39c40c18253037a06dc19f807d81de0504875403f811249fc0ea83c303a60ed40c182510b6206f4077803e80c7022493f80e50a4e07541e181d3076a1ec41288341073a08d401fc2151c9900f601d92150112040c02384590c36463c941810100f2018c32f81fc807702dc03e81bb06d600ec18a81bb011a0dac01f884f002a02249658093002a0dac01d820b007a026a049c03504520654048823c811b06ec1b5803b026500d601a8fa880fb45a405b4077859e07c2038c1af055a1d1c06440678032047a005c6c10015001600290a88087010c842401f803e421202dc70b05810146816821b1da9009e3528530803f41f410b9088801f1a243584005a13a085c856400181aa039408b8001000a003c01382610132016c0e080870a9e007c2a28124803f0984853801f2106106c820401f8132007c33590ca803f1a0c8ed864f003e4f64028405b800a03540728027022e098400780a70e561c6c1544027801e001408b80e501aa03c40e0808700fe009c93f82bd221a45fc396833f1ce204343968099012a04947d74027800a0264007800101ca0354105841f0e360494865400f801e03c40e081bb00d2166c2ce922301c6057a007c0050132000408b80e501aa098400781c10376021c013864b27b2193c00f8051048601c4122806680a31e047d39053214a009618b8c80803f072c47b400f81aa045c1308005013200040818101205a010c053809d0836007c0e3802500a209941b4810b04c2010c053841b020602641a2818b136a06bc3c0830f02ee01f41c180130fc2125c0074051824e06940284025804e192432581af04a609c200fc11701aa098400080e5205a010c00280a70836040c080809d015202640db816b049a05840128045003e077c92783ed03ad007e081816b020202740b0802501c211e4053804301320d140d2802b00a2062c1879191070614dc3f080850f8e203c17a869702b5001600f811701aa023c15e81c500020394816804300b60e3c210871b0009016e06a81c5022e023c15e80e501e2010c000902d003e016c1c4842100ee1924918800480ef021412e823302e206ba02dc01f022e035404782bd037a0714000809f205a010c0d7805b010a094c210817080b70e6432492310d0610843368781011a088200fc11701aa023c15e81c501ca0e5c1c9838d016e027c0d7805b0c9248c400f405b816e1b3433486831ce2007e39082a8800b04941544001887a016c120805b0da205bc06a80e5022e016c10d843d000a040c00081c31d8201dc00f8393032a048a03bc43d008a0a0c44e85a727f20aa40d7838909da095200fc0010386035402d811702de001410d843d054209a4085813f02460e54119825a800305bc06a805b022e06ac21e80050086086c76a8eed0132106c6c7801f00023b74150938d012500060b780d500b6039408b843d000a010c04c821b1daa3bb420d8d910206040404e8def008a01dc0e38ec90142208c1a380011dc1028606a805b01ca045c0b780050202040c04e843d0086026410d8ed51dda106c6c8804500ee071c08982a71b1e136c29d939d004e312413d85eb06d21c1c28d8821102a1cc488f80a1035e16dc01586d503ed01de6c780d700c60a2c0128c4902c210a44114005838a06ec0438099000a3f7c7e481a11fcd001606a81c50132070408b80e5031606cc30d86170c964f640d881dd000a3dec81f81072041001606a81c5010e026403f81bb038201dc08b80e5048a062c1b4806726fa01c413382d3082204341248005017613e47b341dd9a42208c6b6837d0dde42c20d8c3450c8e39c40d841b381aa021c34186690d9906c60d8834b068e41ba0d8c72320d106ae06a8085207a422c0e28087215e02640d0c41b193105be06a811700b6126424d804f010a40f47a281bb01f23fcc89a8f6503f2078a02dc08f01aa085c02d849b02de05440e88f43033b03e4104416f887a054405b405b887a))) (q (q (ReplayFast.packedGroup 6 0xee40e64049a066126c790404788ee0744098810b0005011603b80ad08f6006423b90a1216a026479b849b03a204c4085813c80834244797849b20fd00d610c86e7019d00be74e8200805702bc54f80cb15ed00660d2836f0132000414c838100321d64018401986fe0de41c08d631a62006409780b5036a018200cc3810e6236940158821102a02246cf817900322ffa015c38106f21cdc3958da51ac600ac0178153083a313a017c0491b4900ae6d2814d00c6068c6cf911d0bd6313ca3f8b02804b1a1c02b40238e5e4202010c025017e00aa00ec0c70099004e010820a801b0264076803500d202c406680d9000208a406d8139013a00bc1f083e300ea1c04068801301a600340238045003a01040c0401d81b604e403480d90e0202c400082290096008c7c38065003a03ba011c06901b202c4000822901b604e40b2811d03521a5c011818e805f01a405880cd01b2000404e805301a2034c14b8047008a10ac0178023804646b2032cf791d7a086c7be404b80360a54158402f8002102c8ec806901b202b411480db027201941c8802f006e012c028818d1f510196114806901b20e749b993cf0da208cc0e780650282021c039406582824102029c0690162033406c80ad260646dc0748143017a10ac1dd805300e24a0416440538856102c1dd806901b202c42d0859b000208a406d805300d2166c05691ad016e1b14164927b0c9e169c08891fb0399014e0e88079027200042dc8391041e04440c18041836a06bc00d8050806b01a405880cd013a019401a930701a2034c14e804703b24544a038272806b102c0b140238d8a02da001c13d006a1b443678003000208a40298cb300820a34148865507220e2c8dc83591a8235cca17814f004602cc6084041827a00d436780030082003a029c13d006a1b443678003001e1d6465a8053008303f4149838b252e0102029c693051a0a4411b836f07220e2c1ac8d431aea053c37482f900a6080a01ac00f0d02069a001c247001e04f40008229000602b404c808901f2020c06e847b029e1b440058039012203dc0a2946321fe00d201cc701085a14dc1f0803910b1024605680dd000208a409581a907c243fc8d98183006b06e40ed8ff480171c6c322806e8007003c0d1805d027a0004001851701320e440624003827a000c0488098800704f400080352772003c367800b28c6103c0da93ef10b2000a048c3430159000e380813d000208a40ca81a90d9e002c001812a806b04f40ca80cd001e00041148681284e1b3c01a81a90e02051c1c58281012246e4357812a81230f8ca178886806b0e442d68092801f024409e8063027611f4046800f000208a404c8287072205140d4803481270f8421383b90c764f0c6ff91bb0d9d024609e80010452018c046813b001e051c1c881a9028a16e423e80f301223ea410d8fa4812300040a28ec51d7a1ebc00d4063800200ee0448092801f04f40078089000202b42bd808d03a211f411487af03ce024435e803b0d8a476c0318051010a06bc3a38c11042608e2031c13d000208a400780ad011211f42bd81e103a2024401d81e70d7a476c2cd80990f5e16dc046812f06de14ec0358279240e018c29c814d23b243fc20581a908563eb40d683cd013e006c9514063827a003c0448001015a15ec0f386bd045211f40e8809100761a0c90391db011a1abc87f81a9046a3eb201dc0b70076082c9038020801f003c044847c801f04f400786bd0002025c05b86c523b602140d787471965003e06d80010d9e087436684c700c646b404486490b56003c0bd857b246207d498180a480af194402b409f84561ba409a403f8da200d40e4803e812b054c0aa821e812715ec056409181d20822043c191031a3b1a039cecf03323dba038c4b501f647c2033c47708f6005c000824f00d9005e000801700e6188403391330135019e039801700e20004310824f00ce068c380825f216101c6000822900e2301403fc6a7053101ce00b8001023e44cc0ab401780ce00040638137027201c4039801703da07a2039c0c7027204dc03880670002188400b824f02d1019e00083a10c42019c063813900e2005c0944071800208a40bf818680cf00041d0862100cd01be03785030e2d01b678c9027204603d480f40538b96171c60940258ec207ea011cc610eb2317a000c0ad011e009406a802302a202140c581ef01ca00040d281f1022e02440ab9355255a23c411980708047009400080d5022e02dc22994950046459c941808500a601b410881bf01e501b604280f3093a3d0a029c11701aa009405b927f034a0004036905700a643bc15d8f4b056e462c125818880a71cbc86b405180a240da012c1a5038a02640ab8001834a03540728053022e024c15e81c50132021c0008025012a01cc122807f21721c8485d407f8e621cac8794073800a1cc414d402581aa045c04982bd00a6071404c807f010e070400080e50e0207fc04f905700e61c04122802521761cc487940258e02009407590b90ece1e02012c727208e424c0128fb4813f026404f40258836009204fc7010416007c002829b08361e0204ac0870376071400080d5022e03943118233240a082c00f800521b2106c0928439045a0da2049c0a300a7023c06a8117057a03c402981af034a08cc38080d5022e0af41ca809080a7) (ReplayFast.packedGroup 5 0x4bc0cd800504c200440e88223001e00240018019050e0a1413f80c1018603e416290231eba403c800901f20120164814401182a20012004c00300020a62002c00300021b44002807f0451001600980ad0002002c044857b025e001c0cd86d10392000c002829b018600d2002c013015a1b4404481c90016007c2108001003200142bd812f000e067c00781e10b36066c3678003004a1c0429b842d25ca004429c830f065a0a9401f805f0012020417a81eb0f8a05cc8aa82190e52046c027823b20a1004e0058089015a01f43684003801602b40008099011215ec097808d044a001c11486fd0006020499882870b7200040a2801304160a6c00d882f02e61492001c0ad0002002c044857b03c24874005801d03ce1b1404480ad000215ec09780070466023400a93bd044a000c37e82290132017407c92a7066e030c010937310b1008600d8fad023a09643ac8054803b022400080ad001615ec0468015277a089437e8229007a004a00bc1cb0002002c0f0803a801701dc00580470159002e0418001092e08a400580170046007407f80d700f6052c010810b05890086056853b003201ac013802f02160082013c0ad01ba042c0904023802e022c0568001073e01ec005814b004600b424b847701ba11ec00c806d0842009c063813900a6049412b40278116000404d40178016000424b8229015a022c87f8859081e042c06e800103061c6c0a08ff502ce0254613400b815a022c000800b002e079404c40178002022c1d0806680170004056847708f6022c00c800b0742005c036400b815a03ec3808083005a022c98580230002125c114802708ee03740a78145001600cc11e80ef1f6900ce102880d22aa00cc11e8f0c806703d431e872920a9008e0168001092e08a4056847701f6020c045801915ca008c1d0839d029e00742058033260e44e400d8537212609b47984023815a11ec000801908ee2b9401684970452009c07d80dd010601ec045814b021600cc020800b0072008c02280f5212901163978f30808300041cf801d058900ce80a901109363c5a016c1050159009e056847708f6011403b802d004e1b42016d0911e5e41fc020815900660a24406904d0fee10b41178643212d009e0d28077011602b423d847703a204c40bf804501f60374041807b0006012421080530462012c0268039004e43bc18a802c809b00040264053815a05fc06e808300161c6c0378031003a04fc161404b815a11ec23b807703a204c40258002809b0e841cf81210296007402d404b9e86126c86240498092410a016c14f0096006c87f802c8097084c7a180ab1845009e3678027260e)) (q (ReplayFast.packedGroup 3 0x69405a80b10011002e0d281568013000c13a4007834a000c0ab4005800606945634003800a036c0018101001202dc04780070206003409c868101cd0026103808f000a036c09b816c800f001400594c8800b00140a880010076000c0428007001e000400c8115050600240cd80ad025a042c00885b9044a0e4447d8103035e08a414b80370e8e04747d440118006003c000800903360a6402894c90589001e0018089000a00240038233001e040c0808051008606bc0f386c5033e02143a38421006253240064005800a02dc007c08f01120af2004c001025e00ea001c0170012000c0734009815a000400580890af6) (q (ReplayFast.packedGroup 2 0x4003800500121d9c578400981b6000c0008005034a02d4058802a800b000c00294070015001e00181a5000a000457b94070291000606d8003034a00140008345000e02641c8836f016a01e40e885a101620364057820f0b7208a48c580291f0e002410980cb15762c64576942f05f20b2c2ee400981b6) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28918 : (runProg 6 (evenMask 217) (s28918,get4 s28918 0) p28918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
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
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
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
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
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
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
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
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h35 h60 h64 h80 h88 h99 h103 h104 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R Z7400 u80 80),(R u1 Z3 1)⟩,⟨Z746,Z4514,Z746,Z746⟩,⟨(R u29 Z1565 29),Z5148,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u64 Z2452 64),Z6062,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z179,(R (R Z3986 u8 8) u20 20),(R Z7649 u88 88),Z179⟩,⟨Z1029,(R Z4732 u127 127),Z1029,Z1029⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5341 u20 20),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u120 Z2673 120),Z6527,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4130,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1281 93),(R Z4857 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2174,(R Z5531 u127 127),Z2174,Z2174⟩,⟨(R Z2995 u124 124),(R (R Z6852 u35 35) u99 99),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z560,(R Z4295 u20 20),Z560,Z560⟩,⟨(R u60 Z1432 60),Z5002,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2297 45),(R Z5701 u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3359,(R Z7196 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R (R (R Z7435 u35 35) u80 80) u99 99),(R u65 Z31 65)⟩,⟨Z790,Z4546,Z790,Z790⟩,⟨(R u64 Z1626 64),(R Z5192 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2511 113),Z6194,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4024 u8 8),Z7691,(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),(R Z4757 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1945,(R Z5371 u20 20),Z1945,Z1945⟩,⟨(R u120 Z2771 120),(R (R Z6582 u35 35) u99 99),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z483,Z4166,Z483,Z483⟩,⟨Z1329,(R (R Z4893 u8 8) u127 127),Z1329,Z1329⟩,⟨(R Z2213 u35 35),Z5589,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6940 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z582,Z4350,Z582,Z582⟩,⟨(R Z1465 u124 124),Z5040,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2317 109),Z5738,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3460,Z7245,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R (R (R Z7459 u35 35) u80 80) u99 99),(R u65 Z65 65)⟩,⟨Z920,Z4600,Z920,Z920⟩,⟨Z1727,Z5253,Z1727,Z1727⟩,⟨(R u49 Z2529 49),(R Z6310 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z287,(R Z4058 u20 20),(R (R (R Z7733 u35 35) u99 99) u104 104),Z287⟩,⟨Z1131,(R (R Z4788 u8 8) u20 20),Z1131,Z1131⟩,⟨(R Z1976 u104 104),(R (R Z5417 u20 20) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z6755 u35 35) u99 99),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z506,Z4203,Z506,Z506⟩,⟨Z1358,Z4926,Z1358,Z1358⟩,⟨(R u60 Z2245 60),Z5623,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7002 u35 35) u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z606,Z4426,Z606,Z606⟩,⟨(R u93 Z1493 93),(R Z5072 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),(R Z5788 u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3536,Z7290,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,Z7561,(R u65 Z117 65)⟩,⟨Z968,(R Z4671 u127 127),Z968,Z968⟩,⟨Z1830,(R Z5284 u127 127),Z1830,Z1830⟩,⟨(R u49 Z2577 49),Z6440,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z329,Z4099,(R (R Z7780 u35 35) u99 99),Z329⟩,⟨Z1190,(R (R Z4825 u8 8) u127 127),Z1190,Z1190⟩,⟨(R u109 Z2115 109),(R Z5472 u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,(R (R Z6809 u35 35) u99 99),Z2946,Z2946⟩⟩,⟨⟨Z541,Z4236,Z541,Z541⟩,⟨Z1396,Z4964,Z1396,Z1396⟩,⟨(R u60 Z2262 60),Z5661,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z7116 u88 88),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨Z692,Z4470,Z692,Z692⟩,⟨(R u93 Z1527 93),Z5118,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,(R Z5856 u127 127),Z2382,Z2382⟩,⟨Z3583,(R Z7340 u88 88),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R Z7412 u80 80),(R u65 Z19 65)⟩,⟨(R Z771 u80 80),Z4519,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1569 29),Z5155,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6070 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z185,(R Z3992 u8 8),(R (R (R Z7654 u35 35) u88 88) u99 99),Z185⟩,⟨(R Z1036 u88 88),(R Z4738 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u45 Z1879 45),(R Z5350 u20 20),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2713 113),(R (R Z6536 u35 35) u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),(R Z4863 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,(R Z5541 u127 127),Z2178,Z2178⟩,⟨(R u60 Z3000 60),Z6875,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z564,(R (R Z4310 u20 20) u127 127),Z564,Z564⟩,⟨Z1442,Z5007,Z1442,Z1442⟩,⟨(R u45 Z2301 45),Z5712,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3422,Z7210,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3724,(R Z7439 u80 80),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4551 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5203 u20 20),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),(R Z6235 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,(R Z4042 u8 8),(R (R (R Z7697 u35 35) u99 99) u104 104),Z247⟩,⟨Z1098,(R Z4763 u8 8),Z1098,Z1098⟩,⟨Z1949,(R Z5377 u20 20),Z1949,Z1949⟩,⟨(R u120 Z2775 120),(R (R Z6590 u35 35) u99 99),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z489,Z4172,Z489,Z489⟩,⟨Z1342,Z4904,Z1342,Z1342⟩,⟨Z2222,Z5599,Z2222,Z2222⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6965,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z587,(R Z4366 u127 127),Z587,Z587⟩,⟨(R u29 Z1477 29),(R Z5046 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),(R Z5746 u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3467,(R (R (R Z7257 u35 35) u99 99) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R Z7468 u80 80),(R u65 Z69 65)⟩,⟨Z926,(R Z4618 u127 127),Z926,Z926⟩,⟨Z1737,Z5259,Z1737,Z1737⟩,⟨(R u113 Z2549 113),(R (R (R Z6316 u35 35) u80 80) u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z293,Z4071,(R (R Z7738 u35 35) u99 99),Z293⟩,⟨(R Z1143 u88 88),(R (R (R Z4798 u8 8) u20 20) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5436,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z6770 u35 35) u99 99),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z510,Z4211,Z510,Z510⟩,⟨Z1369,Z4932,Z1369,Z1369⟩,⟨Z2249,(R Z5637 u127 127),Z2249,Z2249⟩,⟨Z3183,(R (R Z7007 u35 35) u99 99),Z3183,Z3183⟩⟩,⟨⟨(R Z613 u80 80),Z4434,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5078 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),(R Z5801 u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3560,(R (R (R Z7298 u35 35) u80 80) u99 99),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3880,(R (R Z7579 u35 35) u99 99),(R Z139 u99 99)⟩,⟨Z979,Z4686,Z979,Z979⟩,⟨Z1834,Z5298,Z1834,Z1834⟩,⟨(R u113 Z2602 113),(R (R (R Z6460 u35 35) u88 88) u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4104,(R (R Z7789 u35 35) u99 99),(R u103 Z333 103)⟩,⟨(R Z1197 u88 88),(R Z4831 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2136,Z5489,Z2136,Z2136⟩,⟨(R u60 Z2959 60),(R Z6826 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z545,(R Z4251 u127 127),Z545,Z545⟩,⟨Z1410,Z4974,Z1410,Z1410⟩,⟨Z2273,Z5670,Z2273,Z2273⟩,⟨(R u64 Z3280 64),(R (R Z7143 u35 35) u99 99),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z696,Z4480,Z696,Z696⟩,⟨(R u93 Z1531 93),(R Z5126 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),(R Z5982 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3595,(R Z7345 u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,(R (R Z7424 u80 80) u88 88),(R u65 Z23 65)⟩,⟨Z776,Z4528,Z776,Z776⟩,⟨(R u93 Z1590 93),Z5163,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),Z6090,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z189,(R Z4003 u8 8),(R (R Z7661 u88 88) u104 104),Z189⟩,⟨(R Z1040 u88 88),(R Z4746 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5357 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,Z6562,Z2731,Z2731⟩⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,⟨Z1310,(R Z4871 u8 8),Z1310,Z1310⟩,⟨Z2185,Z5554,Z2185,Z2185⟩,⟨Z3018,Z6912,Z3018,Z3018⟩⟩,⟨⟨Z570,Z4322,Z570,Z570⟩,⟨Z1450,Z5016,Z1450,Z1450⟩,⟨(R u45 Z2306 45),Z5719,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3437,(R (R (R Z7229 u35 35) u88 88) u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R Z7446 u80 80),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4570,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5230,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6251,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z275,(R (R Z4047 u8 8) u127 127),(R (R Z7702 u35 35) u99 99),Z275⟩,⟨Z1107,(R Z4769 u8 8),Z1107,Z1107⟩,⟨Z1967,(R Z5385 u20 20),Z1967,Z1967⟩,⟨Z2785,(R Z6606 u104 104),Z2785,Z2785⟩⟩,⟨⟨Z497,(R Z4186 u127 127),Z497,Z497⟩,⟨Z1348,Z4911,Z1348,Z1348⟩,⟨(R Z2237 u99 99),(R Z5607 u127 127),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z6979 u88 88),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z591,Z4374,Z591,Z591⟩,⟨(R u93 Z1485 93),(R Z5057 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),(R Z5760 u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3491,(R Z7265 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,Z7525,(R u1 Z89 1)⟩,⟨Z932,Z4652,Z932,Z932⟩,⟨Z1756,Z5270,Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z6362,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z297,Z4080,(R (R (R Z7769 u35 35) u99 99) u104 104),Z297⟩,⟨(R Z1147 u88 88),(R Z4803 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z5453 u127 127),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R Z6779 u80 80),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z518,Z4219,Z518,Z518⟩,⟨Z1380,(R Z4941 u20 20),Z1380,Z1380⟩,⟨(R u60 Z2254 60),Z5645,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3208 u128 128),Z7028,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4447,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z5087 u20 20) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),(R Z5810 u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3568,Z7309,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3885,Z7630,(R (R Z164 u8 8) u20 20)⟩,⟨Z984,Z4702,Z984,Z984⟩,⟨Z1838,(R Z5312 u127 127),Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R Z6474 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4118 u127 127),(R Z7806 u104 104),(R u103 Z341 103)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z4838 u8 8),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2158,(R Z5502 u127 127),Z2158,Z2158⟩,⟨Z2965,Z6836,Z2965,Z2965⟩⟩,⟨⟨Z550,(R Z4262 u20 20),Z550,Z550⟩,⟨Z1414,Z4981,Z1414,Z1414⟩,⟨Z2281,Z5675,Z2281,Z2281⟩,⟨Z3327,(R Z7188 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z720 u80 80),Z4493,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1535 93),Z5136,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5996 u35 35) u99 99),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3615,(R (R Z7364 u35 35) u99 99),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,(R (R Z7430 u80 80) u88 88),(R u65 Z27 65)⟩,⟨Z783,Z4534,Z783,Z783⟩,⟨Z1606,(R Z5177 u127 127),Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z6179,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z193,(R Z4012 u8 8),(R Z7683 u88 88),Z193⟩,⟨(R u93 Z1070 93),(R (R Z4752 u8 8) u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,(R Z5364 u20 20),Z1936,Z1936⟩,⟨(R Z2757 u56 56),(R (R Z6573 u35 35) u99 99),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,⟨Z1322,(R Z4887 u8 8),Z1322,Z1322⟩,⟨Z2189,Z5579,Z2189,Z2189⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6935 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z576,Z4332,Z576,Z576⟩,⟨(R Z1461 u124 124),Z5027,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2313 109),Z5732,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3454,Z7238,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R (R (R Z7454 u35 35) u80 80) u99 99),(R u1 Z45 1)⟩,⟨Z900,(R Z4588 u127 127),Z900,Z900⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5242,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6294 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z282,Z4052,(R Z7709 u104 104),Z282⟩,⟨Z1116,(R Z4779 u8 8),Z1116,Z1116⟩,⟨(R Z1972 u104 104),(R Z5401 u20 20),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6658,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z501,Z4194,Z501,Z501⟩,⟨Z1354,(R Z4920 u127 127),Z1354,Z1354⟩,⟨(R Z2241 u99 99),Z5615,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6987,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z599,Z4404,Z599,Z599⟩,⟨(R u93 Z1489 93),Z5064,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z5777,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3527,Z7280,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R (R Z7532 u35 35) u99 99),(R u1 Z100 1)⟩,⟨Z953,Z4666,Z953,Z953⟩,⟨Z1762,(R Z5276 u127 127),Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z6390,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z314,Z4094,(R (R (R Z7774 u35 35) u99 99) u104 104),Z314⟩,⟨Z1158,(R Z4811 u8 8),Z1158,Z1158⟩,⟨Z2083,(R Z5463 u127 127),Z2083,Z2083⟩,⟨(R u113 Z2928 113),(R Z6788 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z530,Z4231,Z530,Z530⟩,⟨Z1384,(R Z4950 u20 20),Z1384,Z1384⟩,⟨(R u60 Z2258 60),Z5654,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7065,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4462,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5101 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2362 109),Z5845,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3574,Z7329,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z173,(R Z3978 u8 8),(R Z7640 u88 88),Z173⟩,⟨Z1017,(R Z4707 u127 127),Z1017,Z1017⟩,⟨Z1860,(R (R Z5326 u20 20) u127 127),Z1860,Z1860⟩,⟨(R u120 Z2660 120),(R (R Z6498 u35 35) u99 99),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z380,Z4123,Z380,Z380⟩,⟨(R u29 Z1255 29),(R (R Z4848 u8 8) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2162,Z5519,Z2162,Z2162⟩,⟨Z2990,(R (R (R Z6848 u35 35) u99 99) u104 104),Z2990,Z2990⟩⟩,⟨⟨Z556,(R Z4280 u20 20),Z556,Z556⟩,⟨(R u60 Z1423 60),Z4991,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2291 u124 124),(R Z5692 u127 127),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3341,(R Z7192 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z729,Z4506,Z729,Z729⟩,⟨(R u29 Z1555 29),Z5141,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6046,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3635,Z7381,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3671,(R (R (R Z7402 u35 35) u80 80) u99 99),(R u1 Z8 1)⟩,⟨Z747,Z4515,Z747,Z747⟩,⟨(R u29 Z1566 29),Z5150,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u64 Z2454 64),(R (R Z6066 u35 35) u99 99),(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z180,(R (R Z3987 u8 8) u20 20),(R Z7650 u88 88),Z180⟩,⟨Z1030,(R Z4733 u8 8),Z1030,Z1030⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5342 u20 20),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R Z2678 u124 124),(R (R Z6533 u35 35) u99 99),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4134,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1286 93),(R (R Z4858 u8 8) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2175,Z5533,Z2175,Z2175⟩,⟨(R Z2996 u124 124),(R (R Z6853 u35 35) u99 99),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z561,(R Z4296 u20 20),Z561,Z561⟩,⟨(R Z1434 u20 20),Z5003,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2298 45),(R Z5707 u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3375,(R Z7197 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R (R Z7436 u80 80) u104 104),(R u65 Z32 65)⟩,⟨Z793,Z4547,Z793,Z793⟩,⟨Z1627,(R Z5193 u20 20),Z1627,Z1627⟩,⟨(R u113 Z2512 113),(R (R Z6198 u35 35) u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4027 u8 8),Z7692,(R u65 Z232 65)⟩,⟨Z1091,(R Z4758 u8 8),Z1091,Z1091⟩,⟨Z1946,(R (R Z5372 u20 20) u127 127),Z1946,Z1946⟩,⟨(R u120 Z2772 120),(R (R Z6584 u35 35) u99 99),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z484,Z4167,Z484,Z484⟩,⟨Z1330,(R Z4896 u8 8),Z1330,Z1330⟩,⟨(R Z2214 u35 35),Z5593,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u60 Z3054 60),(R Z6941 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z583,Z4351,Z583,Z583⟩,⟨(R u29 Z1472 29),(R Z5041 u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),Z5741,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3462,Z7246,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R (R Z7462 u80 80) u104 104),(R u65 Z66 65)⟩,⟨Z921,Z4603,Z921,Z921⟩,⟨Z1730,Z5256,Z1730,Z1730⟩,⟨(R u49 Z2530 49),(R (R (R Z6313 u35 35) u80 80) u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z288,Z4062,(R (R Z7734 u35 35) u99 99),Z288⟩,⟨Z1138,(R (R Z4792 u8 8) u20 20),Z1138,Z1138⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z5430 u127 127),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨(R u103 Z2832 103),Z6759,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z507,Z4206,Z507,Z507⟩,⟨Z1359,Z4927,Z1359,Z1359⟩,⟨Z2246,(R Z5624 u127 127),Z2246,Z2246⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7003 u35 35) u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z607,Z4427,Z607,Z607⟩,⟨(R u93 Z1494 93),(R Z5073 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),Z5796,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3545,(R Z7294 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3877,(R Z7567 u88 88),(R u65 Z125 65)⟩,⟨Z969,(R Z4672 u127 127),Z969,Z969⟩,⟨Z1831,Z5293,Z1831,Z1831⟩,⟨(R u49 Z2579 49),(R Z6450 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4100,(R (R Z7782 u35 35) u99 99),(R u103 Z330 103)⟩,⟨Z1192,(R Z4827 u8 8),Z1192,Z1192⟩,⟨(R u109 Z2116 109),Z5474,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2949 60),(R Z6819 u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z542,Z4246,Z542,Z542⟩,⟨Z1406,(R Z4965 u127 127),Z1406,Z1406⟩,⟨Z2269,(R Z5662 u127 127),Z2269,Z2269⟩,⟨(R u64 Z3274 64),(R (R Z7138 u35 35) u99 99),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z693,Z4471,Z693,Z693⟩,⟨(R u93 Z1528 93),Z5120,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),(R Z5862 u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3589,(R Z7341 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R Z7416 u80 80),(R u65 Z20 65)⟩,⟨(R Z772 u80 80),Z4520,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5156 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6074,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z186,(R Z3994 u8 8),(R (R (R Z7655 u35 35) u88 88) u99 99),Z186⟩,⟨(R Z1037 u88 88),(R Z4740 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z1880 45),(R (R Z5351 u20 20) u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2714 113),(R Z6538 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4143,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),(R Z4866 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2182,Z5546,Z2182,Z2182⟩,⟨(R u60 Z3005 60),(R Z6902 u80 80),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z565,(R (R Z4312 u20 20) u127 127),Z565,Z565⟩,⟨Z1444,Z5010,Z1444,Z1444⟩,⟨(R u45 Z2302 45),Z5715,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3432,Z7212,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R Z7441 u80 80),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4552 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5207 u20 20) u127 127),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2516 113),Z6238,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z267,(R Z4043 u8 8),(R (R Z7698 u35 35) u99 99),Z267⟩,⟨Z1099,(R Z4766 u8 8),Z1099,Z1099⟩,⟨Z1950,(R Z5380 u20 20),Z1950,Z1950⟩,⟨(R u120 Z2776 120),(R (R Z6592 u35 35) u99 99),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z491,Z4182,Z491,Z491⟩,⟨Z1343,(R Z4905 u20 20),Z1343,Z1343⟩,⟨Z2225,Z5601,Z2225,Z2225⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6968,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z588,(R Z4367 u127 127),Z588,Z588⟩,⟨(R u29 Z1481 29),Z5049,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2322 109),(R Z5752 u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3469,(R (R Z7259 u35 35) u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,Z7498,(R u65 Z70 65)⟩,⟨Z927,(R Z4619 u127 127),Z927,Z927⟩,⟨Z1749,Z5263,Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R Z6322 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z294,Z4074,(R (R Z7739 u35 35) u99 99),Z294⟩,⟨(R Z1144 u88 88),(R Z4800 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5438,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6774,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z511,Z4212,Z511,Z511⟩,⟨Z1370,Z4935,Z1370,Z1370⟩,⟨(R u60 Z2250 60),Z5638,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3205 u128 128),(R Z7010 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z616 u80 80),Z4442,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5079 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2339 45),Z5802,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3563,(R Z7300 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z7581,Z141⟩,⟨Z981,Z4687,Z981,Z981⟩,⟨Z1835,(R Z5302 u127 127),Z1835,Z1835⟩,⟨(R u113 Z2603 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z334,Z4114,(R (R Z7794 u35 35) u99 99),Z334⟩,⟨(R Z1198 u88 88),(R Z4833 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2151,(R Z5493 u127 127),Z2151,Z2151⟩,⟨(R u60 Z2960 60),Z6829,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z546,(R Z4252 u127 127),Z546,Z546⟩,⟨Z1411,(R Z4978 u127 127),Z1411,Z1411⟩,⟨Z2275,(R Z5671 u127 127),Z2275,Z2275⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7183,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z714,Z4487,Z714,Z714⟩,⟨(R u93 Z1532 93),Z5128,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),Z5990,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3596,Z7351,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R (R (R (R Z7425 u35 35) u80 80) u88 88) u99 99),(R u65 Z24 65)⟩,⟨Z778,Z4530,Z778,Z778⟩,⟨(R u93 Z1591 93),(R Z5164 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2495 49),(R (R Z6134 u35 35) u99 99),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z190,(R Z4006 u8 8),(R (R Z7664 u88 88) u104 104),Z190⟩,⟨(R Z1041 u88 88),(R Z4749 u8 8),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5358 u20 20),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2734,Z6564,Z2734,Z2734⟩⟩,⟨⟨Z459,Z4151,Z459,Z459⟩,⟨Z1315,(R Z4874 u8 8),Z1315,Z1315⟩,⟨Z2186,(R Z5558 u127 127),Z2186,Z2186⟩,⟨Z3041,Z6914,Z3041,Z3041⟩⟩,⟨⟨Z572,Z4327,Z572,Z572⟩,⟨Z1451,Z5019,Z1451,Z1451⟩,⟨(R u45 Z2307 45),Z5720,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3439,(R Z7232 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R Z7447 u80 80),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4571,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5234 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2520 113),Z6252,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z276,(R (R Z4048 u8 8) u127 127),(R (R Z7703 u35 35) u99 99),Z276⟩,⟨Z1108,(R Z4773 u8 8),Z1108,Z1108⟩,⟨Z1968,(R Z5388 u20 20),Z1968,Z1968⟩,⟨Z2787,(R Z6617 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z498,(R Z4187 u127 127),Z498,Z498⟩,⟨Z1349,Z4912,Z1349,Z1349⟩,⟨Z2238,Z5608,Z2238,Z2238⟩,⟨(R u60 Z3067 60),Z6982,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z593,Z4378,Z593,Z593⟩,⟨(R u93 Z1486 93),Z5058,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z5769,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3493,(R Z7266 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,Z7528,(R u1 Z90 1)⟩,⟨Z933,Z4654,Z933,Z933⟩,⟨Z1759,Z5271,Z1759,Z1759⟩,⟨(R u113 Z2554 113),(R (R Z6366 u35 35) u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z298,Z4083,(R (R (R Z7770 u35 35) u99 99) u104 104),Z298⟩,⟨Z1148,(R Z4804 u8 8),Z1148,Z1148⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z5455,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u49 Z2895 49),(R Z6782 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z519,Z4220,Z519,Z519⟩,⟨Z1381,(R Z4943 u20 20),Z1381,Z1381⟩,⟨Z2255,(R Z5646 u127 127),Z2255,Z2255⟩,⟨Z3209,(R Z7038 u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4450,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),Z5093,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),(R Z5816 u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3569,(R Z7320 u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3886,(R Z7633 u88 88),(R (R Z166 u8 8) u20 20)⟩,⟨Z985,Z4703,Z985,Z985⟩,⟨(R Z1842 u35 35),(R Z5317 u20 20),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u113 Z2616 113),(R Z6482 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4119 u127 127),(R Z7815 u104 104),(R u103 Z344 103)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z4840 u8 8),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2159,(R Z5508 u127 127),Z2159,Z2159⟩,⟨Z2978,(R (R Z6839 u35 35) u99 99),Z2978,Z2978⟩⟩,⟨⟨Z551,(R Z4266 u20 20),Z551,Z551⟩,⟨Z1416,Z4986,Z1416,Z1416⟩,⟨Z2283,Z5678,Z2283,Z2283⟩,⟨Z3333,(R Z7189 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z721 u80 80),Z4494,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1536 93),(R Z5137 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2412 109),(R Z5998 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3620,(R (R Z7365 u35 35) u99 99),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3713,(R (R Z7431 u80 80) u88 88),(R u65 Z28 65)⟩,⟨Z784,Z4535,Z784,Z784⟩,⟨Z1623,(R Z5182 u127 127),Z1623,Z1623⟩,⟨(R u113 Z2508 113),(R Z6186 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4015 u8 8),(R Z7685 u88 88),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),(R Z4753 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,(R Z5366 u20 20),Z1937,Z1937⟩,⟨(R u120 Z2762 120),(R (R Z6576 u35 35) u99 99),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z474,Z4162,Z474,Z474⟩,⟨Z1323,(R (R Z4888 u8 8) u127 127),Z1323,Z1323⟩,⟨(R Z2210 u35 35),(R Z5580 u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6936 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z577,Z4334,Z577,Z577⟩,⟨(R Z1462 u124 124),(R Z5028 u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2314 109),Z5733,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3455,(R Z7240 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R (R (R Z7455 u35 35) u80 80) u99 99),(R u65 Z62 65)⟩,⟨(R Z904 u20 20),Z4595,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5245,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z6302 u80 80) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z284,Z4054,(R Z7710 u104 104),Z284⟩,⟨Z1117,(R Z4782 u8 8),Z1117,Z1117⟩,⟨(R Z1973 u104 104),(R (R Z5407 u20 20) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 Z2817 120),(R (R Z6722 u35 35) u99 99),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z502,Z4195,Z502,Z502⟩,⟨Z1355,(R Z4921 u20 20),Z1355,Z1355⟩,⟨Z2242,(R Z5616 u127 127),Z2242,Z2242⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6990,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z600,Z4414,Z600,Z600⟩,⟨(R u93 Z1490 93),Z5067,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R Z5778 u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3528,Z7281,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R (R Z7536 u35 35) u99 99),(R u1 Z102 1)⟩,⟨(R Z959 u20 20),Z4667,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1763,Z5279,Z1763,Z1763⟩,⟨(R u113 Z2558 113),(R (R Z6414 u35 35) u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z317,Z4095,(R (R Z7776 u35 35) u99 99),Z317⟩,⟨Z1161,(R (R Z4812 u8 8) u127 127),Z1161,Z1161⟩,⟨(R u45 Z2084 45),Z5464,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),(R Z6790 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,Z4232,Z531,Z531⟩,⟨Z1385,(R (R Z4951 u20 20) u127 127),Z1385,Z1385⟩,⟨(R u60 Z2259 60),Z5656,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u64 Z3267 64),(R (R Z7070 u80 80) u88 88),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z671,(R Z4466 u127 127),Z671,Z671⟩,⟨(R u29 Z1508 29),Z5110,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),(R Z5846 u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3575,Z7330,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z174,(R Z3979 u8 8),(R Z7641 u88 88),Z174⟩,⟨Z1019,(R Z4708 u127 127),Z1019,Z1019⟩,⟨Z1864,(R Z5335 u20 20),Z1864,Z1864⟩,⟨(R u120 Z2661 120),(R (R Z6500 u35 35) u99 99),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4124,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1260 29),(R Z4849 u8 8),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2164,(R Z5520 u127 127),Z2164,Z2164⟩,⟨Z2991,(R (R Z6849 u35 35) u99 99),Z2991,Z2991⟩⟩,⟨⟨Z557,(R Z4286 u20 20),Z557,Z557⟩,⟨Z1425,Z4997,Z1425,Z1425⟩,⟨(R Z2292 u124 124),Z5693,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3351,(R (R (R Z7193 u35 35) u80 80) u99 99),Z3351,Z3351⟩⟩,⟨⟨Z741,Z4507,Z741,Z741⟩,⟨(R u29 Z1556 29),Z5143,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,(R Z6054 u88 88),Z2435,Z2435⟩,⟨Z3637,Z7385,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R Z7408 u80 80),(R u1 Z12 1)⟩,⟨Z748,Z4516,Z748,Z748⟩,⟨(R u29 Z1567 29),Z5151,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u64 Z2455 64),(R (R Z6067 u35 35) u99 99),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z181,(R Z3990 u8 8),(R (R (R (R Z7652 u35 35) u88 88) u99 99) u104 104),Z181⟩,⟨Z1031,(R Z4734 u8 8),Z1031,Z1031⟩,⟨(R Z1870 u104 104),(R Z5345 u20 20),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2682 49),(R (R Z6534 u35 35) u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,⟨(R u93 Z1287 93),(R Z4859 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2176,Z5537,Z2176,Z2176⟩,⟨(R Z2998 u124 124),(R (R Z6854 u35 35) u99 99),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z562,(R Z4306 u20 20),Z562,Z562⟩,⟨Z1440,Z5005,Z1440,Z1440⟩,⟨(R u45 Z2299 45),Z5710,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3382,(R Z7198 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3721,(R Z7437 u80 80),(R u65 Z34 65)⟩,⟨Z796,Z4548,Z796,Z796⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5197 u20 20),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),(R (R Z6200 u35 35) u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4031 u8 8),Z7694,(R u65 Z233 65)⟩,⟨Z1095,(R Z4759 u8 8),Z1095,Z1095⟩,⟨Z1947,(R Z5373 u20 20),Z1947,Z1947⟩,⟨(R u120 Z2773 120),(R (R Z6586 u35 35) u99 99),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z486,Z4170,Z486,Z486⟩,⟨Z1332,(R (R Z4897 u8 8) u127 127),Z1332,Z1332⟩,⟨(R Z2215 u35 35),(R Z5597 u127 127),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u60 Z3055 60),Z6954,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z584,Z4352,Z584,Z584⟩,⟨(R u29 Z1473 29),Z5042,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z5742 u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3463,(R (R Z7248 u35 35) u99 99),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R (R Z7463 u80 80) u104 104),(R u65 Z67 65)⟩,⟨Z922,Z4615,Z922,Z922⟩,⟨Z1735,(R Z5257 u127 127),Z1735,Z1735⟩,⟨(R u49 Z2531 49),(R (R (R Z6314 u35 35) u80 80) u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z289,Z4066,(R (R Z7735 u35 35) u99 99),Z289⟩,⟨Z1140,(R (R Z4794 u8 8) u20 20),Z1140,Z1140⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z5432,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R u120 Z2867 120),Z6761,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z508,Z4208,Z508,Z508⟩,⟨Z1360,Z4928,Z1360,Z1360⟩,⟨Z2247,Z5633,Z2247,Z2247⟩,⟨Z3158,(R (R Z7004 u35 35) u99 99),Z3158,Z3158⟩⟩,⟨⟨Z611,Z4430,Z611,Z611⟩,⟨(R u93 Z1495 93),(R Z5075 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z5797,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3546,(R (R Z7295 u80 80) u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R Z7575 u88 88),(R u65 Z126 65)⟩,⟨Z970,Z4675,Z970,Z970⟩,⟨Z1832,Z5296,Z1832,Z1832⟩,⟨(R u49 Z2588 49),(R Z6454 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z331,Z4102,(R (R Z7784 u35 35) u99 99),Z331⟩,⟨Z1193,(R Z4828 u8 8),Z1193,Z1193⟩,⟨(R u109 Z2122 109),Z5476,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2950 60),(R (R (R Z6820 u35 35) u88 88) u99 99),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z543,Z4247,Z543,Z543⟩,⟨Z1407,Z4966,Z1407,Z1407⟩,⟨Z2270,Z5666,Z2270,Z2270⟩,⟨(R u64 (R u60 Z3276 60) 64),(R (R Z7140 u35 35) u99 99),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z694,Z4475,Z694,Z694⟩,⟨(R u93 Z1529 93),Z5122,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),(R Z5868 u127 127),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3591,Z7343,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R Z7419 u80 80),(R u65 Z21 65)⟩,⟨(R Z773 u80 80),Z4526,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),Z5158,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z6078,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z187,(R Z3998 u8 8),(R (R (R Z7657 u35 35) u88 88) u99 99),Z187⟩,⟨(R Z1038 u88 88),(R Z4741 u8 8),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5352 u20 20),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2719 113),Z6546,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4146,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,(R (R Z4867 u8 8) u127 127),Z1304,Z1304⟩,⟨Z2183,Z5549,Z2183,Z2183⟩,⟨(R u60 Z3006 60),(R (R Z6908 u35 35) u99 99),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z566,Z4314,Z566,Z566⟩,⟨Z1445,(R Z5011 u127 127),Z1445,Z1445⟩,⟨(R u45 Z2303 45),(R Z5716 u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3433,Z7224,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R (R (R Z7444 u35 35) u80 80) u99 99),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4555,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5217,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2517 113),(R Z6246 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4044 u8 8),(R (R Z7699 u35 35) u99 99),(R Z269 u8 8)⟩,⟨Z1101,(R (R Z4767 u8 8) u127 127),Z1101,Z1101⟩,⟨Z1956,(R (R Z5381 u20 20) u127 127),Z1956,Z1956⟩,⟨Z2778,(R (R Z6594 u35 35) u99 99),Z2778,Z2778⟩⟩,⟨⟨Z492,Z4183,Z492,Z492⟩,⟨Z1346,Z4906,Z1346,Z1346⟩,⟨Z2231,Z5603,Z2231,Z2231⟩,⟨(R u60 Z3061 60),(R Z6971 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z589,(R Z4368 u127 127),Z589,Z589⟩,⟨(R u29 Z1483 29),(R Z5050 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z5756,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3488,(R (R Z7262 u35 35) u99 99),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R (R (R Z7503 u35 35) u88 88) u99 99),(R u65 Z71 65)⟩,⟨Z930,(R Z4620 u127 127),Z930,Z930⟩,⟨Z1753,Z5266,Z1753,Z1753⟩,⟨(R u113 Z2551 113),(R Z6338 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z295,Z4078,Z7752,Z295⟩,⟨(R Z1145 u88 88),(R Z4801 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2041,(R Z5442 u127 127),Z2041,Z2041⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),Z6776,(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z512,Z4216,Z512,Z512⟩,⟨Z1374,(R Z4936 u127 127),Z1374,Z1374⟩,⟨(R u60 Z2252 60),Z5641,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3206 u128 128),(R Z7013 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z617 u80 80),Z4443,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1500,(R Z5081 u20 20),Z1500,Z1500⟩,⟨(R u109 Z2356 109),(R Z5806 u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3564,(R Z7302 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3882,(R (R Z7598 u35 35) u99 99),(R (R Z162 u8 8) u20 20)⟩,⟨Z982,(R Z4691 u127 127),Z982,Z982⟩,⟨Z1836,Z5305,Z1836,Z1836⟩,⟨(R u113 Z2605 113),(R Z6466 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4115,(R Z7801 u104 104),(R u103 Z335 103)⟩,⟨(R Z1199 u88 88),(R Z4836 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2156,(R Z5498 u127 127),Z2156,Z2156⟩,⟨(R u60 Z2961 60),(R (R Z6830 u35 35) u99 99),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z547,(R Z4254 u20 20),Z547,Z547⟩,⟨Z1412,Z4979,Z1412,Z1412⟩,⟨Z2277,Z5673,Z2277,Z2277⟩,⟨Z3318,Z7185,Z3318,Z3318⟩⟩,⟨⟨(R Z718 u80 80),Z4491,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1533 93),Z5132,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2398 45),(R (R Z5993 u35 35) u99 99),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3613,(R (R Z7353 u35 35) u99 99),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R (R (R Z7426 u80 80) u88 88) u104 104),(R u65 Z25 65)⟩,⟨Z780,Z4531,Z780,Z780⟩,⟨(R u93 Z1593 93),Z5173,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),(R (R Z6136 u35 35) u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z191,(R Z4007 u8 8),(R (R Z7665 u88 88) u104 104),Z191⟩,⟨(R u29 Z1044 29),(R (R Z4750 u8 8) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5362 u20 20) u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2753,(R (R (R Z6570 u35 35) u99 99) u104 104),Z2753,Z2753⟩⟩,⟨⟨Z466,Z4152,Z466,Z466⟩,⟨Z1316,(R (R Z4875 u8 8) u127 127),Z1316,Z1316⟩,⟨Z2187,Z5567,Z2187,Z2187⟩,⟨Z3045,(R (R Z6923 u35 35) u99 99),Z3045,Z3045⟩⟩,⟨⟨Z573,Z4328,Z573,Z573⟩,⟨Z1453,(R Z5020 u127 127),Z1453,Z1453⟩,⟨(R u45 Z2308 45),Z5723,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3451,(R Z7233 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R Z7448 u80 80),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4572,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5237,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z6258 u35 35) u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z277,Z4050,(R Z7706 u104 104),Z277⟩,⟨Z1111,(R Z4774 u8 8),Z1111,Z1111⟩,⟨Z1969,(R (R Z5389 u20 20) u127 127),Z1969,Z1969⟩,⟨Z2802,Z6631,Z2802,Z2802⟩⟩,⟨⟨Z499,(R Z4188 u127 127),Z499,Z499⟩,⟨Z1351,Z4916,Z1351,Z1351⟩,⟨(R Z2239 u99 99),Z5610,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z6984 u104 104),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z594,Z4384,Z594,Z594⟩,⟨(R u93 Z1487 93),Z5062,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z5772,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3495,(R Z7269 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,Z7529,(R u1 Z91 1)⟩,⟨Z934,Z4655,Z934,Z934⟩,⟨Z1760,Z5272,Z1760,Z1760⟩,⟨(R u113 Z2555 113),(R (R Z6368 u35 35) u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z299,Z4087,(R (R (R Z7771 u35 35) u99 99) u104 104),Z299⟩,⟨Z1154,(R Z4806 u8 8),Z1154,Z1154⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z5459,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u113 Z2921 113),(R (R (R Z6784 u35 35) u80 80) u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z522,Z4227,Z522,Z522⟩,⟨Z1382,(R Z4945 u20 20),Z1382,Z1382⟩,⟨(R u60 Z2256 60),(R Z5652 u127 127),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 Z3216 64),Z7050,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4451,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z5097,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),Z5838,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3570,Z7321,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z3974 u8 8),(R (R Z7635 u88 88) u104 104),(R (R Z167 u8 8) u20 20)⟩,⟨Z986,Z4704,Z986,Z986⟩,⟨Z1858,(R Z5318 u20 20),Z1858,Z1858⟩,⟨Z2628,(R Z6485 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z346 103),(R Z4120 u127 127),Z7840,(R u103 Z346 103)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z4844 u8 8),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2160,Z5510,Z2160,Z2160⟩,⟨Z2979,(R Z6840 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z554,(R Z4270 u20 20),Z554,Z554⟩,⟨(R u60 Z1417 60),Z4989,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2286,(R Z5679 u127 127),Z2286,Z2286⟩,⟨Z3337,(R (R Z7190 u80 80) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z722,Z4495,Z722,Z722⟩,⟨Z1553,Z5138,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6020,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3632,(R (R Z7368 u35 35) u99 99),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3715,(R (R Z7432 u80 80) u88 88),(R u65 Z29 65)⟩,⟨Z787,Z4536,Z787,Z787⟩,⟨(R u64 Z1624 64),Z5185,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2509 113),(R Z6187 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4016 u8 8),(R (R Z7688 u35 35) u99 99),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),(R Z4755 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,(R Z5367 u20 20),Z1940,Z1940⟩,⟨(R u120 Z2763 120),(R (R Z6578 u35 35) u99 99),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z475,Z4163,Z475,Z475⟩,⟨Z1327,(R Z4889 u8 8),Z1327,Z1327⟩,⟨(R Z2211 u35 35),(R Z5586 u127 127),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R Z3049 u124 124),(R (R Z6938 u80 80) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z579,Z4336,Z579,Z579⟩,⟨(R Z1463 u124 124),Z5036,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2315 109),Z5736,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3456,Z7241,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R (R (R Z7456 u35 35) u80 80) u99 99),(R u65 Z63 65)⟩,⟨(R Z906 u20 20),Z4596,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1712,(R Z5246 u127 127),Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R Z6306 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z285,Z4055,Z7714,Z285⟩,⟨Z1119,(R (R Z4783 u8 8) u127 127),Z1119,Z1119⟩,⟨(R Z1974 u104 104),(R Z5410 u20 20),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6749 u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z503,Z4198,Z503,Z503⟩,⟨Z1356,Z4922,Z1356,Z1356⟩,⟨Z2243,Z5618,Z2243,Z2243⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6993 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z601,(R Z4418 u127 127),Z601,Z601⟩,⟨(R u93 Z1491 93),Z5068,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z5781,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3531,Z7284,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R (R Z7537 u35 35) u99 99),(R u65 Z115 65)⟩,⟨(R Z960 u20 20),Z4668,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1818,Z5280,Z1818,Z1818⟩,⟨Z2575,(R (R Z6416 u35 35) u99 99),Z2575,Z2575⟩⟩,⟨⟨(R Z321 u8 8),Z4096,(R (R Z7777 u35 35) u99 99),(R Z321 u8 8)⟩,⟨Z1167,(R Z4815 u8 8),Z1167,Z1167⟩,⟨Z2107,Z5468,Z2107,Z2107⟩,⟨(R u113 Z2934 113),(R (R Z6797 u35 35) u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z533,Z4234,Z533,Z533⟩,⟨Z1394,Z4957,Z1394,Z1394⟩,⟨Z2260,Z5657,Z2260,Z2260⟩,⟨(R u64 Z3268 64),(R Z7071 u80 80),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z682,(R Z4467 u127 127),Z682,Z682⟩,⟨(R u29 Z1509 29),(R Z5114 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),(R Z5852 u127 127),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3578,(R Z7332 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z175,(R Z3982 u8 8),(R (R (R Z7643 u35 35) u88 88) u99 99),Z175⟩,⟨Z1023,(R Z4730 u127 127),Z1023,Z1023⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R Z5339 u20 20) u127 127),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u120 Z2666 120),(R Z6503 u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4126 u20 20),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 Z1261 29),(R Z4850 u8 8),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2165,Z5527,Z2165,Z2165⟩,⟨(R Z2993 u124 124),(R (R Z6850 u35 35) u99 99),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z558,(R Z4290 u20 20),Z558,Z558⟩,⟨(R u60 Z1426 60),Z5000,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2293 u124 124),(R Z5697 u127 127),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3352,(R (R Z7194 u80 80) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z742,(R Z4510 u127 127),Z742,Z742⟩,⟨(R u29 Z1557 29),Z5146,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u64 Z2443 64),(R Z6055 u88 88),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3639,Z7392,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3674,(R (R Z7411 u80 80) u88 88),(R u1 Z18 1)⟩,⟨Z750,Z4518,Z750,Z750⟩,⟨(R u29 Z1568 29),Z5152,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2457,(R (R Z6068 u35 35) u99 99),Z2457,Z2457⟩⟩,⟨⟨Z184,(R Z3991 u8 8),(R (R (R Z7653 u35 35) u88 88) u99 99),Z184⟩,⟨Z1035,(R Z4736 u8 8),Z1035,Z1035⟩,⟨Z1871,(R Z5347 u20 20),Z1871,Z1871⟩,⟨(R u113 Z2708 113),(R (R Z6535 u35 35) u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4139,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),(R Z4861 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2177,Z5540,Z2177,Z2177⟩,⟨Z2999,(R Z6860 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z563,(R Z4308 u20 20),Z563,Z563⟩,⟨Z1441,Z5006,Z1441,Z1441⟩,⟨(R u45 Z2300 45),Z5711,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3417,(R Z7199 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3722,(R Z7438 u80 80),Z35⟩,⟨(R Z802 u8 8),(R Z4550 u127 127),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5202 u20 20),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2514 113),Z6222,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z244,(R Z4032 u8 8),Z7695,Z244⟩,⟨Z1096,(R Z4761 u8 8),Z1096,Z1096⟩,⟨Z1948,(R Z5376 u20 20),Z1948,Z1948⟩,⟨(R u120 Z2774 120),(R (R Z6588 u35 35) u99 99),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z488,Z4171,Z488,Z488⟩,⟨Z1333,(R (R Z4903 u8 8) u127 127),Z1333,Z1333⟩,⟨Z2219,Z5598,Z2219,Z2219⟩,⟨(R u60 Z3056 60),Z6956,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z585,Z4362,Z585,Z585⟩,⟨(R u29 Z1476 29),Z5045,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2320 109),Z5745,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3465,Z7254,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R (R Z7465 u80 80) u104 104),(R u65 Z68 65)⟩,⟨Z923,Z4616,Z923,Z923⟩,⟨Z1736,Z5258,Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R (R (R Z6315 u35 35) u80 80) u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z291,Z4070,(R (R Z7736 u35 35) u99 99),Z291⟩,⟨(R Z1142 u88 88),(R (R Z4797 u8 8) u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5434,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),Z6762,(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z509,Z4210,Z509,Z509⟩,⟨Z1368,Z4931,Z1368,Z1368⟩,⟨(R u60 Z2248 60),Z5636,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 Z3169 64),(R (R Z7006 u35 35) u99 99),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4432,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5077 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z5800,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3547,(R Z7296 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R Z7576 u88 88),(R u65 Z128 65)⟩,⟨Z972,Z4676,Z972,Z972⟩,⟨Z1833,(R Z5297 u127 127),Z1833,Z1833⟩,⟨(R u49 Z2590 49),(R (R (R Z6458 u35 35) u88 88) u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z332,Z4103,(R (R Z7785 u35 35) u99 99),Z332⟩,⟨(R Z1195 u88 88),(R Z4829 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2133,(R Z5480 u127 127),Z2133,Z2133⟩,⟨(R u60 Z2958 60),(R (R Z6821 u88 88) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z544,(R Z4250 u127 127),Z544,Z544⟩,⟨Z1409,Z4968,Z1409,Z1409⟩,⟨Z2272,Z5667,Z2272,Z2272⟩,⟨(R u64 (R u60 Z3277 60) 64),(R (R Z7142 u35 35) u99 99),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z695,Z4476,Z695,Z695⟩,⟨(R u93 Z1530 93),Z5125,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),Z5954,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3593,(R (R Z7344 u35 35) u99 99),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R (R Z7423 u80 80) u88 88),(R u65 Z22 65)⟩,⟨(R Z774 u80 80),Z4527,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),Z5160,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),Z6082,(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z188,(R Z4002 u8 8),(R (R (R Z7658 u35 35) u88 88) u99 99),Z188⟩,⟨Z1039,(R Z4744 u8 8),Z1039,Z1039⟩,⟨(R u109 Z1905 109),(R Z5353 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),Z6560,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,(R Z4869 u8 8),Z1307,Z1307⟩,⟨Z2184,(R Z5550 u127 127),Z2184,Z2184⟩,⟨(R u60 Z3009 60),(R Z6909 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z567,Z4318,Z567,Z567⟩,⟨Z1447,Z5014,Z1447,Z1447⟩,⟨(R u45 Z2305 45),Z5718,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3434,(R Z7227 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R (R Z7445 u80 80) u104 104),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4556,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5221 u127 127),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2518 113),(R Z6247 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4046 u8 8) u127 127),(R (R Z7700 u35 35) u99 99),(R Z270 u8 8)⟩,⟨Z1106,(R (R Z4768 u8 8) u20 20),Z1106,Z1106⟩,⟨Z1957,(R Z5383 u20 20),Z1957,Z1957⟩,⟨Z2780,(R (R Z6596 u35 35) u99 99),Z2780,Z2780⟩⟩,⟨⟨Z496,Z4184,Z496,Z496⟩,⟨Z1347,Z4910,Z1347,Z1347⟩,⟨(R Z2236 u99 99),Z5606,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z6976 u88 88),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z590,Z4370,Z590,Z590⟩,⟨(R u93 Z1484 93),(R Z5056 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z5759,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3489,(R (R Z7263 u35 35) u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3816,(R Z7509 u88 88),Z88⟩,⟨Z931,Z4651,Z931,Z931⟩,⟨Z1755,(R Z5267 u127 127),Z1755,Z1755⟩,⟨(R u113 Z2552 113),(R Z6354 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z296,Z4079,Z7757,Z296⟩,⟨Z1146,(R Z4802 u8 8),Z1146,Z1146⟩,⟨(R (R Z2051 u39 39) u56 56),Z5449,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),Z6777,(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z513,Z4218,Z513,Z513⟩,⟨Z1375,(R Z4939 u20 20),Z1375,Z1375⟩,⟨Z2253,(R Z5642 u127 127),Z2253,Z2253⟩,⟨(R Z3207 u128 128),Z7025,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4446,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5083 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z5809,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3566,(R Z7305 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3883,(R (R Z7603 u35 35) u99 99),(R Z163 u8 8)⟩,⟨Z983,Z4701,Z983,Z983⟩,⟨Z1837,(R Z5306 u127 127),Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R Z6470 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4116,(R Z7805 u104 104),(R u103 Z336 103)⟩,⟨Z1203,(R (R Z4837 u8 8) u127 127),Z1203,Z1203⟩,⟨Z2157,Z5501,Z2157,Z2157⟩,⟨(R u60 Z2962 60),Z6834,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z548,(R Z4258 u20 20),Z548,Z548⟩,⟨Z1413,Z4980,Z1413,Z1413⟩,⟨Z2279,Z5674,Z2279,Z2279⟩,⟨Z3325,Z7186,Z3325,Z3325⟩⟩,⟨⟨(R Z719 u80 80),Z4492,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1534 93),Z5133,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),(R (R Z5994 u35 35) u99 99),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3614,(R (R (R Z7362 u35 35) u99 99) u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R (R Z7427 u80 80) u88 88),(R u65 Z26 65)⟩,⟨Z781,Z4532,Z781,Z781⟩,⟨(R Z1604 u127 127),Z5176,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2506 113),Z6178,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z192,(R Z4008 u8 8),(R Z7675 u88 88),Z192⟩,⟨(R u29 Z1057 29),(R Z4751 u8 8),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1924,(R Z5363 u20 20),Z1924,Z1924⟩,⟨Z2754,(R (R (R Z6572 u35 35) u99 99) u104 104),Z2754,Z2754⟩⟩,⟨⟨Z471,Z4155,Z471,Z471⟩,⟨Z1321,(R Z4884 u8 8),Z1321,Z1321⟩,⟨Z2188,(R Z5576 u127 127),Z2188,Z2188⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6934 u80 80) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z574,Z4331,Z574,Z574⟩,⟨Z1456,Z5024,Z1456,Z1456⟩,⟨(R u45 Z2312 45),(R Z5724 u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3452,(R Z7235 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R (R (R (R Z7453 u35 35) u80 80) u99 99) u104 104),(R u1 Z44 1)⟩,⟨Z883,(R Z4586 u127 127),Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5240,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z6260 u35 35) u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z281,Z4051,(R Z7707 u104 104),Z281⟩,⟨Z1114,(R Z4775 u8 8),Z1114,Z1114⟩,⟨(R Z1971 u104 104),(R Z5398 u20 20),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2805,Z6645,Z2805,Z2805⟩⟩,⟨⟨Z500,(R Z4190 u20 20),Z500,Z500⟩,⟨Z1353,Z4919,Z1353,Z1353⟩,⟨(R Z2240 u99 99),Z5612,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6986,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z595,Z4403,Z595,Z595⟩,⟨(R u93 Z1488 93),Z5063,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R Z5773 u127 127),Z2329,Z2329⟩,⟨Z3498,Z7273,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R (R (R Z7531 u35 35) u99 99) u104 104),(R u1 Z99 1)⟩,⟨Z936,Z4656,Z936,Z936⟩,⟨Z1761,Z5275,Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z6382,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z4088,(R (R (R Z7773 u35 35) u99 99) u104 104),Z300⟩,⟨Z1155,(R Z4808 u8 8),Z1155,Z1155⟩,⟨(R (R Z2056 u8 8) u56 56),Z5462,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u113 Z2927 113),(R (R Z6785 u80 80) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z529,Z4228,Z529,Z529⟩,⟨Z1383,(R Z4947 u20 20),Z1383,Z1383⟩,⟨Z2257,Z5653,Z2257,Z2257⟩,⟨Z3237,(R Z7053 u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4452,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z5100,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2361 109),(R Z5842 u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3572,(R (R Z7323 u35 35) u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z172,(R Z3975 u8 8),(R Z7636 u88 88),Z172⟩,⟨Z988,(R Z4706 u127 127),Z988,Z988⟩,⟨Z1859,(R Z5322 u20 20),Z1859,Z1859⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6487 u88 88),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z347,Z4122,Z7849,Z347⟩,⟨Z1254,(R Z4847 u8 8),Z1254,Z1254⟩,⟨Z2161,Z5516,Z2161,Z2161⟩,⟨Z2989,Z6845,Z2989,Z2989⟩⟩,⟨⟨Z555,(R Z4278 u20 20),Z555,Z555⟩,⟨(R u60 Z1420 60),(R Z4990 u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2289 u124 124),Z5688,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3339,(R Z7191 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z724,Z4496,Z724,Z724⟩,⟨(R u29 Z1554 29),Z5139,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z6034,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3633,Z7380,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,(R Z7434 u80 80),(R u65 Z30 65)⟩,⟨Z789,Z4545,Z789,Z789⟩,⟨(R u64 Z1625 64),(R Z5186 u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2510 113),Z6191,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4023 u8 8),(R Z7689 u104 104),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),(R Z4756 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R Z5368 u20 20),Z1943,Z1943⟩,⟨(R u120 Z2764 120),(R (R Z6580 u35 35) u99 99),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z478,Z4164,Z478,Z478⟩,⟨Z1328,(R Z4892 u8 8),Z1328,Z1328⟩,⟨Z2212,Z5587,Z2212,Z2212⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6939 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z580,Z4347,Z580,Z580⟩,⟨(R Z1464 u124 124),Z5037,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2316 109),(R Z5737 u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3458,Z7243,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R (R (R Z7458 u35 35) u80 80) u99 99),(R u65 Z64 65)⟩,⟨(R Z907 u20 20),Z4599,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1723,Z5249,Z1723,Z1723⟩,⟨(R u49 Z2528 49),(R Z6307 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z286,Z4056,Z7716,Z286⟩,⟨Z1120,(R (R Z4784 u8 8) u20 20),Z1120,Z1120⟩,⟨Z1975,(R (R Z5411 u20 20) u127 127),Z1975,Z1975⟩,⟨(R u120 Z2820 120),Z6750,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z504,Z4202,Z504,Z504⟩,⟨Z1357,Z4925,Z1357,Z1357⟩,⟨Z2244,Z5620,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7001 u35 35) u99 99) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z605,Z4422,Z605,Z605⟩,⟨(R u93 Z1492 93),Z5071,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),(R Z5782 u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3533,Z7287,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,Z7558,(R u65 Z116 65)⟩,⟨Z967,(R Z4670 u127 127),Z967,Z967⟩,⟨Z1829,Z5283,Z1829,Z1829⟩,⟨(R u49 Z2576 49),Z6426,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z328,Z4098,(R (R Z7779 u35 35) u99 99),Z328⟩,⟨Z1174,(R Z4821 u8 8),Z1174,Z1174⟩,⟨(R u109 Z2110 109),Z5471,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,Z6803,Z2942,Z2942⟩⟩,⟨⟨Z539,Z4235,Z539,Z539⟩,⟨Z1395,Z4961,Z1395,Z1395⟩,⟨(R u60 Z2261 60),Z5658,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z7072 u80 80),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z684,(R Z4468 u127 127),Z684,Z684⟩,⟨(R u29 Z1510 29),Z5117,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),Z5855,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3579,(R (R (R Z7334 u35 35) u88 88) u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z178,(R Z3983 u8 8),(R Z7646 u88 88),Z178⟩,⟨Z1025,(R Z4731 u127 127),Z1025,Z1025⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5340 u20 20),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u120 Z2667 120),Z6507,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4127 u20 20),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1278,(R Z4854 u8 8),Z1278,Z1278⟩,⟨Z2166,Z5530,Z2166,Z2166⟩,⟨(R Z2994 u124 124),(R (R Z6851 u35 35) u99 99),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z559,(R Z4294 u20 20),Z559,Z559⟩,⟨(R u60 Z1429 60),(R Z5001 u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2294 u124 124),Z5700,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3357,(R Z7195 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z745,(R Z4512 u127 127),Z745,Z745⟩,⟨(R u29 Z1564 29),(R Z5147 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u64 Z2451 64),Z6058,(R u64 Z2451 64),(R u64 Z2451 64)⟩,⟨Z3641,Z7395,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28918 ok28918)
