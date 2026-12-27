import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s41041 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260675) (lf 134151425392676) (lf 57349)) (node (lf 6715326495144419672198) (lf 13087604812) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103915996881045) (lf 6715389547731715719196) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 1044920334828765192) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 13355835527) (lf 3473717) (lf 9076590809066900946982) (lf 13355835527)) (node (lf 352291) (lf 109964249628744) (lf 352291) (lf 352291)) (node (lf 12685058221) (lf 6715425577628246376478) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 458779) (lf 1843297) (lf 1843297))) (node (node (lf 6346382602072256233604) (lf 3260777) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 900812294115098640) (lf 1400875) (lf 1400875)) (node (lf 12027664485213765386246) (lf 7822203208151649861676) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927719) (lf 1062977065811017832) (lf 7449927719) (lf 7449927719))) (node (node (lf 1543675923) (lf 783715955561054232) (lf 1543675923) (lf 1543675923)) (node (lf 96218744414351) (lf 900812294651969560) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 105565196386356) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1675403390463148084) (lf 82472901722126) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 1204359) (lf 3293453) (lf 127555160834096) (lf 1204359)) (node (lf 3825410057) (lf 1008900885470511148) (lf 3825410057) (lf 3825410057)) (node (lf 65424633258007) (lf 6715425576528734748700) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839069209) (lf 936833944040112140) (lf 5839069209) (lf 5839069209))) (node (node (lf 92918464454791) (lf 3506497) (lf 9445624786226239815748) (lf 92918464454791)) (node (lf 125905692598437) (lf 14227767363) (lf 125905692598437) (lf 125905692598437)) (node (lf 516127) (lf 954849988058906654) (lf 516127) (lf 516127)) (node (lf 942183) (lf 90170355810340) (lf 942183) (lf 942183))) (node (node (lf 87420906365067) (lf 3162487) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941055082509) (lf 783705505100316688) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528773) (lf 7822284272944942678060) (lf 4899528773) (lf 4899528773)) (node (lf 1621353597059760200) (lf 9445408580458776805384) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 46731190509573) (lf 10939990040) (lf 46731190509573) (lf 46731190509573)) (node (lf 1369121227842879504) (lf 6715398552731947221016) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1071978771065159822) (lf 105565330604086) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16443416757) (lf 936826793187803150) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630618117) (lf 3522845) (lf 130855037943876) (lf 4630618117)) (node (lf 1286173) (lf 13087653934) (lf 1286173) (lf 1286173)) (node (lf 35737953558553) (lf 900805692481929244) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 936833944174329870) (lf 1827027) (lf 1827027))) (node (node (lf 7379382255801213173892) (lf 3391821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10847144912192639614982) (lf 7084234350616960499728) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11806492703664571351088) (lf 900815594260594734) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1990851) (lf 1098969578946330662) (lf 1990851) (lf 1990851))) (node (node (lf 6420178585566483398790) (lf 3178881) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130303739125901) (lf 864770298393133072) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436416009) (lf 98967723868206) (lf 5436416009) (lf 5436416009)) (node (lf 15906726059) (lf 1152996279987929096) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136348821) (lf 107212853313564) (lf 117110136348821) (lf 117110136348821)) (node (lf 864788446912512144) (lf 8264961083723387158552) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14430150867) (lf 12885524544) (lf 14430150867) (lf 14430150867)) (node (lf 17248985321) (lf 135249863294996) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1006706695) (lf 3260711) (lf 140751448047696) (lf 1006706695)) (node (lf 10551816850382935736334) (lf 12215148598) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564843) (lf 1008898686111711262) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 1071941933398343700) (lf 15101304989) (lf 15101304989))) (node (node (lf 42333143932939) (lf 3473755) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318121824421) (lf 8264843985735028801552) (lf 97318121824421) (lf 97318121824421)) (node (lf 1613893) (lf 963880282695057480) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1044942876092203076) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316511015053) (lf 107212048007184) (lf 97316511015053) (lf 97316511015053)) (node (lf 61026184060971) (lf 756690509505986584) (lf 61026184060971) (lf 61026184060971)) (node (lf 1044945627757707400) (lf 1008901980485681198) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1648378493627318318) (lf 107761535320076) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 84023517438318590189256710) (lf 864777994370547742) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638579221) (lf 116558433779736) (lf 31339638579221) (lf 31339638579221)) (node (lf 117112149942421) (lf 15033172044) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720445434319454302) (lf 792716001547780118) (lf 1720445434319454302) (lf 1720445434319454302))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 11140530214) (lf 155655)) (node (lf 7896026205551489900678) (lf 1597608) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1098981675319574692) (lf 7822194192156302082076) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804116066455) (lf 1107970729612066824) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 7305658333200028598407) (lf 3211577) (lf 9445669805729839185958) (lf 7305658333200028598407)) (node (lf 1400995) (lf 116553870311491) (lf 1400995) (lf 1400995)) (node (lf 1548461) (lf 98966650126366) (lf 1548461) (lf 1548461)) (node (lf 141302345490641) (lf 13288824902) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 774704907278172292) (lf 3195245) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11745468587) (lf 11275468816) (lf 11745468587) (lf 11745468587)) (node (lf 14430052551) (lf 7084360466799689891884) (lf 14430052551) (lf 14430052551)) (node (lf 16040927463) (lf 1071986464089030764) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161191059) (lf 819744752580083736) (lf 14161191059) (lf 14161191059)) (node (lf 131404458745999) (lf 1008898685709058072) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027415695) (lf 109963242962996) (lf 14027415695) (lf 14027415695)) (node (lf 2007283) (lf 96766553096206) (lf 2007283) (lf 2007283)))) (node (node (node (lf 1335435) (lf 3375377) (lf 135251742343216) (lf 1335435)) (node (lf 10268885140) (lf 13087637548) (lf 10268885140) (lf 10268885140)) (node (lf 100617327796375) (lf 98966515908636) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510157849) (lf 1098963530625744908) (lf 6510157849) (lf 6510157849))) (node (node (lf 110512261111943) (lf 3195205) (lf 9445831952908610863174) (lf 110512261111943)) (node (lf 99517413499013) (lf 14362894422) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 116558836432926) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 1062939682415673380) (lf 1892581) (lf 1892581))) (node (node (lf 96216999387271) (lf 3342711) (lf 96216999387271) (lf 96216999387271)) (node (lf 59927477723173) (lf 6715425569931664982032) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874311) (lf 900814488574951468) (lf 57729796874311) (lf 57729796874311)) (node (lf 197919140266056) (lf 107761266884616) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 99516071190675) (lf 878288799225069596) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 7895990173451506008088) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 12214435894) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 7674521155976508391444) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 114362497499206) (lf 9463472261)) (node (lf 10478164998020038606860) (lf 900818892459933748) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1405158271937314840) (lf 1008892084881031196) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1728667) (lf 1098963530759962638) (lf 1728667) (lf 1728667))) (node (node (lf 7379454317793767399556) (lf 3539277) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 127005338443943) (lf 7895891089861657165840) (lf 127005338443943) (lf 127005338443943)) (node (lf 140750441922748) (lf 900818892795478068) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315726437) (lf 891809493645049904) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361898509) (lf 878287698908119056) (lf 44531361898509) (lf 44531361898509)) (node (lf 130304007577741) (lf 900799095412162576) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147973) (lf 7896026214343152943150) (lf 128106595147973) (lf 128106595147973)) (node (lf 59930564993069) (lf 7674737322161552801800) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7822230220957885309074) (lf 963856087936163868) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557187603) (lf 7822284261949826400280) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 8265105220901695832128) (lf 14430134419) (lf 14430134419)) (node (lf 17181884648) (lf 91269531746326) (lf 17181884648) (lf 17181884648)))) (node (node (node (lf 1543626759) (lf 3391789) (lf 135255768875116) (lf 1543626759)) (node (lf 10551960982613777367054) (lf 105558217089088) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1400987) (lf 6715389548831227346974) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 747682760361295894) (lf 6510338135) (lf 6510338135))) (node (node (lf 42333143932933) (lf 3375457) (lf 42333143932933) (lf 42333143932933)) (node (lf 128104984289447) (lf 6641539514444890226704) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681079912863791333380) (lf 123156577386572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 1107993270875504708) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844559503) (lf 963877532305375248) (lf 114910844559503) (lf 114910844559503)) (node (lf 25841409253391) (lf 7379400274593406222360) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925323) (lf 116559910174766) (lf 1925323) (lf 1925323)) (node (lf 1990771) (lf 129751768203276) (lf 1990771) (lf 1990771))) (node (node (lf 118207768879251) (lf 963857187447791646) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638464533) (lf 6715326497336932417564) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 698134917183275016) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105473) (lf 936831191234314262) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 548883) (lf 3178761) (lf 130853024677926) (lf 548883)) (node (lf 31337759301653) (lf 810742495423397932) (lf 31337759301653) (lf 31337759301653)) (node (lf 1098981675319459988) (lf 6641611578635998052380) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1108003719927611542) (lf 698140415009931276) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 40133852274697) (lf 3473723) (lf 1153018270220484656) (lf 40133852274697)) (node (lf 55528894341157) (lf 1335372) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592303) (lf 100066161770526) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 15972810779) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 17043571204103) (lf 3244399) (lf 17043571204103) (lf 17043571204103)) (node (lf 15772016811) (lf 7084324422609508073488) (lf 15772016811) (lf 15772016811)) (node (lf 118210990497927) (lf 98967589650476) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 76974940848136) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220629) (lf 900803493190197272) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651726) (lf 7084324427007554584600) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730767) (lf 8265105214304626065460) (lf 16040730767) (lf 16040730767)) (node (lf 2007269) (lf 127552879132686) (lf 2007269) (lf 2007269)))) (node (node (node (lf 7158066364012550996100) (lf 3162391) (lf 13959299128) (lf 7158066364012550996100)) (node (lf 1269787) (lf 900815593925050414) (lf 1269787) (lf 1269787)) (node (lf 855784546461073558) (lf 8264961085922410414108) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778333) (lf 698140415144149006) (lf 778333) (lf 778333))) (node (node (lf 92919001325701) (lf 3342661) (lf 92919001325701) (lf 92919001325701)) (node (lf 8412526040113757855906) (lf 15033983072) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 783720904437121068) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1153011674963247140) (lf 1876131) (lf 1876131))) (node (node (lf 11745239183) (lf 3416479) (lf 11745239183) (lf 11745239183)) (node (lf 90673421184014633310388236) (lf 98965710602256) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259986953) (lf 1008900880974053420) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 130851011411976) (lf 15638241481) (lf 15638241481))) (node (node (lf 86321931657349) (lf 783715955829489692) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751783057) (lf 810731500911099928) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513254010118275088) (lf 123157516910646) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16577781975) (lf 9932570644) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 134153707094086) (lf 10000375941)) (node (lf 846763051944411276) (lf 963869282075697204) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516147) (lf 116558702215196) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 738675560972320788) (lf 6510321749) (lf 6510321749))) (node (node (lf 9597722763) (lf 3375445) (lf 9597722763) (lf 9597722763)) (node (lf 100617059360903) (lf 6346382602065745772560) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 900819992307105846) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1071953478740197424) (lf 7852630117) (lf 7852630117))) (node (node (lf 26939175837705) (lf 878296495001272336) (lf 26939175837705) (lf 26939175837705)) (node (lf 8707709976289488486564) (lf 109960827043856) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147913) (lf 7822284274044454305838) (lf 128106595147913) (lf 128106595147913)) (node (lf 1639370194860736556) (lf 9445831918823750402056) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 1237015) (lf 10469531676) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 7822320290746845429784) (lf 12148170899) (lf 12148170899)) (node (lf 5704933445) (lf 116561655005256) (lf 5704933445) (lf 5704933445)) (node (lf 17248985277) (lf 108861718052886) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 4764917767) (lf 3359023) (lf 140753461313646) (lf 4764917767)) (node (lf 855771350710796430) (lf 1008911880586788928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575901) (lf 7822194193255813709854) (lf 4362575901) (lf 4362575901)) (node (lf 6376054815) (lf 936833944711200790) (lf 6376054815) (lf 6376054815))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104447385737) (lf 711647911062257680) (lf 128104447385737) (lf 128104447385737)) (node (lf 125907571875973) (lf 14228455508) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041038983332) (lf 1062958374113345606) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114910844559497) (lf 9664225296) (lf 114910844559497) (lf 114910844559497)) (node (lf 91276186993368266130636814) (lf 85772107743256) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 42336231399437) (lf 819754093328646196) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577896691) (lf 140746884644876) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834823) (lf 94569275613228) (lf 100615582834823) (lf 100615582834823)) (node (lf 93089501971846011145191444) (lf 7822131141761518780444) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 10402988040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105537) (lf 9445831926520331796502) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 11811618864) (lf 1204357)) (node (lf 3825410071) (lf 900814494413422636) (lf 3825410071) (lf 3825410071)) (node (lf 65424767508519) (lf 7822203199355556839452) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167561) (lf 792718755963994124) (lf 5839167561) (lf 5839167561))) (node (node (lf 9740205143286557491204) (lf 3375425) (lf 9445840948013237714992) (lf 9740205143286557491204)) (node (lf 10773348927598900822020) (lf 963886881576763476) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309023) (lf 8265006123018195828766) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 16510050422) (lf 843877) (lf 843877))) (node (node (lf 25840603750407) (lf 3482023) (lf 25840603750407) (lf 25840603750407)) (node (lf 26941055131661) (lf 94567664025616) (lf 26941055131661) (lf 26941055131661)) (node (lf 127008023044231) (lf 7896026213243641315372) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 7674512142180183867400) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004497941) (lf 963853888912908312) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622125) (lf 7895981166252251250712) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040648847) (lf 864791189114060854) (lf 16040648847) (lf 16040648847)) (node (lf 16443547829) (lf 135249460641806) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483101701) (lf 3391773) (lf 17180917816) (lf 2483101701)) (node (lf 1286299) (lf 963877534318641198) (lf 1286299) (lf 1286299)) (node (lf 1107989974220062870) (lf 7822284264148849655836) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827037) (lf 792718756098211854) (lf 1827037) (lf 1827037))) (node (node (lf 110511187435657) (lf 3260743) (lf 110511187435657) (lf 110511187435657)) (node (lf 1368103) (lf 6346364587667236257808) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241712) (lf 954857690277511212) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892515) (lf 936839992360697894) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911367) (lf 3441023) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318390292645) (lf 7822239221555506102288) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028805) (lf 117659287601196) (lf 7047028805) (lf 7047028805)) (node (lf 1925227) (lf 9445471630853560107016) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235077) (lf 878301993364799516) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751733905) (lf 7084369463003828371480) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101206673) (lf 109964048269376) (lf 15101206673) (lf 15101206673)) (node (lf 1112522164304265398) (lf 127553281785876) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 129756331606096) (lf 13221666949)) (node (lf 8117414155484147122316) (lf 864791194952532022) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548467) (lf 774711505488019486) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 882790749048438804) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624270987) (lf 3277145) (lf 13624270987) (lf 13624270987)) (node (lf 8486322024707362447522) (lf 7084252365015470014480) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1614019) (lf 1008911880922333248) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 130852286480440) (lf 7852564517) (lf 7852564517))) (node (node (lf 10035244958226898321416) (lf 878307490117713936) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8707709976289488437388) (lf 8265096187314162008080) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035209) (lf 8265042160611307880494) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307833233580) (lf 90169349013516) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 30238650327059) (lf 783715955963707422) (lf 30238650327059) (lf 30238650327059)) (node (lf 16308920467) (lf 963853888912982040) (lf 16308920467) (lf 16308920467)) (node (lf 7852433429) (lf 1008922871206674508) (lf 7852433429) (lf 7852433429)) (node (lf 140753864851644) (lf 135249997512726) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 11208302727) (lf 3244337) (lf 9445525689442251440164) (lf 11208302727)) (node (lf 8191210140077751713934) (lf 12885450816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 7379481342685233922078) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 11007123492) (lf 15101321375) (lf 15101321375))) (node (node (lf 86321394720901) (lf 3309923) (lf 86321394720901) (lf 86321394720901)) (node (lf 8560081976655523119240) (lf 783718703803252752) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670170696942895236) (lf 6641611587432091074604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 1062963871671484496) (lf 7047274567) (lf 7047274567))) (node (node (lf 936845489248256140) (lf 711652308504789016) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 97318524477583) (lf 7822131139562495524888) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 864790089602433076) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 9445669791436188024844) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171532435) (lf 100066833752118) (lf 118208171532435) (lf 118208171532435)) (node (lf 93091568025198314593222676) (lf 1008898685977493532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7986667591) (lf 85221278416904) (lf 7986667591) (lf 7986667591)) (node (lf 3187075) (lf 108862657576996) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 135250937036836) (lf 90117)) (node (lf 7895918115861830975622) (lf 123156577386531) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859460757) (lf 7084324429206577840156) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164807) (lf 1062934733338279944) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 11208417415) (lf 3359031) (lf 9445525690541763067942) (lf 11208417415)) (node (lf 417827) (lf 954873077803057219) (lf 417827) (lf 417827)) (node (lf 12685058205) (lf 7379508364282998194206) (lf 12685058205) (lf 12685058205)) (node (lf 8657838173) (lf 1269816) (lf 8657838173) (lf 8657838173))) (node (node (lf 702640716170477700) (lf 3309929) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154485291) (lf 92368641032208) (lf 3154485291) (lf 3154485291)) (node (lf 12027736542807803314182) (lf 8264925065921484406828) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798663) (lf 1071984265065775208) (lf 7986798663) (lf 7986798663))) (node (node (lf 3422724115) (lf 783709902542848024) (lf 3422724115) (lf 3422724115)) (node (lf 105015105872015) (lf 92369177903128) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114897932) (lf 900818886621462580) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13724904574675183108148) (lf 9445408583757311688718) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1335431) (lf 3162383) (lf 129754184122416) (lf 1335431)) (node (lf 84122774184073) (lf 1008913530458210348) (lf 84122774184073) (lf 84122774184073)) (node (lf 65424633159703) (lf 7379508363183486566428) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510256201) (lf 1044920335097200652) (lf 6510256201) (lf 6510256201))) (node (node (lf 110510650499207) (lf 3522881) (lf 9445669822222513602628) (lf 110510650499207)) (node (lf 99517145063557) (lf 14228676692) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575607) (lf 1008893184392658974) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 882795697320525860) (lf 843843) (lf 843843))) (node (node (lf 96216999387275) (lf 3252619) (lf 96216999387275) (lf 96216999387275)) (node (lf 59926672416805) (lf 7822203192758487072784) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259987013) (lf 7896071249239915102252) (lf 57729259987013) (lf 57729259987013)) (node (lf 197919140266084) (lf 90169080578056) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 46732801187861) (lf 10201096216) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369129474381430800) (lf 7084333434206809341976) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1071978771065127054) (lf 109963377180726) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2023543) (lf 9445615749340171108366) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 134153572876356) (lf 2483200005)) (node (lf 10478020865789331144716) (lf 819754099167117364) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953542169) (lf 7822320292945868685340) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 1044920335231418382) (lf 1827019) (lf 1827019))) (node (node (lf 7379454313395251101828) (lf 3440973) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88859811120685952352403462) (lf 7379382255796850196496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197744817) (lf 963865989043896366) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990819) (lf 1107976778201088038) (lf 1990819) (lf 1990819))) (node (node (lf 1187857) (lf 98966985793588) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 7822284257551779889168) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874249) (lf 7084369475098456277038) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 7305793433487435923464) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283269) (lf 954852741669879836) (lf 117110136283269) (lf 117110136283269)) (node (lf 864788446778294416) (lf 100065759117336) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16309199059) (lf 7896161332227578953792) (lf 16309199059) (lf 16309199059)) (node (lf 140753999134952) (lf 140747421515796) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1543577607) (lf 3309863) (lf 130857453863016) (lf 1543577607)) (node (lf 10551960965571011592206) (lf 900825489529700416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564827) (lf 11275583518) (lf 1564827) (lf 1564827)) (node (lf 1810645) (lf 1153006726691160084) (lf 1810645) (lf 1810645))) (node (node (lf 24740957921293) (lf 3490139) (lf 24740957921293) (lf 24740957921293)) (node (lf 92919941079177) (lf 85771570872336) (lf 92919941079177) (lf 92919941079177)) (node (lf 46734412161093) (lf 1008916278968844360) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 1062957274601717828) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697059469) (lf 954842291477438480) (lf 114908697059469) (lf 114908697059469)) (node (lf 26941189316623) (lf 6346382606463792283672) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044949476249747592) (lf 11677564974) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943791) (lf 108861046964236) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517546404981246148614) (lf 900806791725080606) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 29140480991253) (lf 8265105198911463276568) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 117661971955796) (lf 134705007206597) (lf 134705007206597)) (node (lf 1720445434319323198) (lf 9076590800270807924758) (lf 1720445434319323198) (lf 1720445434319323198))))) (node (node (node (node (lf 286727) (lf 3482023) (lf 107763280150566) (lf 286727)) (node (lf 7896026205551422750854) (lf 783720904101576748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1098981675319574676) (lf 7895981168451274506268) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108007568553951430) (lf 1153006725885853704) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 1122313) (lf 3277113) (lf 882802288551723056) (lf 1122313)) (node (lf 1466531) (lf 116561319460940) (lf 1466531) (lf 1466531)) (node (lf 1548445) (lf 7084369466302363254814) (lf 1548445) (lf 1548445)) (node (lf 141302345474257) (lf 13959913552) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 774704907479523460) (lf 3244397) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11611234443) (lf 6420241635954756255760) (lf 11611234443) (lf 11611234443)) (node (lf 15503794375) (lf 7379508371979579588652) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 1099009161364930670) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 819738699561877528) (lf 12013723795) (lf 12013723795)) (node (lf 7010555477762724118670) (lf 11275534360) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966988999) (lf 12080218164) (lf 14966988999) (lf 14966988999)) (node (lf 16443662549) (lf 107761669537806) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1597579) (lf 3408145) (lf 140749300564016) (lf 1597579)) (node (lf 84122707067016) (lf 810743601377476654) (lf 84122707067016) (lf 84122707067016)) (node (lf 135801968418967) (lf 7084369465202851627036) (lf 135801968418967) (lf 135801968418967)) (node (lf 1549285556453179416) (lf 1107970729880502284) (lf 1549285556453179416) (lf 1549285556453179416))) (node (node (lf 84122371432581) (lf 3227973) (lf 9445831958406169002064) (lf 84122371432581)) (node (lf 125906229502117) (lf 15033172003) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 8265105202209998159902) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 1071946881670430756) (lf 1925349) (lf 1925349))) (node (node (lf 9731956871) (lf 3449251) (lf 9731956871) (lf 9731956871)) (node (lf 59926403915789) (lf 7379508356586416799760) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 7822320301741961707564) (lf 44535120453641) (lf 44535120453641)) (node (lf 197919140249672) (lf 108860778528776) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 117108257235091) (lf 92369916755996) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524526737) (lf 8264925054926368129048) (lf 97318524526737) (lf 97318524526737)) (node (lf 44535388905489) (lf 7896161326730020814902) (lf 44535388905489) (lf 44535388905489)) (node (lf 13798700558169410289718) (lf 90169885884436) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 127556637229126) (lf 10000343173)) (node (lf 85837127663780156267462668) (lf 98961147322420) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516157) (lf 10469605404) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 1107970730014720014) (lf 1663131) (lf 1663131))) (node (node (lf 1138699) (lf 3178833) (lf 1138699) (lf 1138699)) (node (lf 100616656707719) (lf 83572547584016) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620231151792) (lf 963869287578779700) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852597349) (lf 936845489918836784) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175854089) (lf 878288798419763216) (lf 26939175854089) (lf 26939175854089)) (node (lf 130304812884133) (lf 7822320286348798918672) (lf 130304812884133) (lf 130304812884133)) (node (lf 110514274869385) (lf 8264961095818015064110) (lf 110514274869385) (lf 110514274869385)) (node (lf 59930162339885) (lf 8560181037701221892104) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7822230218758660702340) (lf 963877533110681628) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7717953587) (lf 7896071238244798824472) (lf 7717953587) (lf 7717953587)) (node (lf 16309182611) (lf 117660629778496) (lf 16309182611) (lf 16309182611)) (node (lf 17181868264) (lf 96767089967126) (lf 17181868264) (lf 17181868264)))) (node (node (node (lf 2617368583) (lf 3457325) (lf 140753327095916) (lf 2617368583)) (node (lf 86441664369572064459407374) (lf 954868679756480547) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 855787295240175770) (lf 7084324430306089467934) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 794719) (lf 792718756635082774) (lf 794719) (lf 794719))) (node (node (lf 42334217805837) (lf 3408225) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447402121) (lf 6715326490739862650896) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 1376332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 1153029267149291588) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316510998665) (lf 1008913528579162128) (lf 97316510998665) (lf 97316510998665)) (node (lf 61026049810471) (lf 702645109854011416) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663115) (lf 8265105211006091182126) (lf 1663115) (lf 1663115)) (node (lf 7986913395) (lf 130851279847436) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301511) (lf 10940039198) (lf 87421443301511) (lf 87421443301511)) (node (lf 64325255864357) (lf 7084261378811794538524) (lf 64325255864357) (lf 64325255864357)) (node (lf 990909030104334484) (lf 698136016694919176) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8657838145) (lf 9445615753738217619478) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 134151559610406) (lf 77978150488493595035746308)) (node (lf 1677910037) (lf 819749701120606252) (lf 1677910037) (lf 1677910037)) (node (lf 1499191) (lf 6715398554930970476572) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 10403020812) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 9739988966106397196292) (lf 3506491) (lf 9445615768031868780592) (lf 9739988966106397196292)) (node (lf 10773132750418740527108) (lf 622659) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592287) (lf 7379562407478526738462) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942032) (lf 15973179502) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 25839664226311) (lf 3285391) (lf 25839664226311) (lf 25839664226311)) (node (lf 8633859947400709554314) (lf 7379472327789397770256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503909063) (lf 7084369473998944649260) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 9445363544462503018504) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944596496403) (lf 954852741401444376) (lf 15944596496403) (lf 15944596496403)) (node (lf 8781505959783715618958) (lf 7379472332187444281368) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040681671) (lf 117659824472116) (lf 16040681671) (lf 16040681671)) (node (lf 2007253) (lf 129751902421006) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1089541) (lf 3277079) (lf 15972810808) (lf 1089541)) (node (lf 237595) (lf 900827139535339566) (lf 237595) (lf 237595)) (node (lf 1107989974220161190) (lf 100066027552796) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 10403037198) (lf 761931) (lf 761931))) (node (node (lf 110511187370117) (lf 3162439) (lf 110511187370117) (lf 110511187370117)) (node (lf 8412490009117514285188) (lf 5756068777307456864272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862583865) (lf 864785697729937452) (lf 70922862583865) (lf 70922862583865)) (node (lf 1925351) (lf 792724804284579878) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911371) (lf 3359103) (lf 96217938911371) (lf 96217938911371)) (node (lf 90673421238059478307651596) (lf 7084369458605781860368) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416069) (lf 11543347244) (lf 5436416069) (lf 5436416069)) (node (lf 15638241449) (lf 134149546344456) (lf 15638241449) (lf 15638241449))) (node (node (lf 99516339658901) (lf 878297595318222876) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751766697) (lf 7822230218754297856024) (lf 106114751766697) (lf 106114751766697)) (node (lf 1513262256791027728) (lf 900825483691229248) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16577781943) (lf 107762072190996) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 135253218738246) (lf 11074117765)) (node (lf 990878240020267148) (lf 963877534721294388) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 417835) (lf 8265105201110486532124) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 747682760227078164) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476770955) (lf 3424597) (lf 11476770955) (lf 11476770955)) (node (lf 127005875364007) (lf 6420169578360718196752) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 963870387090407478) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 107762541953080) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361882121) (lf 783715955024183312) (lf 44531361882121) (lf 44531361882121)) (node (lf 8707655931444491223180) (lf 954842291477512208) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035269) (lf 7896071250339426730030) (lf 128107132035269) (lf 128107132035269)) (node (lf 1639370194458083372) (lf 78074720927756) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 30238650343447) (lf 13087506460) (lf 30238650343447) (lf 30238650343447)) (node (lf 16308936883) (lf 7896107267041817853976) (lf 16308936883) (lf 16308936883)) (node (lf 5704933397) (lf 117661166649416) (lf 5704933397) (lf 5704933397)) (node (lf 17248919773) (lf 114359276273686) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 135256305746036) (lf 4765048839)) (node (lf 999886538786652302) (lf 1008913531800387648) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074925) (lf 7895981169550786134046) (lf 4094074925) (lf 4094074925)) (node (lf 778271) (lf 1044920335768289302) (lf 778271) (lf 778271))) (node (node (lf 86321394720907) (lf 3539297) (lf 86321394720907) (lf 86321394720907)) (node (lf 128104984289417) (lf 7822131135164449013776) (lf 128104984289417) (lf 128104984289417)) (node (lf 1026937276696404162) (lf 1008923975550238806) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892455) (lf 1071965573368102982) (lf 1892455) (lf 1892455))) (node (node (lf 792713258540826760) (lf 13087408144) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 91277957943850287122169894) (lf 6641539518842936737816) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162629) (lf 8264961099116549947444) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662547) (lf 792710503989641228) (lf 16443662547) (lf 16443662547))) (node (node (lf 118207768879239) (lf 107213927809068) (lf 118207768879239) (lf 118207768879239)) (node (lf 93091568025198314593337380) (lf 8264852999531353325596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653250196) (lf 738675560167014408) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248821441) (lf 91270471270436) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 107763951239216) (lf 1335429)) (node (lf 31337759285257) (lf 900827139401121836) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424767508503) (lf 7895990175650529263644) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167513) (lf 85221546852364) (lf 5839167513) (lf 5839167513))) (node (node (lf 9740205143287027277830) (lf 3408193) (lf 936856480001851448) (lf 9740205143287027277830)) (node (lf 88255274414894044026257412) (lf 1008922871206674499) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516151) (lf 105563719991326) (lf 516151) (lf 516151)) (node (lf 876645) (lf 17181139072) (lf 876645) (lf 876645))) (node (node (lf 81604190059559036492267526) (lf 3539315) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 24741897609229) (lf 6715398548333900709904) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 8264961094718503436332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 9445399573259522048008) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190542357) (lf 963877532842246168) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189365777) (lf 8264916047727113371672) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071978771065159878) (lf 7822284278442500816950) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16443416757) (lf 140747018862606) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630585349) (lf 3440925) (lf 108864805060676) (lf 4630585349)) (node (lf 1302683) (lf 11677319203) (lf 1302683) (lf 1302683)) (node (lf 9076653868811560468630) (lf 7896071240443822080028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 85221681070094) (lf 1810643) (lf 1810643))) (node (node (lf 110512261177481) (lf 3293511) (lf 110512261177481) (lf 110512261177481)) (node (lf 30239724199943) (lf 6420151563962208682000) (lf 30239724199943) (lf 30239724199943)) (node (lf 11806492703664705601592) (lf 1008900885806055468) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990891) (lf 1044926383417786406) (lf 1990891) (lf 1990891))) (node (node (lf 10671480967) (lf 3473791) (lf 10671480967) (lf 10671480967)) (node (lf 97318390292621) (lf 8264961079325340647440) (lf 97318390292621) (lf 97318390292621)) (node (lf 4899512329) (lf 123156845821996) (lf 4899512329) (lf 4899512329)) (node (lf 7449976939) (lf 9445480638052814864392) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136316053) (lf 864780749122306076) (lf 117110136316053) (lf 117110136316053)) (node (lf 7084346957107568115856) (lf 819738700165857304) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 123159329702032) (lf 954868679756578880) (lf 123159329702032) (lf 123159329702032)) (node (lf 17249001717) (lf 129752305074196) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 130855843250256) (lf 13221798021)) (node (lf 1302559) (lf 864791188510081078) (lf 1302559) (lf 1302559)) (node (lf 1548459) (lf 783718704742776862) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 891797948303196180) (lf 6241755165) (lf 6241755165))) (node (node (lf 7453250302387237781643) (lf 3293529) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8486285992611741450374) (lf 7379400270195359711248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630403) (lf 12886278208) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 140747891277880) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389090457605750796) (lf 900799095143686160) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1433647) (lf 116557896908816) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747652) (lf 109962840309806) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 91268860657676) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371463) (lf 810737553727979550) (lf 47830836371463) (lf 47830836371463)) (node (lf 8929043885775664726162) (lf 1008889885857775640) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 14227767372) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753864720572) (lf 140747555733526) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 13355786375) (lf 3309873) (lf 9445615761434799013924) (lf 13355786375)) (node (lf 1335331) (lf 13087801408) (lf 1335331) (lf 1335331)) (node (lf 12953559213) (lf 7822203200455068467230) (lf 12953559213) (lf 12953559213)) (node (lf 1827031) (lf 11141341222) (lf 1827031) (lf 1827031))) (node (node (lf 95117487743109) (lf 3178857) (lf 95117487743109) (lf 95117487743109)) (node (lf 1044928033423917192) (lf 810740301567524880) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1026937276495052932) (lf 7084333445201925619756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 1071971070926241872) (lf 7047274535) (lf 7047274535))) (node (node (lf 936845489248256136) (lf 92369916723224) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 131403519221927) (lf 8264852997332330070040) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947140) (lf 7822284277342989189172) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16309182643) (lf 81373390077966) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488007) (lf 105564391891008) (lf 100615985488007) (lf 100615985488007)) (node (lf 99517816152213) (lf 11275567132) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839052823) (lf 882790748243132424) (lf 5839052823) (lf 5839052823)) (node (lf 3195139) (lf 114360215797796) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 140748495257636) (lf 155653)) (node (lf 7896026205551489900690) (lf 123156577386563) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 134702322458773) (lf 7379472334386467536924) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 1071941932593037320) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 13355901063) (lf 3424567) (lf 9445615762534310641702) (lf 13355901063)) (node (lf 1351843) (lf 13422362691) (lf 1351843) (lf 1351843)) (node (lf 1548469) (lf 810734799445983262) (lf 1548469) (lf 1548469)) (node (lf 8657838161) (lf 13153894427) (lf 8657838161) (lf 8657838161))) (node (node (lf 774698310208405636) (lf 3342697) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3020251147) (lf 963862688898400272) (lf 3020251147) (lf 3020251147)) (node (lf 98531217821732469624815622) (lf 95669054717996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 1099005862830047336) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 810737553325326360) (lf 10134659219) (lf 10134659219)) (node (lf 131404458746023) (lf 954855490180513816) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027415751) (lf 7822320306140008218676) (lf 14027415751) (lf 14027415751)) (node (lf 13724904574675183108148) (lf 90169483231246) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1597575) (lf 3211535) (lf 130853695766576) (lf 1597575)) (node (lf 84122707067016) (lf 11544059948) (lf 84122707067016) (lf 84122707067016)) (node (lf 93694038668630720082395158) (lf 810733699934355484) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510256153) (lf 1062934733606715404) (lf 6510256153) (lf 6510256153))) (node (node (lf 92919001325703) (lf 3547567) (lf 9445831951809099235396) (lf 92919001325703)) (node (lf 125906229469349) (lf 1008923977362178134) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 10603823134) (lf 12953575599) (lf 12953575599)) (node (lf 942147) (lf 891802896575283236) (lf 942147) (lf 942147))) (node (node (lf 9731956875) (lf 3277175) (lf 9731956875) (lf 9731956875)) (node (lf 59926672416781) (lf 7895990169053459496976) (lf 59926672416781) (lf 59926672416781)) (node (lf 40136939708425) (lf 8265006130714777223212) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 96766150443016) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83418980840614172431630340) (lf 13087473688) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1369129474381414416) (lf 7379481339386699038744) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1071978770662473870) (lf 954863182198439990) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7986896983) (lf 9445831922122285285390) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 135253084520516) (lf 4630683653)) (node (lf 10478164980977407000588) (lf 878301994975412276) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1405154423445291032) (lf 109961632350236) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1826971) (lf 1062934733740933134) (lf 1826971) (lf 1826971))) (node (node (lf 7379454317793297612932) (lf 3457357) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 100617059377319) (lf 684626313297985552) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115624304816) (lf 1008901985317683246) (lf 106115624304816) (lf 106115624304816)) (node (lf 8929278100447367282850) (lf 96760781733915) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9346855575561) (lf 1335363) (lf 9346855575561) (lf 9346855575561)) (node (lf 130304007577765) (lf 8265006115321614434320) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028745) (lf 7379517380278345973806) (lf 7047028745) (lf 7047028745)) (node (lf 1071986469458493610) (lf 7674728314962298044424) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 6641530511650192507012) (lf 954848888547205148) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466419) (lf 7379562404179991855128) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 8265096213702441074752) (lf 14295916691) (lf 14295916691)) (node (lf 17181884660) (lf 936830091722686484) (lf 17181884660) (lf 17181884660)))) (node (node (node (lf 2617319431) (lf 3326247) (lf 135255500439656) (lf 2617319431)) (node (lf 10551960982613777399830) (lf 900825483422752832) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 6420241643651337650206) (lf 1466539) (lf 1466539)) (node (lf 14832803997) (lf 10403102742) (lf 14832803997) (lf 14832803997))) (node (node (lf 42333143965709) (lf 3539291) (lf 42333143965709) (lf 42333143965709)) (node (lf 128104447402149) (lf 756691608480759824) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681115943860034904130) (lf 13423149128) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443613413) (lf 1071964473856475204) (lf 16443613413) (lf 16443613413))) (node (node (lf 97316511015049) (lf 954870333050617872) (lf 97316511015049) (lf 97316511015049)) (node (lf 61026184060967) (lf 6420169582758764707864) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044949476249731208) (lf 7896161322331974303790) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040911023) (lf 114358605185036) (lf 16040911023) (lf 16040911023))) (node (node (lf 87421443301523) (lf 107212987531294) (lf 87421443301523) (lf 87421443301523)) (node (lf 64324987412517) (lf 117657945423896) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 123159530176596) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720445433782452286) (lf 9445525681745670045718) (lf 1720445433782452286) (lf 1720445433782452286))))) (node (node (node (node (lf 548871) (lf 3514795) (lf 108862791794726) (lf 548871)) (node (lf 1253401) (lf 878297596391964716) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 8264916049926136627228) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 999917328870719638) (lf 698136016963354636) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 13745036271623) (lf 3359035) (lf 1098975073886732336) (lf 13745036271623)) (node (lf 1351717) (lf 117653516156995) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 7822239229252087496734) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 15570526312) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1171471) (lf 3309933) (lf 1171471) (lf 1171471)) (node (lf 15772000427) (lf 6641602564839673528336) (lf 15772000427) (lf 15772000427)) (node (lf 13490512007) (lf 810742496027377708) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 1108016360619688046) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161207443) (lf 864780748853870616) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 6420241640352802766872) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730823) (lf 8265096207105371308084) (lf 16040730823) (lf 16040730823)) (node (lf 16443662517) (lf 108861181181966) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1335443) (lf 3457297) (lf 13153894456) (lf 1335443)) (node (lf 10268885128) (lf 878301994572759086) (lf 10268885128) (lf 10268885128)) (node (lf 105015642742935) (lf 819740899189112860) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549291054145536024) (lf 1153006726154289164) (lf 1549291054145536024) (lf 1549291054145536024))) (node (node (lf 92918464454789) (lf 3260741) (lf 92918464454789) (lf 92918464454789)) (node (lf 125905692565637) (lf 15033720928) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819226783) (lf 117658348077086) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 1098968479434702884) (lf 1990885) (lf 1990885))) (node (node (lf 96217938927759) (lf 3187075) (lf 96217938927759) (lf 96217938927759)) (node (lf 90671650296583557193433100) (lf 7822230214356251344912) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028807) (lf 109962706092076) (lf 7047028807) (lf 7047028807)) (node (lf 15638257865) (lf 114358336749576) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516339626131) (lf 774708756574732316) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783081) (lf 95667712540696) (lf 106114751783081) (lf 106114751783081)) (node (lf 53331750395921) (lf 116560447045686) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880279) (lf 91269397528596) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 129755660517446) (lf 11074084997)) (node (lf 103914386137229) (lf 954862087988478004) (lf 103914386137229) (lf 103914386137229)) (node (lf 499763) (lf 7896161312436369653788) (lf 499763) (lf 499763)) (node (lf 999920077649821850) (lf 1153006726288506894) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 1006739467) (lf 3211601) (lf 1006739467) (lf 1006739467)) (node (lf 127005875314855) (lf 5829873768000938803216) (lf 127005875314855) (lf 127005875314855)) (node (lf 140750441922736) (lf 1008905283852566580) (lf 140750441922736) (lf 140750441922736)) (node (lf 7047258181) (lf 1044931880975925296) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361898505) (lf 774708755769425936) (lf 44531361898505) (lf 44531361898505)) (node (lf 130303739076749) (lf 7896107262643771342864) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035271) (lf 100067235512366) (lf 128107132035271) (lf 128107132035271)) (node (lf 1639370194860933164) (lf 9445624753240890982408) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7822230220957683957892) (lf 1008913529384468508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7717937171) (lf 8265006119719660945432) (lf 7717937171) (lf 7717937171)) (node (lf 8929188018558074372242) (lf 123158187999296) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248985325) (lf 10066788374) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 4764852231) (lf 3506477) (lf 134156391448686) (lf 4764852231)) (node (lf 105014031999119) (lf 954868679756505152) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575925) (lf 7379472335485979164702) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 882790749182656534) (lf 6510338079) (lf 6510338079))) (node (node (lf 80999653353768227677749252) (lf 3473761) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121808009) (lf 7084261372214724771856) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681115943859833552900) (lf 963886879764824148) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 936857584546742342) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697043081) (lf 9663963152) (lf 114908697043081) (lf 114908697043081)) (node (lf 34637770711055) (lf 7822122132363240767512) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921925) (lf 117659421818926) (lf 44535388921925) (lf 44535388921925)) (node (lf 7852679219) (lf 134149814779916) (lf 7852679219) (lf 7852679219))) (node (node (lf 100615985504407) (lf 10603749406) (lf 100615985504407) (lf 100615985504407)) (node (lf 64325255864341) (lf 7379409283991684235292) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 698139315229851656) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 211114890362944) (lf 9445624760937472376854) (lf 211114890362944) (lf 211114890362944))))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 135251071254566) (lf 1106053)) (node (lf 31337759301641) (lf 864785697394393132) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424767508531) (lf 7084333436405832597532) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798001593970114710) (lf 738675560435449868) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 79791760533807327459983364) (lf 3522875) (lf 9445669811227397324848) (lf 79791760533807327459983364)) (node (lf 10773348927599370608674) (lf 1597516) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 532543) (lf 864777994974527518) (lf 532543) (lf 532543)) (node (lf 140752589668560) (lf 16375832692) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 25840603766799) (lf 3309935) (lf 25840603766799) (lf 25840603766799)) (node (lf 1417261) (lf 774698305845559312) (lf 1417261) (lf 1417261)) (node (lf 14430036103) (lf 7379517379178834346028) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 78074452492296) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004465171) (lf 954846689523949592) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959233624260750) (lf 774702703892070424) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13624729743) (lf 123157382692916) (lf 13624729743) (lf 13624729743)) (node (lf 2007221) (lf 130851414065166) (lf 2007221) (lf 2007221)))) (node (node (node (lf 872488965) (lf 3326231) (lf 16375513144) (lf 872488965)) (node (lf 253979) (lf 95668450983982) (lf 253979) (lf 253979)) (node (lf 1107989974220161174) (lf 7379562406379015110684) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 614427) (lf 738675560569667598) (lf 614427) (lf 614427))) (node (node (lf 110512261111941) (lf 3211591) (lf 110512261111941) (lf 110512261111941)) (node (lf 8412526037914533249156) (lf 5829855753602429288464) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862534705) (lf 900814494748966956) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990887) (lf 882796796832153638) (lf 1990887) (lf 1990887))) (node (node (lf 10671480971) (lf 3383707) (lf 10671480971) (lf 10671480971)) (node (lf 90673421238057828838834188) (lf 7379517363785671557136) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874309) (lf 7896161321232462676012) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638012073) (lf 135249057988616) (lf 15638012073) (lf 15638012073))) (node (node (lf 117108525703317) (lf 810737553593761820) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318390276241) (lf 7896017195049270280216) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101206729) (lf 7822320312737077985344) (lf 15101206729) (lf 15101206729)) (node (lf 16577650871) (lf 108861583835156) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221601413) (lf 3260709) (lf 140750776959046) (lf 13221601413)) (node (lf 990895282651873428) (lf 12080930868) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11584834534455200006170) (lf 117658213859356) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321693) (lf 792718756500865044) (lf 6510321693) (lf 6510321693))) (node (node (lf 13624254603) (lf 3473749) (lf 13624254603) (lf 13624254603)) (node (lf 127005338427527) (lf 6641530507245635469328) (lf 127005338427527) (lf 127005338427527)) (node (lf 614467) (lf 1008906383364194358) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 108862053597240) (lf 7315693605) (lf 7315693605))) (node (node (lf 44533509398541) (lf 819744752043212816) (lf 44533509398541) (lf 44533509398541)) (node (lf 8707709976289488486540) (lf 1008885487811264528) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455598217) (lf 8265006131814288850990) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726061) (lf 81373255860236) (lf 15906726061) (lf 15906726061))) (node (node (lf 47830836387863) (lf 92369916772382) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388627) (lf 109961363914776) (lf 12282388627) (lf 12282388627)) (node (lf 7852433477) (lf 123158724870216) (lf 7852433477) (lf 7852433477)) (node (lf 17248788669) (lf 127553416003606) (lf 17248788669) (lf 17248788669)))) (node (node (node (lf 9597689991) (lf 3178801) (lf 140753998184566) (lf 9597689991)) (node (lf 999903581552459926) (lf 12885426211) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074909) (lf 8264916051025648255006) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 1071941933532561430) (lf 15101321431) (lf 15101321431))) (node (node (lf 95117487743115) (lf 3162467) (lf 95117487743115) (lf 95117487743115)) (node (lf 792726454291169416) (lf 86871082516496) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 954873085387358340) (lf 14362673238) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449944167) (lf 1098987171132375110) (lf 7449944167) (lf 7449944167))) (node (node (lf 936828446616682632) (lf 734172511369134104) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 91277957943850287122169870) (lf 7084261376612771282968) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 100067638165556) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662515) (lf 882782497342423052) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782161559) (lf 95668787241006) (lf 118209782161559) (lf 118209782161559)) (node (lf 93091568025198314593337364) (lf 86871887822876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 747682759421771784) (lf 1761367) (lf 1761367)) (node (lf 17248821441) (lf 96768029491236) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 108863462883376) (lf 1597573)) (node (lf 1677893641) (lf 94568939356204) (lf 1677893641) (lf 1677893641)) (node (lf 30239992635415) (lf 8264925057125391384604) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272585) (lf 882790748511567884) (lf 6510272585) (lf 6510272585))) (node (node (lf 9740205143287027277828) (lf 3440961) (lf 1153029265336860728) (lf 9740205143287027277828)) (node (lf 99517413531813) (lf 1008922877850550356) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 900806791993557022) (lf 4228243487) (lf 4228243487)) (node (lf 942181) (lf 747687708499165220) (lf 942181) (lf 942181))) (node (node (lf 9961448974183116652550) (lf 3195253) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 59926403964965) (lf 7084333429808762830864) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 100067101294636) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 82472499068936) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801155093) (lf 1008913529116033048) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622097) (lf 94568200896536) (lf 35737416622097) (lf 35737416622097)) (node (lf 999913480043151502) (lf 7896071254737473241142) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16443547861) (lf 9445471634152094990350) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1409392645) (lf 3473693) (lf 114362363281476) (lf 1409392645)) (node (lf 1269907) (lf 11678277678) (lf 1269907) (lf 1269907)) (node (lf 35737953558581) (lf 8265006121918684200988) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 882790748645785614) (lf 1810635) (lf 1810635))) (node (node (lf 110512261243017) (lf 3342663) (lf 110512261243017) (lf 110512261243017)) (node (lf 10846928735012479320070) (lf 6641512492847125954576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11806492703664705601584) (lf 11544100908) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1925315) (lf 1062940781927301158) (lf 1925315) (lf 1925315))) (node (node (lf 11745222791) (lf 3506559) (lf 11745222791) (lf 11745222791)) (node (lf 130304007577771) (lf 100065222246416) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259970569) (lf 7822230230848925761582) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 792708304966385672) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 864776894858919964) (lf 99516339626117) (lf 99516339626117)) (node (lf 797232803100295312) (lf 7822239225953552613400) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728595) (lf 963875879145537600) (lf 1728595) (lf 1728595)) (node (lf 16577896681) (lf 130851816718356) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 134154378182736) (lf 7231862348606289805445)) (node (lf 34636696838159) (lf 954863182198366262) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548443) (lf 864783498035593246) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 936833944576983060) (lf 15101305045) (lf 15101305045))) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 8486322021408760414342) (lf 702640711807500304) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 109962437689416) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 891820488761327684) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035389090457605734408) (lf 900827137522073616) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 26941189349415) (lf 117657408552976) (lf 26941189349415) (lf 26941189349415)) (node (lf 936859236700815496) (lf 954858784151928878) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449960495) (lf 96766418878476) (lf 7449960495) (lf 7449960495))) (node (node (lf 47832447049751) (lf 819741998096760862) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 10201169944) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 1008923970718318668) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753327849660) (lf 9445471638550141501462) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 10134610055) (lf 3391797) (lf 9445624768634053771300) (lf 10134610055)) (node (lf 303139) (lf 109956263641123) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 8264925058224903012382) (lf 12953559197) (lf 12953559197)) (node (lf 14967038111) (lf 11811553307) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293082253) (lf 3211625) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044931881915957384) (lf 819747500822282256) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1630279) (lf 7379481350381815316524) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 1098992668690514000) (lf 7986864231) (lf 7986864231))) (node (node (lf 936845489248239752) (lf 774708756306296856) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015240155279) (lf 86871619387416) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344237589254090412032012) (lf 7896071253637961613364) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1108019665060905138) (lf 6124985643284297842702) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118208171532423) (lf 109964250382408) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702322573477) (lf 6420241642551826022428) (lf 134702322573477) (lf 134702322573477)) (node (lf 7986667543) (lf 891797947497889800) (lf 7986667543) (lf 7986667543)) (node (lf 3219847) (lf 129753378816036) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90119) (lf 3326211) (lf 96768163708966) (lf 90119)) (node (lf 7896026202252887867526) (lf 1376419) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 846776247694688404) (lf 774704902915325980) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804116164759) (lf 1098963530357309448) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 13356032135) (lf 3178809) (lf 9445624769733565399078) (lf 13356032135)) (node (lf 1368227) (lf 13423370312) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 8264952079822667284510) (lf 12684992669) (lf 12684992669)) (node (lf 12987084341976450695248) (lf 13154607172) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 774704907479523466) (lf 3178861) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7181017131) (lf 1008898685172187152) (lf 7181017131) (lf 7181017131)) (node (lf 12027736550504384708614) (lf 6715425585324827770924) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 1108013062084804712) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 810731500307120152) (lf 12013707411) (lf 12013707411)) (node (lf 131403384938639) (lf 963862689435271192) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730827) (lf 7896107282434980642868) (lf 16040730827) (lf 16040730827)) (node (lf 1675403389523623988) (lf 91268994875406) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 1204363) (lf 3244303) (lf 134152230699056) (lf 1204363)) (node (lf 84122707067016) (lf 11543273516) (lf 84122707067016) (lf 84122707067016)) (node (lf 93696104730989123407855638) (lf 8264952078723155656732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704851481) (lf 1071941932861472780) (lf 5704851481) (lf 5704851481))) (node (node (lf 110511187370119) (lf 3178821) (lf 9445669823322025230406) (lf 110511187370119)) (node (lf 125905424130181) (lf 14362001475) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575583) (lf 8265096195010743402526) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 1044925283906158628) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 87420906365063) (lf 3309943) (lf 87420906365063) (lf 87420906365063)) (node (lf 33538124849165) (lf 95667175669776) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416071) (lf 105564659515436) (lf 5436416071) (lf 5436416071)) (node (lf 1621353597059760200) (lf 9127264264) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 86321931657363) (lf 734173611149213724) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318524526761) (lf 783709903146827800) (lf 97318524526761) (lf 97318524526761)) (node (lf 1712209) (lf 1008906378532192310) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 82473304375316) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 140750642741316) (lf 4630814725)) (node (lf 10478164998020038606868) (lf 864790095440904244) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1405158271937331224) (lf 954848888547278876) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1728715) (lf 1071941932995690510) (lf 1728715) (lf 1728715))) (node (node (lf 7379454317793767399558) (lf 3490125) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 96218610196615) (lf 7822104113566684741648) (lf 96218610196615) (lf 96218610196615)) (node (lf 1153027620231151792) (lf 11678318638) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876069) (lf 882802294390292528) (lf 1876069) (lf 1876069))) (node (node (lf 26939175854093) (lf 878285499884830736) (lf 26939175854093) (lf 26939175854093)) (node (lf 103915728511117) (lf 105562780467216) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614661) (lf 7822239238048180518958) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 9445615746041636225032) (lf 1941613) (lf 1941613))) (node (node (lf 7822122132367603810436) (lf 954870333855924252) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691421747) (lf 864774696439644184) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 116561118134336) (lf 16309215443) (lf 16309215443)) (node (lf 16510779624) (lf 9445831925420820168724) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 4764803079) (lf 3375405) (lf 130857722298476) (lf 4764803079)) (node (lf 10551960982613777399822) (lf 105564055633984) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466523) (lf 6641602572536254922782) (lf 1466523) (lf 1466523)) (node (lf 1810589) (lf 738675561106538518) (lf 1810589) (lf 1810589))) (node (node (lf 42334217707533) (lf 3318163) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318121824393) (lf 6346391609265000529936) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926090784102505085681668) (lf 116559507521612) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 1098986071620747332) (lf 15906676933) (lf 15906676933))) (node (node (lf 114908697059465) (lf 963849490866397200) (lf 114908697059465) (lf 114908697059465)) (node (lf 61026184060943) (lf 7084252369413516525592) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663051) (lf 8265096203806836424750) (lf 1663051) (lf 1663051)) (node (lf 131407344877742) (lf 127552744914956) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615582834835) (lf 954849988058832926) (lf 100615582834835) (lf 100615582834835)) (node (lf 33538930286629) (lf 123155503644696) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704470204565) (lf 123159664394326) (lf 134704470204565) (lf 134704470204565)) (node (lf 1720439936224313406) (lf 882787994900561942) (lf 1720439936224313406) (lf 1720439936224313406))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 114360350015526) (lf 155659)) (node (lf 13745439023113) (lf 810742501865848876) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857884217955877012) (lf 94568469331996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 698139315498287116) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 40133315338247) (lf 3391803) (lf 1107982273275691056) (lf 40133315338247)) (node (lf 29140078338053) (lf 123151745384515) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592311) (lf 8264961087021922041886) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095056) (lf 15838961772) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 25839664226315) (lf 3162479) (lf 25839664226315) (lf 25839664226315)) (node (lf 11745452171) (lf 6715389541134645952528) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 7822230229749414133804) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 1153055655428358260) (lf 15638257831) (lf 15638257831))) (node (node (lf 7748434236364146507923) (lf 864774695835664408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781442908838841073806) (lf 6641602569237720039448) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027382927) (lf 116560312827956) (lf 14027382927) (lf 14027382927)) (node (lf 16443662549) (lf 114358739402766) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1597587) (lf 3277077) (lf 13288128568) (lf 1597587)) (node (lf 10268868744) (lf 864786796906020910) (lf 10268868744) (lf 10268868744)) (node (lf 135801968320663) (lf 7822239228152575868956) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549291054011318296) (lf 698139315632504846) (lf 1549291054011318296) (lf 1549291054011318296))) (node (node (lf 110510650499205) (lf 3293509) (lf 110510650499205) (lf 110510650499205)) (node (lf 6641602578041397330052) (lf 15033172035) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 864796144030826654) (lf 123155906297886) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876163) (lf 1107975678689460260) (lf 1876163) (lf 1876163))) (node (node (lf 10671497359) (lf 3219847) (lf 10671497359) (lf 10671497359)) (node (lf 90673421238059478307651620) (lf 8264952072126085890064) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 4899528713) (lf 954857684640301100) (lf 4899528713) (lf 4899528713)) (node (lf 15638257833) (lf 127552476479496) (lf 15638257833) (lf 15638257833))) (node (node (lf 117108525670547) (lf 878296495806578716) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318524493969) (lf 7379508360984463310872) (lf 97318524493969) (lf 97318524493969)) (node (lf 53331750363153) (lf 117659958689846) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880247) (lf 96766955749396) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 130855172161606) (lf 13221568645)) (node (lf 121506572181645) (lf 954862082686738484) (lf 121506572181645) (lf 121506572181645)) (node (lf 499755) (lf 8265096193911231774748) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 10403086356) (lf 1810525) (lf 1810525))) (node (node (lf 2885787659) (lf 3244369) (lf 2885787659) (lf 2885787659)) (node (lf 127004935774343) (lf 756690508969115664) (lf 127004935774343) (lf 127004935774343)) (node (lf 140750441906352) (lf 12080971828) (lf 140750441906352) (lf 140750441906352)) (node (lf 7047258149) (lf 1062946279485440048) (lf 7047258149) (lf 7047258149))) (node (node (lf 44533509398543) (lf 774698305241579536) (lf 44533509398543) (lf 44533509398543)) (node (lf 6936768500368374268044) (lf 8265042144118633463824) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614601) (lf 864786791067549742) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429720636300764741676) (lf 9445669789237164769288) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7822230220957885309060) (lf 10940022812) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282405043) (lf 105563317338136) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 13422395464) (lf 1744981) (lf 1744981)) (node (lf 17248985309) (lf 107762206408726) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 2617434119) (lf 3522861) (lf 135255903092846) (lf 2617434119)) (node (lf 122606218043535) (lf 963875879145463872) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362575917) (lf 774706002426953758) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 891797948437413910) (lf 778327) (lf 778327))) (node (node (lf 81000833945388945089052676) (lf 3490145) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128104984289445) (lf 7379409277394614468624) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111478853765) (lf 1008922876038611028) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 1044943975603830854) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844559501) (lf 10939924496) (lf 114910844559501) (lf 114910844559501)) (node (lf 61026049777679) (lf 8264843990133075312664) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921869) (lf 123156980039726) (lf 44535388921869) (lf 44535388921869)) (node (lf 13651122103080490516530) (lf 135249326424076) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 118208171548823) (lf 13087522846) (lf 118208171548823) (lf 118208171548823)) (node (lf 64324987297813) (lf 711654508132024348) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 698140414741495816) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105569) (lf 9445669796933746163734) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1138821) (lf 3260681) (lf 140748629475366) (lf 1138821)) (node (lf 1677910025) (lf 864785690951942188) (lf 1677910025) (lf 1677910025)) (node (lf 31339772698647) (lf 783712102170083356) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510272597) (lf 747682759690207244) (lf 6510272597) (lf 6510272597))) (node (node (lf 9740205138888510980100) (lf 3350935) (lf 9445831940813982957616) (lf 9740205138888510980100)) (node (lf 10773348923200854310916) (lf 963886874261880899) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309039) (lf 7822284265248361283614) (lf 4228309039) (lf 4228309039)) (node (lf 140752589652176) (lf 16509747227) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 25840603750411) (lf 3342703) (lf 25840603750411) (lf 25840603750411)) (node (lf 26941055131685) (lf 7822194185559232315408) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503777927) (lf 7822239236948668891180) (lf 15503777927) (lf 15503777927)) (node (lf 16577781959) (lf 81372987424776) (lf 16577781959) (lf 16577781959))) (node (node (lf 46731190509587) (lf 954870333587488792) (lf 46731190509587) (lf 46731190509587)) (node (lf 1450033) (lf 7822194189957278826520) (lf 1450033) (lf 1450033)) (node (lf 14966907023) (lf 7379562420672666271798) (lf 14966907023) (lf 14966907023)) (node (lf 16443547861) (lf 134149948997646) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1409359877) (lf 3375389) (lf 16509747256) (lf 1409359877)) (node (lf 221203) (lf 107214061273134) (lf 221203) (lf 221203)) (node (lf 1107986125593821334) (lf 864776895462899740) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765570287955020955674) (lf 747682759824424974) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 92919001391241) (lf 3227975) (lf 92919001391241) (lf 92919001391241)) (node (lf 8412526040113556504708) (lf 756688309945827344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568176) (lf 94569274900524) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 891803996086911014) (lf 1892547) (lf 1892547))) (node (node (lf 11745222795) (lf 3408255) (lf 11745222795) (lf 11745222795)) (node (lf 90673421238059478307602444) (lf 819734302119346192) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120437257) (lf 116559775957036) (lf 44535120437257) (lf 44535120437257)) (node (lf 1049465172316979368) (lf 140746616209416) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516071190661) (lf 819744752848519196) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766673) (lf 98966247473176) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027399313) (lf 8265042170506912530496) (lf 14027399313) (lf 14027399313)) (node (lf 135805189939383) (lf 114359142055956) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 127557308317776) (lf 11074183301)) (node (lf 990895282651873420) (lf 12080144436) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564861) (lf 123155772080156) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 85222083723284) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476787339) (lf 3211609) (lf 11476787339) (lf 11476787339)) (node (lf 6715398561535624495238) (lf 6715317483540607893520) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 680003) (lf 12215189558) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 114359611818040) (lf 7852564549) (lf 7852564549))) (node (node (lf 44533509398537) (lf 864770297789153296) (lf 44533509398537) (lf 44533509398537)) (node (lf 8707709974640019669132) (lf 9664299024) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 105564793733166) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 666609714423037964) (lf 15906676909) (lf 15906676909))) (node (node (lf 47832447000599) (lf 774708756708950046) (lf 47832447000599) (lf 47832447000599)) (node (lf 16308953267) (lf 954846689524023320) (lf 16308953267) (lf 16308953267)) (node (lf 5704818709) (lf 963886874261880908) (lf 5704818709) (lf 5704818709)) (node (lf 140753864851676) (lf 130851950936086) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 10134560903) (lf 3211569) (lf 792723698129174564) (lf 10134560903)) (node (lf 999903581552459918) (lf 12886237248) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094009373) (lf 94568603549726) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 1153006726825377814) (lf 1843423) (lf 1843423))) (node (node (lf 95118293049483) (lf 3195235) (lf 95118293049483) (lf 95118293049483)) (node (lf 1044931881915957412) (lf 774711504548495376) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1026930679425286276) (lf 15033761888) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986815079) (lf 1044949473161969744) (lf 7986815079) (lf 7986815079))) (node (node (lf 7674638247921714299016) (lf 878287699444989976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 131403519221931) (lf 711652309108768792) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928820162573) (lf 7379562419573154644020) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880275) (lf 936825693676175372) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488019) (lf 98967322124340) (lf 100615985488019) (lf 100615985488019)) (node (lf 93091568025196665124454420) (lf 774711505353801756) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7986667603) (lf 792718755695558664) (lf 7986667603) (lf 7986667603)) (node (lf 3162371) (lf 11006312484) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 114361021104176) (lf 1138823)) (node (lf 3825410069) (lf 107213927055404) (lf 3825410069) (lf 3825410069)) (node (lf 65424633258023) (lf 95667980976156) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510272537) (lf 891797947766325260) (lf 6510272537) (lf 6510272537))) (node (node (lf 84122371432583) (lf 3473729) (lf 7674737355146901635140) (lf 84122371432583)) (node (lf 95119098552453) (lf 14227767331) (lf 95119098552453) (lf 95119098552453)) (node (lf 516143) (lf 109961766567966) (lf 516143) (lf 516143)) (node (lf 827427) (lf 792723704772952100) (lf 827427) (lf 827427))) (node (node (lf 9961448981879698046982) (lf 3277173) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 33538393350181) (lf 7379481334988652527632) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120453701) (lf 864785691555921964) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 7674521149379438624776) (lf 1908841) (lf 1908841))) (node (node (lf 29139004465157) (lf 10200834072) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737416605713) (lf 6641611576436974796824) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071971074081079438) (lf 8265006136212335362102) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16443547829) (lf 7674593210272011567118) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483134469) (lf 3490077) (lf 127556503011396) (lf 2483134469)) (node (lf 1269899) (lf 11677491246) (lf 1269899) (lf 1269899)) (node (lf 31339772813337) (lf 105563585773596) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 891797947900542990) (lf 1810587) (lf 1810587))) (node (node (lf 6198790635083801870468) (lf 3375437) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10847144907794593103878) (lf 6715299469142098378768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11806492703664705568816) (lf 864786797241565230) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1925283) (lf 1071947981182058534) (lf 1925283) (lf 1925283))) (node (node (lf 11745353871) (lf 3539327) (lf 11745353871) (lf 11745353871)) (node (lf 130303739125925) (lf 7379562399781945344016) (lf 130303739125925) (lf 130303739125925)) (node (lf 7047094345) (lf 8264952088618760306734) (lf 7047094345) (lf 7047094345)) (node (lf 15906726091) (lf 936823494652919816) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670533) (lf 900827138327379996) (lf 117108525670533) (lf 117108525670533)) (node (lf 864788446912544912) (lf 7896026202248525037592) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 1008911876090331200) (lf 5839167571) (lf 5839167571)) (node (lf 17249001705) (lf 134150351650836) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1105927) (lf 3227943) (lf 135253889826896) (lf 1105927)) (node (lf 52228882882575) (lf 954870335600754742) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564851) (lf 900812295054622750) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 1044920335634071572) (lf 1843421) (lf 1843421))) (node (node (lf 24740957888523) (lf 3391835) (lf 24740957888523) (lf 24740957888523)) (node (lf 8486322024707295297670) (lf 7822122127965194256400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 954873083440300104) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 936856485035114564) (lf 16443580645) (lf 16443580645))) (node (node (lf 79724190736521) (lf 79169937760272) (lf 79724190736521) (lf 79724190736521)) (node (lf 26941189349391) (lf 123154966773776) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560226109437932765320) (lf 963865983540887598) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927727) (lf 9395699724) (lf 7449927727) (lf 7449927727))) (node (node (lf 84022336846697872777953286) (lf 864780749256523806) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339638579237) (lf 8265096191712208519192) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319301) (lf 14362001484) (lf 134704470319301) (lf 134704470319301)) (node (lf 134156258083004) (lf 6494001593950499291158) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 792724797640802342) (lf 11208351879)) (node (lf 319523) (lf 109956263641155) (lf 319523) (lf 319523)) (node (lf 1581245) (lf 95668115193886) (lf 1581245) (lf 1581245)) (node (lf 1826975) (lf 11812429872) (lf 1826975) (lf 1826975))) (node (node (lf 95118293049477) (lf 3228009) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044931881915941000) (lf 864783497096069136) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12027736550504451858498) (lf 783720898263105580) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449927751) (lf 1153035864219058256) (lf 7449927751) (lf 7449927751))) (node (node (lf 1204243) (lf 783709901133471768) (lf 1204243) (lf 1204243)) (node (lf 131404458762415) (lf 783718704340123672) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827885064449117683724) (lf 8265006135112823734324) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2007157) (lf 8781316789903305113614) (lf 2007157) (lf 2007157))) (node (node (lf 118209782210711) (lf 11275624524) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702322573461) (lf 6641602571436743295004) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426781003799) (lf 936833943771676680) (lf 65426781003799) (lf 65426781003799)) (node (lf 3227907) (lf 130852890460196) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p41041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11a41a7517b850e1c543625179858245de8688810a2eb025c428c85122e724bc40948ff91fe21e64918878a2e31c948b7c2bf22db434447d516b925a21d28b4c4d30a06459e04b9165916624b440848d39256234a8aac27d221a0a6a25cc491097113a626884e8a27f134c27f5133909e447e49688b2959309f414b4abf95922afc0ee8ab4a2031344366853509d1435e40f88528d1f19dc34747738ee61932806c3e90d9e010c14c4fd38d9a14e43934fcb888a216c496888681af0c2406b81409f273e4c0aa81471f1d3e4e7a9814f1ec93e463d087da9f1706140e3410b83de19f413c4107820e005c0854f858b5a056a7c0c4ab21ad345611a849903a609923cec79d0f1e1b12319c687097a160e47788f1114109d611d82748aff0c241d48390899f15fc3198582899b198c3c987de839f1f6c3ee87710dca1b120e4c1c90032073a064c4cf08ae1332063c0c9002a031a445c05909e91ff62e4858f0c191fee00987fd0ff5200e34387e50f9f24cc47445e3875243d219cc6e109e5023e37182e50e6d023637a87288017018c032806700c2050c047808d02a23f2c2f18f8d1fa24074806805f06f2458c82582870f9e1bcc40182d7085a10a48178e89001600041e083bd09620c5423d844708d6222419c87fd1ff2214442cc6cf052d200e02f91632096002c00082e11ff2200c81747cf80be458c82582870016000416d82df205e0b842178ff920a61b3c37b87ce8bc7054c03180610bc63f4c2c78f808bc7054c03380610bc621647c7912120b521662f180610b1e16347ca45e39f9605440a9808d011e050c032806100be002c00085e3203e3e3c8078379050e1c6c8b182db20ae0b8437a90311ff6200e36787cf8e4e23f448087fd100621444458297088e0c5425883be8bc70234047806500c2017c88f85e322aa1f3c8b1858f1f211f3e143871b06f23e442a682e91a2a457a2f1d11f011e0194030885922aa1c7c26d805f0e364474217858f1c66178c28d85850b16181432687c90f9e1f1a42cd11f1f960234047806500c245541bc871b050e1c7c26d805f0bc6146c30488591a2b44cc16e485986f20b841d382c51f0a345419587c90f8e1f347c945e3850e151c7c58859220244fc7c285791ef60b847c98057068a1ba415945df8bbe178c3265163850e1c3c17482daa2c30f5c235515f89b61534386851aa2bb0f3c219515b80b2072a8acd1451111455e49688fa91b3200c46c862aa26707d45c0504d9226222a7e5c15100c60194030805f082641348998f811f923f2c1bc911ca09b104c0a8808f00ca019c030805f001600047c6901d201a0de414382df05ae1aa435986f30e1e0b848258ff90d9e1c9c47e87fd10a20a5c18a832b0eb24132899c15300ca0184899900f22ab163c7c35133882605440a9806100be4474899901f06f23e3a899c05f0826447438d84db02a2050c032806122aa44cc2a3851b0cf618142c2858f1c66193432f85baa2ab104c02f82870e360b7488e808f00c2447c1bd837905d20b847ca8f9110b23e1288fc15102a6019c030911ea2a71364142805b006145462e7862aa29f4524393490f925a243a8a6c5850b161814326514b9c8e19328a4d14511f9451e377805b09ed22be47388aea28b24bc42851438bae2f428a0c057080a072a42cc6f50d9a002c00091010e4e039c48282971013202442c40db847e036a89fc5d7001a000436686f50e4e43f4275513d81ca039c607513b92262362893c58f0b1a0e42407c84d0d0e203c4794843a24e210a89cc75b072144de4748686a26b1ba43ac51339f16406c1bc900aa2631c6416e512f850e0b7a896c18b040144ae0c28200a2530c241d38390a24f24d44745125837e06bc0185123835606e401842558cca0952890c5910b32412288fd01f1f12163c80e42778cfe08ec09f8276a23b0a1c38d82dea22322ac40fc923103d440637a9100905f08e488841a5834a22b4489882e9217248c485511b925e22a288cc71b05b9445e00680010da61d3c274890b124622aa88ac83911d521a64988868a1f708ec87d5113847243ea888c47d04ad443e1d684c6a21b22bc4738856a2171cd42b251098c56441e454892f11ad441643f892b107543ee33390faa2071cd43e45101801a000436684e921ff1c9c87ec8a9125e23f287dc48b04ad43e61d684c4a1ef0c241c650f588f6131221dc43b21e711941ca50f185120a2c23550ef86120d52876cb51073e34b286dc48f21b5202e405882d02b543ae44d8839926220e2874c29d09020d3a873c18d04e921f6498887ca1cb137426f864ca1c70f3c870c309090211aa86fc4830366130286ec25704a6120c0e550db878e109a86cc1bb045d435e11d81ed04e9435637584f8a1a7213c868c92d10b5433e08a8f88a19b24fc25c88a3901e228a47ac7f911ea1a9a49dc93b10e724644394871926a21c2865c1850061432611d8276a18f17042f650c59132430e49a8842a18324f4425c8f1109524ce49a8932a17f11e426250bd89020d4285dc933126a226285cc49108e208cc1cc84bd01c62284124880d901a20fa415c23301c609240ad8839126220aa12ac239036a0952260c23904a912fe260844b097d42de119865508e2091a85ac2350cda124c13250b3817a08ba858c441091e12fa857c74508d21932856c5690b35) (ReplayFast.packedGroup 6 0xa5a8c4c0732311042e11d810a9117136444545e3894a178a19cc4d90671023e387808e831f08f40c7431385120c4a16dc28705b50b6614382d884a308e412842538472094a12cc23904b10ade14282b6856b0a1415a42b1850a0ac2159c28505650b5e14382d689eb136427a44fb89b213ea28dc4db0a350f6e14583da8b9b137c2e642af850a0aba139c23b04e509e611d827884e308ec13844f789b213da279c4d909e544c604191308c131c5c304437980fe0de288ec0872239451e26c9146a3c71194230843289ff1be426991e309fd4a4e0f28030a5230484018528f8a7224a21acc69b0ec10b0637d827f24f60b021a9c35308b60d62946c63d0b414a2e0c88228a4ff18dc22a927f11c5476629c91d8a513033408e5287808a4762942c1c5004e04028abc6390c7a167242dc6f910b6455c8e152838dce489a871c4a921c54a060c58206907f20fc22a927f91e2224a459c3dd0395219644b886490b709fc269885b11660b0428284130bea081a8b7c27f011a0d948b7517184fe0d948b8527d8e7a42b2494c0451fa643f48ec4835925220d293dd16d0e4d44c6143842f226149e614382df04e149de3238614a3b3134436691d8a4eb43ac25b526789a6499a3b9c7730c9a06342e645e5831219322f0c5e50bc113ae26884eaa4e709fc160522b84fe1bec91551f384fe48641b791f2a4e31be48c5526f828a025a8d0c083050e10bc8d0526d8df2140a935c037043a0262934c1370061499e2fd8504a3bf09fc8ef52658df647d2931c0d50c99498636686f50e49497e0a88096a4bb1b2c8e151b3903646cc392525ba366206a92cd1730131495e0c0821303c549568bb8092a4a7165c326460989b60214304851aa4a30bcc39b400f801e047246dc06511b5200e3358802921312d422345a3925e24222cfc59f0c86168a411c92d104524464918910a4470c9436985792445493e8b583a0a46709fc919524d8ec2219444b8916a497032c08e40c78262031a446c935111a11528fac27f23e9492691c9218a487490c04a51e98bf647a2923c6dd0139491634c8502a487206c44b88bd0a03134c28051e989a647a2920c485080d47a638391e9082e47e2454c4d1043e22a291fc04b018147be39a80c0a23301cc8f791f8924f0a1c88c48db8e0a463c3b587ab1252219246bc7b5086d17ce11180c48bdf17bc31d85f29153175c022862b11ae236c49788e71152249c275869d0f5548960399224a3df47bc432523d8f6a184227cc4d909f147a68f48504a477140c91cc11d104e22da91bc66504a548d632386430c154836454892f00e64832919c2bf074645ae8b5885aa46301142eb818109d6078c4538831925a20c2917c41b0f5548b634f86992457105c16052298c8e182a913c4d900aa13da912d1eb23d2463a8f8c06723e202628c7c27f231d488e39d874e86f30de48b152218d6e1ae4018521f89a6108c8eb91f923d347a445d521d89b61b7402a854909ed486e37f8760a4331bfc281521780ce140a90ac06723d5484e34c9168a423152439b4929912e24a247bc92f11ee1a9a16ec28705b924864968920a41f47fc362520d916a4622905d1f10129001600281e2a413009c084520784fe01948c7c705231d027639e87588137026c000809ca40b1c1c8b4520390722112900c31108d547fe2b48744a2e745cc45451fd849a07328fdc03b0c2547e613f8707058147de25a83a2a2f309fc10a841722f2026a8fac363057d47ce45d91e9057d47c640d91ef912e22f48c451ed80a23e2a8f5c4d30e0617e4282490586f6458a1a3c90510c90cee1a3833b08d547a64738862a3cf1aec3b351e58d921c9a8f1c72723c3447c47d51df86ca0afa309c4d10dae175427546118c22190430951dd8b82183a8edc7710dd61b128ecc5d709d5435626c90d4920b225c482872297a7085c2fd8bd2a3af1c0c3008504a3ab470c03389031033026421cc8e7103110de21b845f0871474e024815f2349403613e900ca3a3217c413c923104d20ce00c801504011046489883283870a8c0e1840d8822116420651cf846a19ac25087e3218209928e6c67b0a12182a88cc0872231472e0f7867d0c1d47260da86650bd93cce33b86928413088410e8fb0840b082401082049e473c5c79983ef1e453e9e8e48fb104323e9a8e4c21f04263f328e3c185038921ae48c886aa38b168c2cd80d9028121be452886ea3871be439351c18dde0ada2f0c5e10c9946fe39e8766a37b034408051bb826a00c216fc4ab095a0b7a8dcc4a9086146de3618030a36b061410146ab8d521aac3b34c4981ce31228d9c897120946c639391af8ff223ea14bc27d007e0cac14b51ad830a072a8d5c1c1081546a60688140a34f19ec32651a581a20412873c23b21ce19328d1c28723431c6416f457f894a15fa8cfc6390c7a166a34bc3b301911a5634b86390d29225622a88a5112946762138939927222164958884a337136437584fb0cca179c260519986a20d64185810284ef12b413b42578472095a8cbc0d10205465611f82390205464e2e1877c923b24bc48e519185120c2c018516980ce45a28c7c4190581463625284c4a31720443fcc7f91166140a8c4c7070a07134c281437f86fe1d9a8c3c4d300e614128c2c6d90536460e3c2918190aa247e489891ea2ff0f3c235517d88ba)) (q (ReplayFast.packedGroup 6 0x4ede88f8500a76b0b9415a53b382f6041a9d8c77507b54ebe25a8448a75b205c8268444a3fb01448fe44018dde016c99142af80ae10041578487238d4eae21c8092a753015c376840505694e9e02a84f4a74b052c8b453a38d9e4d229d0c6ef00b613ea9cfc097259b10e4966539d90f20e829cdc6f90a6200e49ccc6cf271d4e5e01a9168a72b00ec04c53938d9e1bd48a79348a4df00d4030926ea72300d437a8153271f46cc04b538d8442026a9c5c547244d46c637a91b0a7131b6c99653878db62b2418a91a4a70b1b842a99226a707016c99250d580b243529c0c58126ff231446f537d86420e829bdc6d926914c961729324a6f31b849ad52538b2a494a8efc70123bd4dde2d888cf10294dce1f59372a6eb1b6c274535f8e0200d40a2935ea6e71b6414c52a98db64aa29b7c6ff26dd4dc62a98736a6df00d40a99168a6db0f3c21a536b853245668ac8444a6d3175c9935367830a09d29b2c701057d4d8e969881099a310dc20b8cd0a6c31c04032814d26bf0dbc04b9177057d4d760419324a6b7152427b53598e360b6a9abc035028a4d56030921922ca02529a9c07901894d462948724a69f15d466e534da1fe13a29a5c06b26814d2601f832115914d1e022934587d20a629a1c06f082e49ca9a0c0cd028e4b1299fc6ed05694c3e98788fca67b0f3c254843491ff0e8447f8728a67718e430753398376431a99bc1e9031d4cd6178804d00f24c92999c6e30565469e2e091a6a663011c36d932d07d222c44048298a65f0c84993532d8bae13aa995d2d3109d4ca629c93278db62b2488684eaa64b1c3c371932385ba0b6c15a90e305654c8637782b4a63f2d3456181d515dd4c7637782b2a6370d0c15953198426236693385fb11b222e298bc6fb262b4034989c6cf229d141e40388bd0a0d4c4633d860aa61f451414c530d886e086420b8bbea61701ec2a880c2a61319fc13a5307809e155c0614cd3886e105c6695305808e1b3c39288fd228a2b24981c31523a54c063678726a5ff1bec95048b3808e13ac14c85cf11654a9637d92a4a5fb019493551e98e0e01cc1b291e8a5bf011496f52fb8e3604c416d52f9870e4bde38a912ea523061494891b4a3af0e1c8eb41df830208440ef526780e2499a97ac7890d8922b63b586130f56238445652f388d60d04069c74101a54916020857524894bc6435888ea48b16c446688cb2236447c92252ef80da48641b39238a5db0f3c20352eb8e721d828c9c3d723254ba618886c4a5cf190432385a0a5cb43f439452e38c8a192c2ce52e191f61c82189c5e709f5034e0698312a5b31e6c2f451118da60334020832501e2444427451018ae64402883d2d9220118be317910709cd4b7e2eb84e6a5bb116c12b522b80de48aa96dd29d0aea4b6645592d7919e16c2952d2a524c91cae3959264a5ab23ec969d11f23114b4628e8728a59f1be4281911f11f64a823a1c64d0e861d9a395d0d10e5523be39e88eea59b240c39452cb8d961c9a94ec04125394b2636b84ea98bf2e0467081d518bd1ffe3ff811ca58f013c37084f6a58b0d8c8e852c388fa1302960c4a704e14afe2558270a57b0f440c752bb85d601e40615233896a48ca95cc69909d11ffe41387fea56f0b9c03c91daa56b175c5a5472b91f61ca639586990e5143562f390d4a5671e4c2f652b180f645c2957c9130b3d4ab6752864c887712a421d52ab8cfe09ca954c57509d1491692284e8a54f1b7439b52a5a2da4a82932c06b24c94a8e37d82bea5431b34392529f8e26146a94ec57522014a6e3e587710f914a6620185e8a52f01b491651e9a3d2462294ac6e709ed47560c291d4a50f1904323859ca4f312a4219525d81e600c2918c7f5019148b68c4870706c647a290fc679219147ce2ba80410d9a43fc88051d1823a474415f51e9917a219415f51db86f6475e38a82daa3ab080c10384ab0cfe43228c2c71b0a3545c6386851aa1bb045c3fd50db842648c23b9d0e50ee52f4e29891d4926b09f48c2493184724372415c477105524be37d9170925b08ec93c492b8dfe47ca492c52f17a5248e03991e8923714b492e491980c24992489c70924a1236e20c88da91f301948fa48f180de48b2477c4d923b5239e039921e91cb134c8eb485984fa2162123c233048d098611a826084cf08d4133429584fa0a5214dc27d05350a4e13e8292853309f414c424984660922125c2330495090e1198242848b08cc12244e589a21392273c4d109cd13b626884ec91c710f486d426b846a09aa132c23504c9098e11a8262858709fc16142bd84fe0af2282c4d30a090afe13f82be8a0f134c28348a58a724a1a426c8a5109921064528840912723c444948c791e223ba44bc8f1118d201e44b88069037225c40d480591ce201245dc8e7117520864738820918b2464462482d923220b243fc92b10fd22464988890900324c440048c19262230246ec93511b9220e49a888291c3244c49248cf9246233a40ec92f10391fde49687f68edf246c3b746a791f21a9a31bc8e50c6d237e470863691bb237431b489391c618da448c8df0c6d11564498454911f224422a4801911e1152009c80100251ffe3ff80128fef1fdc0094805900a004a403c807002548de11c9236a43301b490c51f980e647e290ac52f24290b7e14382dea3830a148e042978daa) (q (ReplayFast.packedGroup 6 0x15d477c8e450b1a3bc2722c70700e63912a88c45d08d20d544d78ebd1c4a136426d8ee31de2010438380732a223aa419086db143e2b242ba884f1df24344722d1f50b223912a88cebd09b63bc438384d91dc6010435782b32a223c041788e0302a214948b455119d7a136c77880730e0e136477185230d9a5444a8b88bb0a05545e0398707047e08ec431890324ca0afc9a88e4506b63be4a89c1670281544638f82fc935f08f411f82870062136426d86af2a2638947718ef1008226bc75482b305c60b947018f0102a214f450dc6f922d126be26c8ee3008208e41908a1f135e039450d8f0109b23b8c36d83210082136c77889f305d6380c29295109437254426d8ef109b23b8c2918859143627cc42b80bb0872380ca8ac067012d544ea89950ca29f453c42c5513864628a2a88c06727c1543e8a288fd0e45543635784db09b254341928a28aa1b08f411c8e1d1c3e385436982b305c60b9470d8de91c4600ec29e80670df21c9447e8903223610e427580990b9e083410d81c71c1d283611e823f141a282c018550b86463852a84c23f047a454c70e8033009a015c6f48e0f0a7a1c9448184392a0e086c70d550781324fac0338e0d2a0b163c70f4f918cc612147c844018e36021c200550381d60922a80c2c505f953fe0dd822aa9fb1b9c37285e8a9f719f43da81ff0c1d227624784250976221444e54f985120a1c1c554f78caa50aaa7ad11300a252eaa79c1f903fa00c2a78c66b0466195444854ef880a5342a76c30f072153ae255867d03fe09d2a74c4ab03da09c2a73c67d03de09caa72c67d03de09d2a71c4ab03f609c2a70c65529b5113e32a94db222a1a1a19bc6470c86183a198c337089e0cc2a6fc93321861284a5582670eb604342d252778cf649dc2d254dd8b8219ec28491cd0c1a473e3d181d1239d536e23b80e30491536633287ef0f26535e24587daa927199ca4954bb8cce52eaa6ac3af2999534e0d9840ca98f11bc1cc94c6a9a31bb415b54cf8cce437aa66c2c705e90e4e33d85150b490e3e1c98461071d532e33d81e90c1d53260da9236a94f120ca5354c786060ccaa62c2c5086d09ae0e8810d04d5530e0da85eaa9830b14a5fd1e3071952f60f9822ca977122c26054b98e320b62a5bc5c9031d52d625283bca9671fc426450f9894a43e2a58c04b018550de32f847f286d52be3fa84c8a95b249c2cf54ab894219cc3f254a98ad6036aa53c1b304a1529637482b2a92b1294a4a51e78d6a479a3bbc7770b99528e18b83f0a273043489c54498cc25122a50c47d27e9527e23e84c8a93b1bb437487dea9371e4c3ed549988fe525e3f89424a92b0ec485f549389161f72a48c7ef0d21523e2458254a91b0374889548b8fde52263ca87daa90f1b9404e546f8ad651baa42c2b90f4610daa41c2d12371520624a87e2a8ff19843f7943aa8fb0edca29547b89461312a3cc131071551de3f8847b28aa0322a3ac47b0fe25152a39c1d1251551c607d80f5006151be09280daa8db0ed414e82f4a8d7159c46e5469879e102aa33c6e709f151963d181d1086d518e1658430a8c312243f7865f0fb524e621389390fc5517e3f79444a8bb22144235459890e5162a2dc5c5031d5166330940aa8af1984a1d5455a226199c1a487dca8a71fc40645451853a513c3e68350a89f0a74204542388f60ea4a11544d8b821832a25c0fd222551262dc8f32a88f1fd4a22c65f2875510e32f941ca88306ec205543f80fe00c2a1ec6610fea50ee33b8690a8731fd4349c6770b72197c34954378fea1f72a1ac4a3286711fc2644c79893e128463c543188fe5092a0bc4ad282d50be25087e3285b4304133542b8332091aa14c40f284f11941a841c183821302449c8931279503e075940ea84b0ec4a11c4a5099550863d487e2a82b1fd4a0a541f878e2232a0ec6750d21503e2719419281e133a9bfd37f0af5506ea07857ca83311cc32b80eb0346092aa0bc12d243d505632e8690a8270ee40645411825a0e42a07c8c5107950363d187e2a81703f412b54098b82501e2f694058bd2500e02c9294a80307449ffc7a308694ff6162838aa7f71b8c15853f98cc220ba9fbc66104ad4fd625184c89f0b039c08a839b04ce3e1441688488a0b019429787070132459428253f38db64d228dac2232369442610f85d7008a442427553f18dc6013415953efa56215440fa80c4a563154495852118dc248429f6d37307d645629f5c0610296024a9f4c21b268e214404d53e7808e4dcc8868612a7cb01440e68239049e1932865c07d21954f8e38382bea7c34d240a89174a7bf10e404d53dd830e0f6a97cc07f25f121ce3678039102620448a290d110b20a649518473060621ca9edc03902a245d49d1400b8132002c04d48738df601949519273078e125c1ba8873111d4f6637d9300a7af1b8c39b53d58076088492cd2590c254f4e01b926b22e64762964c5db2591475e03f91d6a7a310e448193cf8df61c9a9e6c6fb1fa54f2e02891fd039a43c492e53c983b21fea9e3c6cf00721bec0308813102245148688859053224649519273078e11cc1b4836d278b22349e1c86706654f0601b853b2659437602982b283bf204441890d1102609fc9a1841703021a8c15e90dd03bd4efe1f48292a77b1b641f780932777214414c48b38db622ca9dcc67d2191) (ReplayFast.packedGroup 6 0xd5443d88ff120e28dc19186d51592213c429890f1216287c702804f1dc9287e51b86d506460d6c23484630e761d843a786ff143e013c77c91271db9287e23484631bd237f40aa91271bfd241e22e846906aa0d6c47f84630722287c5ca873b1dc637a40aa92231bfe241c893890f243637f2771c04d1cf12e56702804d1d55287e369803304720c8c564884f10a6215c487890b115e2e547138e050af2012c6038cb7143e13b25cac6d309c21cec3b092230e9e1bfca828ef891ff00cc47f8b951bd2013c0268e1d1c8a385436983a115923af68a28876972b0c941d088770b4645149118297146f28dc02d804f1be528de6fd804d1d4523fe7138e05064a013c7728579196e02b458a487b88d2118c3a6839106b61fe4019887b1c8a28dc36a8ac9109e214c4878879074211a4231835b02ae05447108e27224e1cec3b086ff1c3d21ee23484630e9a0e341c8835b0ff211741aa823d047e454c43d815702a238847138ebd224e1cec70f86ff00ce1d8428188bb122921ee02b823f047a454c1ad8033172a23fc7718ebd064a0e8443b887b0b4610e491180931cb23c2610d8ed29d7b38742928ebc9dc708fc11e91531e12025a47fc35b1c4e3b941928579196e0b94781853d11fd2e5611f823d22a62e54771809b1e13204c40a911b10f20e841928e1d1c1e3bc636993c09dc708fc11e91531de23b8a780c21b1da93bc6110873b1c363b4c1928579222d3b8e730821b1db12e5603380071d7a2e547728ef30a6e3b3e2c78efa9d7b387470f85370b1e38825cac325074221dc2d1881d244603c476e858f1df128de019864b0c8a18fc3248e451c2a3aac0a883a110ee21ec2d1881d0872488c75180591ca226bc049800700ce03c495685770b1e3fea4d7c21b1d411d364d7874d1cf11da601987690442002a3b4c1511c8a00cc32586450c7e192428e822127d6024c71a806700c64ab4733858f230a07d47fd857717291d363b489af1d261cec72286d5052e214c485874c8ed328dc22e846906aa1fe44d78e931c8a18fc322864b0c9242bc0198e151bd21b54564884f21a21da470b8a1180ca477a3b4c73b1c2a1b540198ac910a6242c3a7914511fa215c21c884f04fa006c00e845d08ce3af4711870f1c36284470e8ef909a23b3c47a87690d8a1b7c714840907d63442767c6ff1c3e163c7068cf984424faa508ce1b1c2a09f400d801d08ba119c02c86e11c1e101c36283e90ed2284467c875f11e93af637a85450e4928de51b8e129c4b08fc11d9512946f1fe4027845d08d20d544d78e930e76391411f823b146e1b5414b8853121621e4911874f1df2380ca898e3c9c070d9c0a383a0946f013c11f823b1d4615e467f8cb706ce02b40a08e34943f02c4730819b172926be4d78e9293671c3c16d49af847e08f48a987f9009a117423483550e7626cc50f8e1d1bd21b4c4d78e1705b61c6c3878e1f1c46149403391b0945315e46994a1f864a32f24d9c057009a08fc11e915300660a8c4d98325143e37ec72c815114523ad41b2870100ca0e848b582be945308fc11e915305ca3b4c770821b0dea15148f2925b0015287e19282390af21b4c9118cff180e34344868365115e13a427681a31ca637b4172853d1cbd26ce39d804d047e08f48a980331c3a37a436989af1c2e0b94711853d0dea54248f28e2111fa446c88049af86ca1c04032924d057d1fe622e846906aa08f4231823f0ff2287c142828d22a654644d78031145226cc192950d1c4e385c1c68365148126ce26d84690472118c7128f091dc63bc4701838d1d7a0d9451b80eb1365380e37f804105c60b947018f0102a214940338ea9812e496c9504a2988ba11a41aa8a28943f11742348355143e3914514c23d047e28a2722ce452a163892722c321064a3aa26fbcdf706ce0d8c75f4df78c96191431f86491c6e0d948a54a1f88ba11a41aa8ecf143e38623fcc45d08d20d543fc8ecf1c3226bc50fce9f065608f411f95110aee15e47658ec709b200c414386b109ee15542a982f913e126be70c8ecf08ba11a41aa823d047208fc14291532a3200c476384db0af21b4c0208ec9143e27040718961135e2a0427480bb116237dc40d9514935f148c2928ecd05e237da3fcc45d08d20d5411e8463047e26bc72287f90716547414291532a3200c426d951f1c2e383470e8e1f00d648b429185251c460bc46f4551f864a548c506551d88c611742348355135e1fe41c58e45047a08fca8f83252a3a283401884d92a4754442bc95219d6a0d8c71e551f9c2e383470a836306462832a8ec45d08d20d547228325144928a6514951eaa3308f411f95188ff3391422e846906aa26bc2cc8591047a08fca8e83252a223be42bb84d922a63ae477680311ff61c1c03986b1052e13dc427851d0ff154762c8823d047e547470a83232a223be426c951f944a00c2a8ec591047a08fc142915300623be454a551ba2ee025aa8cc2b3050a1abc0185517892612eaa88c23d047e287450f80309df33be42bb85731c393be671085791dbd391622e846906aa26bc11e823f1c4a3af4a888031050a1ac4754832113e239147718ef91de21c1c71282851d520c844f88239135a00fc3588a1d09ee039428e894d22d202ec7014ef989ee152c2a482f89c8b117423483551d7a0a147548e2506424fcc4278a1d21a2)))) (q (q (ReplayFast.packedGroup 6 0x37e422e84631c16131c3c555438f9a381c3b587bf1c1154ee36d93490db60c84020885310ae207c457819309d237ac2c785211bf925960768965248e54eaaa0c039006a3852a9fc7092a7d54ee9108e8ca4771664721521580ae53ba4b2d22112ca3a324b5c06722ce48524b4c0cd247525963848df101da1cf422e8469069e1ba4142863f2a762594a9f87db0f121e54362801d276925962c686490c8a182c384823f047a1174234834f22a603b437482850e7a39fc31f84670f8217a43be86c52a7e164404795250b6e16d44b589690c2e2592a9fc46908c61d9c2c8838aaa77117431f87bf0f7a1f6aa99c53b0a5e3b72910c0ed08d208f422e823f244254cca9d953f22a60d3ca98553f8b1a54fc29e85312a2954fe6fe85231bf554ee910953b0a7e37faa9dc545244154ce910823d047e54cca9d91532a7b54f429e85431dbd54f66ff85351bf554eea9992211cfe08fc11d85451bd238146f98dff06424e8c0aa885310f2380c1d08deb06b654e60be8140aa6748842a29532aa6f192c322863f0c924ab4a9b8ef2aa6754cc73f8de91c0a37cca9bc6f50d9e543c9d15533a44239fc234823d08c608fc8a995331bd238146fd85231bfa163c6f5839106ce08fc11e828509b600c411c8cc7183e0a7c68280eb1ac554d60758b0aaa6708fc11e9153050a39fc29e85311c3a3b7426d80310b1e28fe02b8e5902a200d477284690472118c1c88e3d019a01841b38a3f198e307c51d82a31a8206540cc87fb1026024aa98c6e7013954be2ba8dceaa5b3b749cd8ea2aa57055c0a88e20aa530544709539b80ce4e6aa93c09700ce3a22a92c14b02a23832a91c64b0c8a166aa8fc073125d5476066814725dd541e2cc8176aa0b01b491d52219cfe08f411f92212a0e37a46fd91532a0a37caa83d5071d0d54562c68edcaa1b088476955079cfe08f411c823f22a6543470a86cf00721ca447e8903228a10e414c950707ba083410b821d1c22383ca89c059238d5436a82823f047a454c966950b806a002ca84c2211d41541ea83938eaa0b4e8c8a2922ca71f026c00581571c41488673f92211d05493611e823900ae071a910c6cd047a08e49108727251e23f4481911b228a10e490d8de91bda01049f984eb0c2637cc2e78e0700ae10140e65221a44248b647e8728a4431bec37c823d047e446c8a288a50e52240c21c921b1bd237f46fa8ded27e60a1c6f9805709b600c290dc03b0442026c00581572a0e38828dbc73d22f5463e2db817ca22f1b343678ec700b63a7a888c2a9069d3c0611e823f0d8246da722c0671a5f088404c4cf987d610645214ce7847a08fc9104a298bae339a076c0ed1cfd1fe60aa8575162903b60768e8e8e9b117411c8467180e34bc0d184071a19064e066814701e103b622e846906aa1fe43a680ed1be2064c0278e87064a28a24a7ce890a463a3247fccb70ed302b458a81551d15064e0198de9009e01340258e1d1c8a38540c98e230ed23be47078e1d0c7e19242f585d71a5d1da67078e1d0c7e19242ac858d1c3e17ac29085d71ba1064e369885910ae451445788fd220238842c68e1f0a46470a076ce130e9a1fe4019845d08d20d540a8876911fe253c07681930b22390a0c9c0670d9214c437c938e81db019c2698151064a00cc0668cf91e023b8402d80591d4e397c13e8297109e214c42b87f7103e10e4076819301253c060a88525120d33e636485310df246cc937494f806616341928eef129e204c67c80591cb6164471f8f0127d533e65148edc929f1b24325823d0c8a18fc324823f2236451414b92ad22a63b742bc853d09d123fe3b48151064a022c3a687f9006611742348355129e33e42bb8ef91dee3bb402d8ffb04fa4e8c4278857087216640bb8e4100c223fc9f54cf982a20c94045845d08d20d5467c50af8a861664777494f8ed20544192808b0ff211742348355129e33e60be8b14929f019c0a885771df23bdc02d939b1ff523fe0198239162a2b444a785771df2038402c87f7032639723b4c7690e9a1fe431f845d0fbe1b549a488570872214c40f8151064a00cc47f80f1000e03349f080930a5e088476a85991c752e5629785411dd923fe36a803308ba11a41aa857711fe2e5428e85530a924f840338eec972b0ce422e84cc91ff15e4192845d08c61f042638eeb1da61e2e25a8d268ed3054419287f9006611742348355047a08fc3b488ff172a454c02b82a30f1633e42bc8ed31d6a396410d806501262044868918f0f7a3ba267cc239180e343431f864919f2068c2f58d2e99f3396439a853b1a512e5604582f4943f13a48b9809691ff0c9422e846906aa32f23c5c45d0c7e1f7a3b4c32508ba11a41aa8cbd143e1d340a8832501161fe4019801d08ba11a41aa863f0c920b943b48e3511fe2e540668cf91026207407885791d4601643708553067245ec3c585ec8ed3054497c8769102a16442cc88cf1ff63a942bb852b0b612e5650f874d0e121fe422e846906aa38d40668b950ec644ba67cc03319f12e560a883250066104c3b48813102e207482680f10af23a8c02c8e51135e111448483ed1d621f047564a1f943e0b947504a1f8e9a054411e823f23ae3a848a9808f0a3a38ec76989078af2444247fc45d08d20d540bb8ffb0aee2c5243dc90d115e13a23a6c4690e9a0d6c3fc803308ba) (q (ReplayFast.packedGroup 6 0x150471049358c8a192c2a485a1230a08fc11e84db050e00c402c91530066117423385411ff63974190821d126a101c76b83e9161a2e3c09881f5223924d610e86450c9239c43078063277a1ef477e4877847e08f426d8287006201648a984e11bd228dc1908ded08ba119c6fc840707d234421acc27d1cfe08f411f89651bd237fc6fa815512d624d470283650e0228a48a98df3007e0c841d0887710ea45144878359159128a66ff85331bf524d64b5851d126a1c3426d8e0692d709f44b28dff1bd224d407686dd09b608f431f8649047e25ac39e8e49050a454c0188dfb00ae1d642ba8ded053e17ac5144e4981da24d44b5873d0dba11a422e8cfd869e1d624b5c9651bea09f46f489351cfe11a411e845d08c608fc1c68e0506ca25ac8a98549069e37cc1908cfc92d737fc6f48dfb0aea358a4b2ce7f04fa54ac49a870d01da1b7426d846908ba25ac70b80651c92259469e8e1d012e204c408911b21a2477c713873d0eb20d3c14286130d8a1e247144e65812e45dc8ef4e4992d609f4710853712ca38724b5c96b09b624d4386851d04fa192c234864508c608fc11d8e07071a54e42d04e0ba6fa3a8a704c06524aa477a703c0ed0dba11a411e845d047e1cf43ac8737069e0a7c142803092d739fc13e952b126a1c3407686dd09b611a422e863f08ce19244b2896b0e7a1d641a782850d8a1e243be87bf0fb525ae01a84db047a08fc4b582850062015c7038065012e204c408911b21a2477c77d8ee51cc215d496f4e0792d608fc11e84db050a00c402b8eb91d6a394c2ba93771bdf087404d496b806a25ac75c8eb51d3a37ae9f9910d255125ae01a8065012e204c408914521a2477c75593f31dc9259649a823d047e454c38682f5242124d613e92211cfe11a411e845d047e388c7008ef71d76054449a8f0312ca3b848a9834f1d4e0be4190950715ed259649a8f0300ca054401a85750a6e025c409881122364344274869911f248ea49ac06502a200d411e823f06ca477c42f886310f210e41d08097064214dc75391531dc122b60b98af8915300d4997427da4423a344b28e7f01da11a411e845d08c608fc36e827d069e0a148a989351bd238146fd896b1c9237f4454829f05ca00c46fa838d06ca1484a8e8a331cca37aa454ce050dfe08fc11e91531bf60104234845d08c61cdc28e951d1bd639941c682dd082622a470491310f7e1ed46f78e0b098e37e42fd84b51b9522a639b851d0bf222b470393a91bf222a46f6496b9c0a08fc11e915308d2118c387870d0e16339c6fa838d00ae0d946f68e091bfa37ec322863f0c92182c2f585d70bf2359249ac96b12ca192c32289350e1a169249ac96b08d2259422e827d069e03b436e8e491269393670b8ebf1d6e547471b4e49850a08f411f84db0a9a00c414f873692d708fc11e845d08d209f41a791530b1e54cc4b54d3d806a00ec70e496b8b1e08fc11e845d08d209f41a7915312ca39fc7438e891c2600ec033815122ce3a4c2c78e890dfe485a49ac64b0c8a1692492cb27168e1e2e1cc8b1884fb03b431f845d124a1f6c11f823d0dba1d6435e86bf006200cc69e827d12ca169c73f874708d208e423186491c9a24d402b878b05460e342f88e490f7e1fc44b58df71ab6341460f8d411ac6503c6b44e498a3a153473295251e1a549c40988112236447c72491fb2a19392677a8f0b24323922786c09b1026446c7868e1d23f638a2786cf0d23f63b9476e93571c793c3677a8f0b26ae3922726c0ed0c7e1174492823f047a1b743ac86bd0d7e00c40198d3d04fa39fc11c84670c9201742048f0d0bd20724106851d1c9a38547518ead001645cc8fd4e4daa523932786c45d124a03b469e823f047a1b743ac86bd0d7e00c431f87db006609f473f87bf0fe21fbc4b581730b7539362a68f0d271a204c8a293731dce4fcc7144925847e08f407686dd0eb21af435f8031006634f413e89651cfe11a423187cd124a14742a68e4d1cca0d6c1c689351e1a48cca9490d7271948ce70a8eab1d4a05448fbc6ff22d1435e40a887921ae47dc71650d7902a21e49be4f0d9c363b547698ea100ce1b6c9f04e65847e08ec2db81409c9b24942a6864512ca192c2d2492581da1f3411f823d0dba1d6435e86bf006200cc3598d3d04fa259473f864b08d2117411c864508c6119c3de87950f26131c492893500ba07244b58391225e10d40fa91710b4925ae2c7953312d643b46dc496b82863a644b58e88924b03b469e827d12ca39fc234823d0c8a118c233864904760e342198e4d0b1e182c105822d1cca24947444e4daa4a37dc7268f0d1d7e391c38290d69c9b5494959870121ae019471d92331c99435e03088f921ae218c06684391c3a14ec04b52b39d6a14ec6ad50d780c24b1269ec6dd0c7e19242a99403256613ca13ec9651bd203b413e8e7e9483435c078427d9bf63814234846304fa24d41c689351bea0d9469e87cd148134f66fc845d08c6382c26384b51aad29066fc82851bf618fc3248e070f16290402b82a31bda17c42ed83ed1a79290611e823f148200c23c5c45d08ce4fec3c59518926b117423382e527f654643ca878b80ae102a13ece050dba37cca9d87590e721b6c190827d0082134422e846727e6213c6fc878b0f9a550c703840911ea0fac37f89351bfa138c2a68d0a8f17) (ReplayFast.packedGroup 6 0x3a2c73f8a1902aa118c234838b13e61174466834f04d208f411c823f0e9a28a40184b13a48e1682514cb0315b602b46604a1988d227cc22e88cd069e3a2c1348e7f01da192c11e8645047e387c70b8e0d09b616845148031009e387450c9247254a388a514ce8b08c611a41c58e7f1c2e38340a7836302f2254a50cce1d248e14d471149f393e613f422e8469119a0d3c74582691cfe384ca918a2916562864294851f1dc128660aa823914322c0c56d80ad269e3a1a56dcb4915b603ac5894b03816a02bc5678b0301d62bda50cc155047a08fc50c80309657055411e823f009e00c42938a19943239e419084e70176253250cca19147f0c8473c4a2981da117423488cd069e491a500d2d527b127ce35e845d08d223341a780ed0d5e1d624b5c3211d452336745823f047a0a14134804d00621d3473f8e13047e08f4142804d0062454c74381550aea147c4b08a81017628023a6c4db1d11157e2348463047e08ec0a085990719139e11e823f13e227cc018427d89fa548a134c27d0abe37fc1348eed00ce28a473f952b1c424884273864b0c8a166c2ce874d240a3ae4466896b1ff51d3613e82690abe2e546ff455f81da39fc910827d04d2139c3258469047a1174322823f0e9a157ca958a290b361674923834f22a654cc4668a3f0aea3b749028eb4947f387c9028e16945308f411f954122a634f22afc74d1cfe488413e826909ce03b43258469047a1174322823f1bd215d46fd9153069e157a3a6c0ed1cfe488413e826909ce08f411f874d1bd237f40aa8a291be6454c6fd9523248e0c5400348cd85ca475a003c51f008216c492288cd000e20740784a2984d209f432586450b361174234828d069e39fc076922104fa09a492384e68ff70bd439b474d84fa09a45ca8e7f04fa54ac134874d1c3e019c11e823f0ff638548a98d3d1c3a025c409911b242613a23fdc06700722e4a3a6ce7f244209f413484e701da11a422e803514520a341ac834f0e9a3b74923936f1dc91d3613e87fb1cfe28a422e8469051a0d3ca9582692a2234a402c84ef0e9a396c01a806712d528a673f827d244209a427380ed0c9611a422e86450c7e192451f834f255a4dbc5144a3f806a39fc13e952b244209a42738a3f16560b9475b806517274ddc04b4b2b847e08f48a9855d19b928fe13e8e7f2a5628fc96b88b694fb3b9453e8e3c947f019c13e823f047a454c01a8e7f2a56488413484e7012e204c88d8b2b05ca28fa595c27d04d22c0c0bb864b0c8a462428186990b3613a453ed1d71d6928fe8c4850325723ad23fdce7f04fa03b491082690ff6139a514d2471d551fee18a864b0c8a157e923859a89cf08f411c823f1c46380477b8eef006a54ac29584d300ce28a451f83211d4e0a148a9855f1dc2310453e8a8101be00c402b8e5f032e204c04b4197a2361fec0cb84e6947f388c7008ef71dde54ac51480670a5600d411e8239047e28fc753828522a6157c7708c411a522a0401880570552397c6c18199034602548b984e6947f019c295803512d528a6033852b006a08f411f85751dc2454c753896ba4264f82134d22104d23a3249ac7890fb50d6629b8dea84d30d64076846908ba1b74134873d11520b9467e48a98dba136c39e917b08ce192449387af10ef1e243be426990ee09a413e8a290ae314ec2a08ede874b12d43428cd884d339fc13e85712a5618fc43b835908ba19142318269098e1a3445483a51dae3b4c76d85750d0a37821d2d38d0472205443c89351dfe12d41d24935902a21e4409914504720e9425a8eeb0aea4fcc67582e51d610e9661f8dc101d60e92454c63f0c8a1a347108e1b1c5a12d43428dcc84d315c443b823f047a136c1ac8287006200cc73f82691c36387490d88132236184c3e08e2884d315c443b823f047a136c1ac8287006200cc13e8e7f04d23b7c76b921b1026446c30987c11df909a673f827d0ae254ac1348877047e08f426d8359050e00c401980ed11523b4ca86938f1026451449a82e5147e4bec58449359d464dcc3e68ee6915315d439a8cea8ae309a413e887706b239fc6f48dff1bf605542ba8b5702ee1cd497d426984fa21dc1348de91bfe54bc6fd426984fa191432585a106b239fca95826905ca25aa134ce7f04fa54ac322864b0b42043411d8359230a21dc11f823d09b60a1c018803308d208c422e8239069e25ac49a81d11c262cac1068201058a54241908c0518da34a432d8c790ce609a4a868571108a22a42e8889096574e3c40991451d0e4fcc73c4935aa56191432585a11656384c19089349657118c2338b13026244744b2c7b5086924d6a958ffb1d42399c75182150aea4ddc9c74877847e08f426d8359050e00c413e8e7f0c9611a422e82390c8a119c8a9854900b20d3c2d088772a5624d420389650c1208ac5958b9306423feca858e51102a26bc4678b6901d616c24b2c96b08ba119c20391850c8a192430781d112ca447420981f516562e4c190950b1ca23a8440b89af209a2e941cc8446972708e46028d0b172606645c7c2211cad2cae22e8467080e38547078e1b043628de1f48bae92cb08ec0868231047204c41628aef15b62c4c5958b3508ea0f1c250867312ca09a24b5d35902622c024b2c84510020c5c18c8e14926b39fc13e835908ba11a411f823d22a60d3c43b952b126a))) (q (ReplayFast.packedGroup 6 0x2b42a780ed0ff21d3405e80bb0ab2147473f846908ba08e44a389491c263a1c7468e890d9a13141a7894f01d62542262c45d08c60b8c73d84c51d0601cc4ac84410581253e73c8e8709cf011c36d8a0d27e502b613e80ed08ba11a413484e7009a0d3c056809d0ff21d3473f84631c263a4c4a78391071a163c17587691151253e0268e7906423894719814706ce2d22454ce8d1c2639e49c98e92815b03b437286dd08ba11a413484e7009a0d3c13e87f90e9a02b473f863f0b761f6c3f98e13015a11a423188a9224e012c0268e8d1cf23a247278e871d06148c99848a99c4a24940a38e3289cf08f411f84e70d5e1ac401844e781da09a413e87f90e9a11a411e845d047e22a401886bd09ce0bc467e44e7847e08f445480310d7a03b43ac8e13047e08f4454803109b603b4134827d0ff21d3473f864b08d211743228463062a0d3c1718969129e3b7475a86f900e6139c3fc8eb50b224d0471e496989b63aec777870700e625a42c893411c8525a626d864b08d2191423184e6929f136c2348463129e0e347128df71466148c75b8e3f1de649948b58e02929f136c2c88a870a463adc71f86fb269522be03592c4915303b4234845d050a1afc67e47f98dce013c2aa84f68e9b09f41348e7f08d21174231874d050a0a1c1a789f10ff20c844548e250b220e32454c2871c2e118ca7c8e0d06c627d23fcc23913560a1470a80eb13fd1d3613487f9009600cc3a68e7f1dc6384c7438e4f2746215c45791d88ff308fc11e8a0900611da64a78e868e9b3a3413e826901da192c234864508c61b742ac87370e121c3c38684e7871a38942d244cb8fe2132a13ec26901da1d3413e87f909ce3bdc17588a889cf09a43a6828716561fe476f823d047e1c7c3b484e7009a00c426d8eed0a46136c2ad89fc89cf1fe47108e7f0e9a09f43b491d71c82051c134828716563b7c076873d0c7e11a422e82390c920d3c4f984e7196e012c5818cb509c61d6465c86e50be11da6134874d050e2cac3fc8edf0d9a388473f8469047a117411f82e3069e27cc7fd9349228a23f43b4803109b63bb447fc5230df24a823b4cffb1dae117411c8467009602b472e84070ed20fa45ff80e516191fe6134874d050e2cac73f8469047a117411c8467047e384c0aa88ff05d60b8c1a7896909b600c402580ad016a02c42038adb0ff214d44b58e5915a22ae40cc8b0c8ff33b8475383210ff125a64b48ee11d4e3bbc2ba804106421b6c564851f141b443427449698c96191431f864912d2283494e91f311621be440493a32559283676e8ea30df2258698993a291ff09a43a68287165623fc506896112d314a429a8edc92c3283447f874d04fa1c5416d835b1cfe384c0aa875b04d20a1c59582b912c23b7453e86f900da25a24b0c23f047a1d341438b93006239fc13e91d71c2605542ba817912c12e4e73f88ff0e9a09a41438b2b1c260554234845d009a0d3c96d8b92941b39fc47f874d04d20a1c5958e1302aa11a411e845d047e136c018804d069e28345c9929d116220249d18e789727013411c896b160632d2506c53512d632f247fc0ed0e9a09a41438b2b04fa22a48eb8e7f1c2611a411e845d047e3b842ba92e309b600c4026834f1d4e0c8447f48a9a3ae192c32288a90b39259601884db0b3909f6134874d050e2cac73f823d0472259413e82e3141a2e4c70a8e231c4e387470d80470d9e14d493088fd223645142758299201a173c1ee8e0f19bb012c0e64b939cfe09a43a682871656259413e82e3141a1174234834f0c9619142cd815505c60a1c595864b047a08e4322823f0476136c01880ad016a2b6c2d0814106b6342c3fc8535172528367108edf1df63bdc7fd93f30dea1b34a87427d92ca09a43a682871cfe11a411e845d047208fc13e8a0d1c423bdca9184db26b200c41ad804d069e3fec9d18bf7196e214c072939c941b09a43a682870c9608f4322823f141a013466e4a0d9cfe09a43a6896504fa0a1c595846908ba118c1a78ce70096548c9ac835b072228340aa8d0b02621fe2685cee11d46382c75e93a2941b388c70e85351419339e325823d0c8a08fc66ec03118f3136c2cd427d862a31e413e89f298f30134a8c427d850e2cac4b5827d0a6a31b67118b9386423a9a13ec287165625ac11e823f04fa310426d80310066012c5068155064215d48838ea6941b388c7138e0f12531bd449449658c9609a43a684690c8a118c175870f05b60b741c889650b3527ce71083211ff525ae4b58e1c92cb118c23392b10aa2031c466c1f512c9001e2ba80068e9b09a473f846908ba118c11f823b119a0d3c3a68b9313e60e345068140947f154439b4a0d8286283450cca3f1c2528365a48a0c93e71d344f98a189883192c322863f0c92387c19092ac97271d3473f89f3143239ec1b28e9294331664744474d88d2233474582691cfe03b4231838b14321d346fb8b93174a30149d18857115e310494e95209883013c67391be980b390c1b18eba974b3a741b18e3497271cf4589c7090ecd1d3623184690716192c322874d0d721afc3b385a094533a749328ea68e9b3a2c73f8a1902aa118c234838b13e61174466834f04d203b411e823f165628a43a6803116262d241908ea30a6a3a9a5a4cb0b015a32c2589c64b0c8a2c4a595c23d047e136402780309453) (q (ReplayFast.packedGroup 6 0x1b3450d8e5b1d4a4fa476a48e79d1e08e411f8ec900ce239c4778097102610e48a2890312a2042488b91c292a33a3c18a834d10b23a7a477c239047e23ba473c067047208fc0a188e70066040a473c143047208fc08181430df208e402989511d3d000e45488e700052546083831519cd239e0a1823911ce019c37c8951232a041c0198053062a3aac673c8592266140a4a8c6f9047225448ca81070066015402983151d461b3c8a749518df2019c8d7926091cf08e4779919519ce041c01980531dba0c54752926122922162001c8a90472239c14389510006286c77986f51c92498436688fd1206446c21c84eb012e026c2e78063041a39bc76a821b23da396a724ce8f047a08fc76e84d900aa00c4712805f2731390e18a81089c5b08e411f8c6d020604240b188ad869a3fea001c2871d1e08f411f80010066000c01d8039006e388c71292ef18da01fc01884d92a5a39641a694ef115a3b9a712c64b0472191431f8649047e27cc9564e23847208fc4f98eaa98db08e411f89f31c6925464548e8f047208fc63688ef8066388a473c8a91d1e08e411f88e70df623bc764895122d2388e01c8e9f13e70d3408448ef91de239a4a8c03322d123be74986fb00ca45ba473c8a901163a3c75b939b1d3a239617e8dea915b1b2c8d848a99d1e02b4076805f115222b403f807d11ca239c47789511c2e3adc73480350df2025c408911f24cd254605688ad00fe239474788a911ce23bc03e805f01da1bec4a880351c2245e470d49518df602b402f80ed012e204486892a312a20d948b48ec892a31bec07691691de523be056805f01da3b347118ebb1e0600d473248e792a2239c2978eee91cf14c447748e5915a164405688ad00fe22a407689f311ca3bbc7118ebb006a4812472c8a9115a27cc7128e8f015a01f403f80ed11ca1be48b4803511ce38a638891be91cb22a4056805f01da2392712c0ad00fe04a4076808b05fa2c224f9c9f31dee14c477648e79c46384470b8e2b0a62239a472ceef1c3e3bb401a8543273d22b645480ad00be00940768e8f11ca1ba44568eef1d9238fc70f80cd11de49bc40890d11046499475b811d06b60d9c779873d23ce45ea477c51d0a7a451c76e48ad815a017c07688ef0a621be49cb86f90a6238348c588ac91df02b402f80ed1d9a388c72180350a5e025c40890d111de39cc0418ebb18831c1c47c48ef9d1e3b347218e23015a14bca8e8f0301da22a404581d101121c54477896b86b646fa477c52f00be00d404b881110464a22472c8a9015a017c0768e8f2a82254404b8813228a23947778ec91882216475248e592d603b4aa08e8f1152254450d80ad01160be4167808301da017caa08e8f1152254404b8811223e204c8a280231d9a3a9c7118e431ce64fcc9f0951d11ca3b8436c8f031e0e23bc7824951a2fa25442978eef1c3e14f476e95312a6d388671a92191d5531b64a88ec91d9a3b4437a916892d703b40458173161122a607680ad0116021c04088a905f225ac0bb8b0892d7022c056808711520be4231808108d20e2c02f80151d1e163470a896b1d763a747598e1718da3ad270ac547252925ae056805f12d63b447818eab1c4e3b94636c53d27b525aeaa0917d015a017c0768e2110c610e404b8e1506de32c4712896b0a7a31b2712cecd0a7a3b1a710c70123be0afc1b78e38915302b4043808b05fa22a270ecebb1d7e498475a4e198a8e451a70ace430a7a38f208dce411ce2388475c88ad006a03341b1811a915b49bc70948a9815a0204076808b115a3b3470a8ecb1152150c70e4e159c3202b40408e39010e3acc02f8e1526be16347684e158a3a14f48a38ec6915b02b4040808701da022c4568c051bee385470ec0810a1a16340bb8b009c2b37dc2a1858d1c1f3ae41b18e40915b118c056808108d2021c1c580ed011622b2705ce4d1d65381e286855c9bd7014c6f54e058a9a1682701c5d907da2eca700c0571a15003e00781e29bff1b9c26c8545050e192c11e86450c7e192411f8059165600c495680830df2399c10b85fb24ce22e489d915109f537e602881749beb07d41144df38e1e4a9a6f6c223017d37ae374834d056537a60af81650159360e36e87589a531e542074d0b868a529212fd17324d5097612e825f24fd046e08d8810857b0d8c10a841727d645dc15e4cfd8dc60bbc39b4ce780aa465265cc46908ba08e411f8103020e014c1a84cb78a4a140a65ac239047e04225c9c05102012d260b6804901852cae11e823f050e021c0184b038db6011c8ba8ac895b71c0453ec53523e528ce03d804f1656152c35884f694330dbc38091d0823709fc41190d1057e0af408d86a303b21fda506c5430df64e624ffc363164127f6339826693e714ac8574969aa7a3aa476f4959a18a12ea4a8cecd0a623b224a7c08726b1252644d84b6928f150c3679390913f21ac44f48a98c9619142d0474da746131675e83a084fb0d9492791de84d314bc49140ed815a39fc709814702a238cc03a8df0815b03b473f826904fa1fe43a680ad0a3a15642a784c511520b8c7098e871d1a3a2473d81470d9a547c71985911d2522a6262826904fa02b42ac851d1cfe384c45481470b2238ca262c0ed04d209f43fc874d015a02ec05a8e7f08d208f422e823f098a00c4142834f14322532262c27d04d2) (ReplayFast.packedGroup 6 0x2c0c18a81068ae3005405680551d6a3adc29280331d7e15c437f93a51c6d1bde1188015015a01540018e8f05720194a9986f70e0a15c46fb872b102243448ef82bf0e0e3bca395c015015a01440198097013208744d747058e7a54fa37bc015015a015411895330572014c74780030dba022c37b855d0e121fea37bc2b9006600542b886f71c7e47a472346f780ca052c04b881121a2447c8ef91891de515c62348463071a02b411f823b2a46058c0a04231802a02b4001808b1d1e08c415c86f700ca1c34029805100aa00cc00d801d1d1e1b742b887050e56394472e8157012e2c0c408831521a2477c9238e608e5701542b8806524d6204c408911b21a2477c9e080531d1e1a6436d82bf12d63aaa382c57100ca3a3c72c8ea31dbe3c240ab926b1c124ef44088ee51dce434439e86c50ee23ba438288f90b3238f2118c003002a02b4029805100aa11a422e864508c618fc2338649046239ec395854d22be449c88e87b5080e183c2f581f5115224647518ed32a1a28da48cc21d22851cae1188015015a014c02880551232055c39549198006005405680530462015401988a9043a026c40988172236451482689191da64e247504919802a02b402a805100a61cac324863f0bd600cc48c8ea30bae4b2475687c108ba1914231863f098e1a3475884b50d0a371248cc3e911ca4dcc77387c1275e3baa473c6db27d1239636d9346915b22b455e819b15a922b60d1819d156522a600a80ad00a2393a395cedf1cba3fec9988ed68def1c3400a80ad00a613862a684e0846314ec11844e185ea4a9a118c015015a014402a8e591d6a3c2400a80ad00a6015475180511cb200cc23484630ae2163c8938ed31c7a44741f493eb08264eb2001c0030a8a3a32001ce8d1152022c7478239047e000c26d86f7046200cc01d80391656239408488e7115908c637b800311521384118895109b613f459580552a2a3b7a118c8a90006138426d8231165601540288053143508c645480030dee13841188e8f047a08fc395915311ce3fec77d8ecb1d721b3c4b4472b9d6a24a40328ec71c7a052c395809691cf1b9c9c5472b9d8e37dc63642319d1e03741188239047e005402f8087010204248ca8919069a050c70a8ea3012e3ad49e38e3c89c31bdc00188a91d1e08e411f84e111ce1cac00a805f010224642c691950212050c18a834d012e2c0c74f8ba518d9246676589191d711cae47386f700061cac4a8c58d1d7201944a8858d0b322466720814b2a362462395c8e70d9a138437b800309b622a43958eb300ca37bc02893d31ca937be11e8239047e4654018810902860a1418a8b031d3d1cae4948df70e5601846368ce78296025a636c8110872434448192a31c391cae71b872b12d301944974929811604342af872b0286058c37a8eb900ca25a2473c6f70006136c4548b2b00a2239c73f814b125239742c78e2e925331b40a589290e5531b62cc858d1d962e3e0a58e40941b4da471a49af9caa052c71748e79152000c26d8b2b00a6014436686f7135e239c72e92610b1a3982473c00309b62cac454805100a61b344d786f7011608e46f78813228a239c2cc858d1ff6216418a93b292a3163476548e789b62cac029808b08d2118c473839105fe253a473c10d24c21cae32586450c7e1924767914a8def000c454872b11ce01540288053141a254437b859914361b3439489af91fa240c88d9145087213ac04d8b8f18da26ba50dcea31cb21b3c77286f50e4a23f48a2900d1da51bde02a895100a6014426d8e8f19ce3a8c72c8e3d0d9e018404b88130872451448182990e4a0fbc37b86f51dce3ba450d8ee499cf01544a8805300a2169c26d808b1d1e08e4673817b020e0c546ff881308724514481885924c24a8472886f714534b245144dff812e01847194ce7847622c488d881b11fa025c04d92a100c2018c10686f71c62392c217883298db067414c4a299d563abc7568a1b8e7a1dc4372917a92a308e40a18157029a3b1c71c85991da21bd495088fd228a25440834a0d91ce00540018a0d0286055c0a6855f1c71283645488e700a21cac50680970136019410e8e52941b22a4473805300a2015400d872b000610e44818a1b145201945064a298872240c409911b09b63a3c75a8e1d1ca61cf438992c925423b0437b86e51d861dc43624a1b9d464bfc74e48e78006136c595872b115208e411f8109232a0c540a188e710b2215c21c809711df019473d48e7a32a050c747823f047204241a6831509b62cac74f8e9d00ca09f404b8eab1022434448c88e68e57000c26d88a91d1e08e411f8001006600e44778b2b02ae042418a834d1d3a09f4711872b11cf166463648e591ca3a8a001c8a901163a3c00188e7143600cc01d8039006e389451485a7047208fc084834d1d46158c9414a299d1e08e411f8e2d02120d347518e510dce13ec2f38dff1d5a28a48b6891a943708e411f8ce71436050c0814a1b9c9a339c50d8e8f047208fc776919502c6042471f8315069a0184752809710a22162726cce702ae393440995269c9b055c747864b0472191431f8649047e45140848315069a216450d92ac99cf339c0298015062a03ec726914510b239e2726ce49116a49b47444e49847e08ec033806500c23adc71f83870281339e029805100aa08e408381432a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x24ae029834d056d24a637291b692330b7c13a48a980721b3c5e947fb80a2093490491fc8ed3061c9d846f780ca4a8a325c54f1691191688d914511650c4e02c83128abf15449634463808e1b6c27542d98e1e0bac39b42c180ee0614111820682370fbc14c40ada4f60afa054c4170581000e0018df1015202b403a8de8815b3a3c054811b015a01e4050807700f6050c16c87f90abd0b6632286490c1a118c234838b0a3a3a3c325928305b23bb437b8e710bf6330a16cc05f0a3a3a3c293853f1c7e387c75b8eef019a22a450c8ef2815b14743fd80ad05b24a0c74585331d0d192e3258eed0a663b72325c5210a4e3b7a2afce870a423a2208dc0a90ff6192c11e8645047e046c05682d90abe259473f8e3308c60a1ca7c8a3106c639ea2afc7fb0c9608f4322823f01762594231828729f227d473d8e3306c639fa08dc4690c8a118c324823b00f6028c03c80770142027c1c5860d1982317c3b440a98ff602a48ca80ac8153046c3fd86450c9201ec03c80a9014e01d403b860d0abe118c234838b04762be455b8ae5160a07543b4c92b1cd5046e74784690c8a118c3248919015a03b403d807900ea01dc1c5860d023624a44af8ecd1d9239ac3b485fb1699257e48c80ad01da118c03c846900ea0e2c494811b00f6191432480770c1a3a3c11d8c050ed224ac58080a5263d24ae73483631c611da63b487f90a7e1bda494c07b0c8a192403b860d163e2be459280a50c422aea08dc919015a01ec74788a900f6046a395c6db0e5524663fd919491df0bdc06147fb802a0124056472b808e1caa382c07312551bde7078eca85b305b48ca4231808e1b6c564411b8c96191403a85a480073a3c001823102360b64a9985711729157e8ca80ec85b308c40018e8f0c9611a4322846309b62cac16c80ad01020e2c49485a109b608c45958e8f0006046c2b8855f0a763ad22afc0031cfe046c26d823116560b6407680ad01023a3c2318469071624a42b889690a763b94a868e0888cf02042af42d98236147474784db04622cac001870d0dba022c11c823f0e6e04241a682f4823739fc118800308d2118c08d82d909b62cac2a6858f071616346fb8d5a8237046c16cc2d91d11046e08d8e7f0462000c74784db1656487423387fb0abe050c4778e8709b62cac11f823d00620a1437b803b012e204486891df0b321c1237bc6f71d691fee26d823116561fec03280611c6d1fee23184db04622cac234838b1cfe246411f823d08ce00c408d80031d1e48743fd8e3d1d6a0d8c4af8a308ff708c426d8b2b00063a3c142846308d20e2c3868e7f0dba022c11c823f02120c543fd8b03174a257e39a89f48def08e411f86f71d39119e08d80031d1e487426d8231165639fc234823908c608fc02f8081071624a44f9846692531c348df44679232119c382c239047e3aac77286f79c862c0a233c239047e390c13e8e9d16063ad208dc11b1cfe0b6405680ed00be3a3c0018e1f006a025c40890d125c601fc75b91df1de61cf438486f6823708c473f82d9015a03b408d805f004a3a3c00186dd011611a42318b2b010a02049ad838b02ee34f404b881308ce385c7088e0d057a386a233c46708c610c411d87051d6a39a471b84d10aea03344af8af127922cda382c96b0e0a39b44948e3092d73b4c71d89298aea27fa382c46308ce105c15e84311c7a15d459b411b80be00947768b2b010a020408d42d985b225ac69e95412742000c4b582d9006a019c0768e1b0442026c408911f23d638ac385881722764344747823112d202b427e8e7f0b9e18ac2fd8e1100fa020c382892892d70b6401c8e791d1e08c411c823f13e525a601c803b047208fc2b88d3d13e63a8a4a8c2e51bd524660ab8b8e85b308c416c919500ce050c04b8813228a3a3c8b48699196a0c541a68ac91cf10b66747800305b202b401186dd0e12009439e86c508ce192443b80230e12009439e845d0c7e1efc0e742d980ce03b404b8817209a204488f90d1015a39fc1188e8f00061b74234846312320e44494870f010645a434c86ff1c4e39d49f08e2105ca4ed416c83dd1db2104c10a8444923303b4056807f123124a627e8e0b1bee4f8a48cd20522d21bfc75f48a98dba11a4231873d0e121cdc3b386f70b220b1c1c546f78c96191437b87668e5713a48868ac88e0b192c32291bf0def04f42ce45718aa64a52118ce7f002a02b4029805100aa00cc11885710dee1c1439580671152246410d892901321dc4408911f1c4124a67728e3d02964d5248cc015015a01440198e61135e47da454ced91c76206637f93a48ee3239410d881910ad1cae76e8e5b1d4a38fc76a86db02964fa2382c239002a02b402a8051046215c437b8705020e0c5402980331c9e39e49b48e868e0b192c32281630b351bde00a80ad00aa54ca2b8c231002a02b402a95331d1e000c2b8870f002a02b48df838704621b7404e80fb1c920c54029805100aa00cc3958813228a1bdc72c8ea3277e3b4a37bce8f000615c43878015015a46fc1c38231003a1b7404e80fb1c920c543ad805300a2015401986f7029628344d746f78dee2c0c75246f79d1e025c8b488130d321c0c88d914515923a8c5148e508ae31bdc1188015015a014c02a8e8f000611a411c84631d6a3a7475b80670a4a15c43848705237e3ae41c5813102ae) (q (ReplayFast.packedGroup 6 0x42e085839702863bec67b8e75155a2ac418487570eaa43a43ca910d1ca2465c22f83d30ea22e92085c485092a1e5408587e90fb6315c6f0863908e225a441b8839218624cc44d84b71ac232bc3398ecd13fa09946b7810d061233a46d8841b19ee1f9c72883a70eb6117c1c84d6195622ab48868cf71ca2283622f83d10ea7452c864410b8f2a4434242814302160c243a9829d1ca20e9c22f83d3141a0d3c3ab87550206465c01594ed0ea345ec1c5410b8f2a44343a9829d1ca21034145845f079e0f440c881bb1d92125425e88991136430c41c8d611bb23b343a8810b17e51d4e3a98ec988e2315a3a9c495097a226c41c8ec88ea31964123469b8ea61a6c3a84da7986211c46d351fda3fa315a91dc67b1c3d48ce3cd81bb081948863d1875b0fcd3a862408ea1080d487e16380a5072a491c17d521d8e8e0cca90dc31123fd3b8e771860c9d07227ca634e7f8a121572674c48521c618fc74d8e830fba12d473f8349074e384c5fc80e519d1485e7848968a427038c7ae52118546101a904c28d08113a764348839090a3af469d8c5723f6038c8f687a103763a728fec4711b623784247927512d147ee69d8c6d1bc947b633191ec9d3b1f7c20687471d3947d60db8406a3e712dc65a8471181947b62388dd912d231b469851d988e225a28e8c07500fa089a8e0c7350f9546ee187846a9d6f3adc49f51b58a12167a8d8c9270c2146be0f985110c212e9622f8465174946ae6f7918ba18209928c2cdef280209928bec839073e45d28bcc28d081945d644d84bca2df0a2c7745139a95644e44fe49cd83de24aa085c495097a22644998c31139a3304629914b021545b6186846aa2d71204155879908113b363398ecca2cf07ac949515180ea030a77fceff1add453e15587990819202e4058848a29704ec8dd5143a18a0992898c5c12391449e24e8266a22f04f493450e1847a0f4487041398e621e643e34133827204ca886c2a9036e1032883c2f700f20bfa75ac115093a3ad286bd4c7215f21ac41e4da7986225a46d34d61983a25a46b04f938552465a7c2d1a9002a4692786c08305b53c2e0d681bd00613c2687584bc9e0f07b44954f05a18a12f2781d0c504cd3bfe08a8cae9dfb1cd49994efb873a35ba77bc40b081249342354ef588ca116c2348ee09de7119422d8408826704cc0184eef835200c268dc3d30ef9288e204840b00ae0aca510ca2114461b125cdcd1b08822e6a776cdb108822f9a775caad15621b12774c3d100613b9e24090e121e20f4c3624ee5a186099a65dc39f19753b8e323859a9dc343c4974846a96df2dbc68a8bf29dbf124c2478c8e9dbb0e741cf8d029db7014c9994ed389223b4a76cc07f05b93b5e12b84c100a2469276acf931eba407c0a48f889da7123c6a54ed182a63d72767c3d308d53b3608a82669bb3313c4b48dd89d973a84207490b9216214a63cc4dd18f13b26674896917f13b1e4ac8d149d87015427d4cc5873a3312760c07905ad3afe1df902a9d7b0e7c69d4ebb85520d4a73ac481072e0e7467b8d6f053a39d26ffc6651bfd3ae62e185e89d6f228c25d4eb58ce2099a759c83912d13abe255846a9d5b07441144eab80a64c6a0e0c48303813aa60ee867104c93a9e0dd85ee9d4b1b1474982d308653a8e1e78e509d4311941ab4e9f86a60d5c18483c09d3b0a341984e938f5e1ecc3624e8d878a102a744c7b10d893a1e14e82fe9cf719ec2d04e7586120d42739c5090c21077e03781de9ce312747c24e6f80864ef216cc55905b10af603282bc9a5f01946974e458a5e3912736c53927a539ae02393289cd301b49244e678df24d42732c2e526b9398629a92a48a47148c9674df18f3637c272fc6eb09e5397637a91e482371b6408d478b873a1e2a1acc03906b132de0338cb69cb71724a654e5988fe52ca483c147120d395e339942e9cab1224a2a4e5388ea50aa005c03500153946240944e9c9b151497e4e4b80864efa724c6e126e1391e01f92a89c87011c9934e41808a4cb271fc06b23e938f623b8e109bdf19cc6f74cc18936330250dc4851435192e03d864a9c77011c9ba4df385d237ca71cc07327c538de38692109c6b14ec8fd4e33808a4b22718c077236938be243940a838319940e04e2d894e487a715c6ff06ce1cec3b04c0588fa0952495c67f18091da6374892a87ff0ffc3b443138dd60c4a595c4db1655389e02d931c9c4b199ca6b4e2385e24fc2710c557258d387e04391849c3b016c8e04e178942430c4998e169c37129ca724e178ce637bc13287a303a2183a708c65b2a05383e32d92752a05383632d84bb21d6540a705d14725060d3a704c25729ea04126ffc4c104ae03448924df7837e09626f8c3cf235537be25087e29bd3121469ec1bb0f42102a661c2c5237133063379420996b11bc1cf84b698db1964a6d4c5f8ce6430c499826508361f8a4b4c65b12d13016256813f04f12e961e889fe972b03f4a534b8f83fe4afa5a6c48304a92cde33881d504c92c960978174963f04341334b058cfe2c0609790c8957b1f3c3f14a3789524ff2518c5830d0d28a60f684ab0861286e3ca87d8943311fc25394b2941b119422c829d06a127fe1c6839101a250fa4f9c481284e10224d7c481053a509ca27496b80fe468a4b4c0e50491259603c82e70185257e02682ed1a15) (ReplayFast.packedGroup 6 0x128413253e9890a1e8433187dea7c7128462f4965809225929ecc4a113f945e68bc804d080d4d7e086935ea7a7050c0838bab1ebd4f2662f8898a78f12ec8628ec8a6bf4d7c1ca53b5891e12da9cdc5091ac319ec6b04ebd9d7a373265dccbb19b14d063ad810d071d4cb6a56838e9d6f3adc3f25211861e52a2904c289050e0e328bcc40727660aca77bc7a90fcd3a0e3b187650d8939f63ad94aa9acf07ec0fb80309a633034041838a8843126c3398def08420992681c05100a6103263ec465061e04040289210981b4d041c84bab975630340728d3098933a0c6ac4bab81c63122436c5c90c99034e0e193c71dba31f4436866727361fa424181430f2a1f7c1df8bab299e070488990191cfa03740698d03093e2e6c1818dcd08de3564904889a97372e6c6924d03879e12ac77b4bab90da120c33387950fbe1d1c0a193c703864e6c1df8edd18fa1fa411c8d031aaa042c24a846f1ab22eac44d88691ace4cb46a54d67879e45e23a9c67f21ca1d4a63ec14310da4f1c88980dd03863b749cd87e9090631f424f93b506060efc6e6879508de356444d8e7d2411356623784bc98fb21b49e381c31dba4e6c3f48d0318fa35542508673021611bc25e8bab1132070486189331ace27f459b82650fc652ac0868d6b03a21e8c3ad92770a12189c6ac53c78fe24e6a9dfc2b9086147ee25591faa77b42ec66050dda766437420344c389863e228c2c6730942430c4999184a767101c376840aa75b1e8c30a53a5895610ca8bcc4ab22f1283633f8a0c837b120c0de840d00a60942922c4ab24893abe1e78eaea41321a490488009dbb3b749d98d54a73721b49cbc7951c494cce0c894baa2f31024235828d06020cba44bc84b08a9223e20486e9144521b64478c568c6b0ccc9e2886d0c6a225c2c0488f890a1e540e18233274a4eb499987e927664ed423b80e3060645e49cd83c5277a1f7c3a3833310d64e5c248888ea77b0c0c23b82330c9e42e49cb53b5838634ea9d9c39d073634929d7c1071eb94eb69d28d550286070c68180e31dba041c1df8f5ca74b1fc4999c1c31ade12143ca8f910fb21d1c69d847701c60e6c1819333215f42bc199539f80fa08028bcc477106e219c121917906594e6e23b840908160a340c8939aa73b0c0c1965209878a4824196539b9dce090a8bcc19122f14e6633e8278a72f0f141e7888d092e367a6dbcdb717994e462b98e3aa6fb0bec39a8dd4a6ef19f40ff8278a6eb19fc7c0533388ee31b46ec5107873634ea773d0af06592e9624f90c31d99070e240933319ee070c33387950fbe1d543ab8e5115620f4422f828b06120e9c9938481053a0d3c11c9107174a1c2477353338902070c3ca8cf7053a4c6ca698e51079e4ccc6e6510781ee0d248838030a6673bec6d88be726b64cb62209018a253395481541c398ae4ddc3ab879519ee050c9be933309020c2414e83a7069e39440e1845f07a6465c081932d22514cce9be8cf7074e1204184829d069e1e549999374a71309dc6575375853a394420683d126e94df69c48f910fd24df477d84710f2a33dc72883cf1da612f49c7c89b10724e2e4b48de0a7134df49bb8efb08e21d543ab8795266633dc5ed883911360a74728840d05160f4c1e783d1263e071c3628ed300961cbc25e82fb0fd21c643e1537da63637329bbc795266633dc24087df0cc60a742408e51081a3bcc1e8835726eb01440e35371a1d612ea9b7c5bb20c14da618483a706a14d3e32c934e97b711c45ed86591bb14d7e49385a4a6bb07ac9554bdb88e23764123896903362f6a9adc66722260d243ef535980ee44b23a8c75119b14d4632c8471269f066c12342d585aa0e529a3d0e30c7e000c3a387950fbd4d063b282dd07154cce98d810b1b994cbe0f89482998b331466c532d871600ac8db532989f64e8402a834ea64f1204154921ea63f007401781c6a63b129c264479f89021e7c3ab87d8a6371fc4a2984810992117c240879514360d1420451ab8f4607448d5531381ca0912702ce050b494bf632192fb81ee036a97bd14b2555346e2e387ad0f1a346a8c5c4a10ce6462ca5550c189424302977c27500fa4322974c481037a03fc12852db9266330296bd0071f120dbc81252cf809202fa964d14b04e14b1e31c863d0b494b1603b8200a57f142495cc67b0b354ace02480c09dc719ec77152ad926e3302954c83300ee02fa952c671094233040ee918aa54707b451484350e320b6c03f8270a543120415481bd080d4a4e39a82faa5131f0417d4db7812236da93fc077040d49a63d187e6a3b7020c8ed525580fa035a860c309071643dc086875b218227f2927c2ab13e5493603c82dca49301e497b50c1a18252aa922c1fb28c5487e07f834ea3f71ed40ff84349d9319cc68a4d61a50e1832674d4b9223a0b5c041861099ab123c22084ba8ea32e242208cd48217533c0858ebd02161d442428495028635840838ce90fd239d47c88a1b1a762ab45588c570f2a18f43a380e323f620f4435833306620c04146840d081206a40db845f222e036c018921f19ed33a63a88ce89d3b08b417390089ac31d4424a8d610cc63a7444d84bd0fd2286c69d8c571ade1d1c07190d723f535866b08e75890a1fa4a444d618ea21254674c4bd1d3a226a653c7a31bdd31d663a8c6d194d1d46238846f1819))) (q (ReplayFast.packedGroup 6 0x235c502846507aa0bac172914b045601441a742cb89660e5c1658c619b9a034c6ca87e9093e11b425e889b10724e2c62b42cb82220e5c2598489100e37345ef81ed05962fe60698d9508da315c6f08de51bce08cc32d80e512d2068c41b883d107620b44698bf88597235c50282cb22c52fe60f684ab0cde16fc46e8271021a056c2d5856d1baa17743bf91c097bf12cc06981c91b2a315ca658de503463ec25bdc44326e2394a5b7c285050e0bda502c7b50f91280e77d8dcc922f532c6ca44b3896633da403c6632935070e0d181c28c63012408144b382220ecc25390f48877075ca2a43e387aa10d2088c1111a75090e990889882233b7406994b909661fa40888bf9184e30f4239839f221e2fcc24984bd1132430c4998bf3092619cc6f793d9295609943d1810d0eb6074421d8c31087a2dbc2118e9d2031044625987e929723b74069847701c62dec5028ccd140632ec66c910f18c2124c25e88991136430c41c83e329b6090c18383050c6206540cf82670222201c48b893306b637bca5586fd0ec12dee25994b917be443c63680e308ee1fa41cf8edf097a226c41c82430322536c31891ed113224cc86180d316f637146438e1120313716756826498db367c3f48c99254a372423b80e309324f4c62f883718da536c1218dc50c9e064463ac793218d2f7e8878edd096652e45ef8ebd09520b1407184770fd2369c9428f7318ea124c25e889911360f8c1808bc098eb3af407184770fd2125425e8899113624cc41c94db048631d4318819107da1e4c70890269ee7038c6d394d7250938463f48c7529021e4c3d1822f05e61f1a6d3c0d31b292f7ea5c910f1dba12cc64c80d31afe3af425482c501c611dc3f4814309422f7c7b98301178220dc63682431b8a06441f683e90f26400470e85ee97bf35fc3f48bdf0322068c6e28793206a17bc1f78e1d1fed2f7e7af84a904863ec441b8051126646148de94ab08ca53b25e0d0c312664f64a55810d29d912ce67b8c572972050c07184b3020e384406983971b2a37345e08bcd887a47f25e0c0d31ae6369c41c889b23e52dee071847701a62f346ca80e308ee47cc44c889b218620e46368243032206645bd8bc117be2e4c3c990c717c52f3664c8d7f1b3e2f347648199108a20e412151f3892a47cc910c43d1b613dce07182331ee512ce07194b90966050c0838e119d7a3d72259c0d31b2a52e40a18edd01c6041c13b93d31ee20e5c25482c508ee373425992f1195e378418086731c2220dc861893327b2099408681d1072a4884a62546385ee518c17e54ed8eb60e52a6bc0e308ee373465784950ce632d444c889b218620e4132947304854a160698143250a532e6e6844317cd4a16942819917cd52e63f88edd08fe441c67b510f84ee3b72883c4a5221d3b7669d91071dba315a883d1071add3b760698d951ade0c0c76e849f07c621147668cae9dbb3b7469d54b38f261f2aa56c7930fad4bc61f1889b01c611dc11984b71ee751747b943e381c60f8a7b9c0e308ee08cc19682429dbb034c6ca8a1918ae35bc0a183bf1dba3dca196c3e907c24bc41964f73893e0c0c071823308e6050c0838f7327165176239945c87c711dc119883910d2200412183e3065910ee162843aa94b1cd417e54a3a94628da643cc87087a323a1f9c31d07e5528e2328cc2a50b3d7c7d88051250952261ea8cc2a90720dc41d888d10fe528aa2ec837107a2234435945ca8c70134a68545d88a60f7c196545589361ea48ce8cc0a89f0c5c22a543f88520e2aa17c3d508d550ae37182b4a643430c9ec51f5a4064f628ddd0c3126646142328baaa2731ed40fa88d7129e1842882c1f521f319ec8ee4ea988ea19640d1824698fb20e444d848f891e12ea5d5c4a122712e4e24c8ea894e717048e5499d9c2e20da224c05b26410a960ee8671084e517413241c3a20a0fd2085c0290036040a069c4850216034c22484a9079e08e490090f1299e07040e182c508661e5420482a50f6a3a4c552899d0c362a720e1c1c30216199c22483cf0f2a500a085c0d3089212a41e784850386050c5c9810b19ee330c16284330f2a102c2048285054a0a8c7c5866314e62eac7094a73895248047498a7189be13642f449fd890a5222085c1430386034c2428449079e12a45c98cf721f2330c8fa810b03e2079c5398a7113fa00c470991ba972750ac0808c7d047e2e4aa15c05300a2101a224c0d304ee1122692c7a3084d27f669280e3187911260e189fd222611245d58f5f1dda50ac6e653c9829a3c925cdcec917cd27f66d88449285650bc3ca8e250fd2070c75e8143297606b4a0082011b9a27f47e68caf03a62f9a4fecedf173611046ac93c916f51e1e2528781890a52ca224d43f2856042c64c8d9f0386042c69294cf187a038c106848507ba050c3ca8f6d1ebe3af47ae83c30892222448e878118da27f441b47818f0e1a743c049fd8ce61264861893318be09944fe87e90836077408687db23821f9c6e4863d0b761d6c73d543fa99e50be0a181c3020d50ae0698fa1894a39625c9d1bb17253dde7bb8f3f028a3e82197c46f065d509e33f90e4a8431694a07c5090b75502e39f85a4a807121444787dea1bb102c02b840897272e4c86e5401803e00540824c7d98fa040411f846aa3eb0a8c8fa53fd8936317c41b53f18ce6) (q (ReplayFast.packedGroup 6 0x44ba8bdd09b273d458e14f921ea21f19942f5477981fe06c4128442b88561de287bcf5d1e4a05147c450f5a67e0ad437487d8a19b013405f509b804e00840a04d8d833636327bcc5990b22156a7b9c7570f221f623bcc18b0ef20f6a152c49905493c8e09e838e9e2752ec0d38f7929d13bfe33185e89deb0f1c9e24eed83ce5222196d0cd1981092e119945d065a092a6fbc665090e03fc6fb4ecd893e3b3275ec47b27e928160cc8a049d3b19f48ee4cd9895246ea076c0ed19ed2e6ea5a84c883870f1c0e1491788fe201a1fac46d07e905660868edc81db336406981591dda03b40ac891719b23bd471287890f221dfc2458807292612c406981431b2a36c46f2846d1e263af4184875526523784775872f05923c8c6578b9b05fa02f46ea85bb1dfd2e6e1e38be71736067474e4f238612122c11c84ad08d60ffca5d4f1381a636541e3846d1c4a1dfc24a8f729deb38943bf83a7092a034c6ca8db11a7611b41e38f13196932ee33d8e1682b3245c0768e250f121e442548239091643c4a4980d31562056479184a9058a32eca318ef5248e0e320accde115621d1c2548239091643c41628397074e34ec3ac80e70e7a0c44900839507aa04347bc8caf27b221144248869105a0cc40ad8159051a16ac045937c9ef353d4099491799b2034c48b8eed01da38943bf891719b23bec24a80d31b2a36c423683c71ee712dc789c89b10fa4ccc1fa4d3f9a7e10f46a54eeda4423652556c5150111245e66c80ed1dda245c71287890f22524c5588aad1ade3c4c791c7551dd63a4c39787c89e27524c3a384951a76378407394c710ce430c7669375195d245e25880d3122d3bb677d814309623bb480c4f018f5a171c3054eff8b56138c84d4ef7a2964d740184db7860611cc4004cd999b236dc6e64eed9caa0efa6dbc0ed0d2e36da76fc5690eb136de2459107294236da76ec67b284239ea74ec84510fa0fd2744c017004e072a6dbc0d31b2a36c41e380d31a7635bc77f8d95195e11cc181849f27b208d444b4da7a97653d40e54cd981da321c6e64cbb8e5e0b3417e82f7009a0ada643c48b26392fe625482c5094219cc66191ab086524d6244893497bf122423541c388ea070c7544a038052008c0a0477d88a60f149df83708d83480c72945cb892e507a165c77b0b920f6a076c0ed19ed04463f4942281db0b2c0888bf919b2034c6ca80ed0b9637349108c57092a11b49c784ba8b97081465743d989424f1a1c3c3d7086508161d382c509524302076c0ed0fd2050c1d3830901a636545588489100e172c08682050d820d3c1ec83868d8312241d3814319750e1e3b1876509120e9c1849369069e1d5c08581030d8a007c3c487db238218e474e929f0f5a1f12102c4890fd2201c2e5810d1562050c1d3830901a608141a7838707b302c4028822e840b0e9c1c782c9050e12240a182a107b21d543b486c51daa1e2410245cb995e315c8fa8bde81db12243f48143074e0c240698d95100e072455880ed146e36c424d85cb0efa005c14f9369069e321c3ab91b70c621e2417f8f230e6a36dc2dd86c08efb0e9c1848a3715621fa406981430efa280c65dc28505423a0c3c487d90ed2081476a4a0385ee0bd46438735003e03023bec7e90ec62ac41848287070a0b1c3be82a122f632ec780846a8efb0e146d8849b1562034c3f4880703920e9c184814326d20d3c3ab91b7232a1e2423587790f861cd417585bb1405172e1d3830902860e3c14382c90b96005c14f9369069e1d543ab86310d8a0bfc3c487350fb616ec31c928c8b970e9c1c782c9050e050c1c382a105ca0f643aa929b0d890f663ec921b25e90e1e1d3838f05920a1c1849369069e1d543ab81030d8a03543c487db0c721684102d1c10b7503b65588143074e0c2409e813701da0e241c38c87050a0a8414f8e83222e3c041ec40ed82861fa409b8ab1074e0c2475b80ed21ee321c22f828505420a7c8cb82050eaa43ba102c0d3100e072488b8da70e5e1b143c485cb0efa063c3d682049b4f369c17e40ed9b62126c3f48807026e034c0e483a702860a1c16480ed232e18c400e829f26d20bfc3aa87570e6a1b142dd878914073c8c6db86c194063bb40ab903081db0e9c18490ef01da0d3c3aa87570d81369e03a81430182034c40381c9222e369c102818d0cf61424305929b1d111b06142838308d61b0465d4eb7874e0b1425490f6979b125475b41d789362f343d481d7233922761e3889c9b8b37140aa81571e253a7606a8c609c230bdc6ecd1ef05e937167bc81511e9d227621e889c9b4f3e9c1148be699b309dc16543d987b211aa360c6c1005e0f6a65dc2c905ca1b143c48cba999b009c0814cbb8ef21f0a643c34f0c620bd2636d0c312662eaa630c5bb0b39313e3ad87e0859733dc62b8da702220b2c6278d6e97f32fe40884c4f88ea122424f8bf9189e0e746578ecd108a430c41c8899097a1fa44038bde989f11d464c8ecd108a20e44b48dbe97f30ecca294bdf88ea3aa46ec4bcd8cde3bda165c2cb19ed12ce2389216859735bc25982cb01a636541ce8bcc97b720e47544bcd979a36c2502c19d189d280e62b80d308e22f6c41c889b122e12da259c4b31b990b2e6b784b30596280c63042cb8222122440382cb096612ac11d90f1140637345ef81ed09562fe4558937723f6) (ReplayFast.packedGroup 6 0x1112385c7bf0e16149c82a470b8f7e1ef419c891d0e1614744448541228e3fea444c55f0f7e1ef419c891d0e1614748a38f38888b105c222888711124344478491da15615042af8f508e1754e43df83390a3a182473184170fae0fac36c855f0e1613e42e7888904321112444c889110e247486891809cc73fbc2a0855f1e41380e78d822b176d1c2e01980591e364fb219cd5470a3a182485395390f7a1efc19c93791cee0864787863f0c920a8c02c804f0456398c2f68e0286731474aa3858b0e16552c00a851b0c06161432686630671552e3eb84f6aa8f3884aa387bf0a5e4152aa4c837048d551e3df8f369f973f2c8fc50a78a3a1f5c38587369e9b3d342978541214d3d367a785271e993c6e110821f1e3554dea9b90a70a6642827e3c3e907d63f1a851d0a31e8e14cc7a750a38a8214ec85155458a4214bc7a355438a42411aa9bc4fd0a4e54daaa0c9f913f610f44fb525f806a497a76dc2ef1db554fe01c8096aa7b085c2fd862aaa77019404b4edb86863b6a928c55924a1461e3839186aa731efc81c487b8af2010443d9222aa6f428c29090a6a13b4274852907b1fd6421410c841707d611128c0c7830d424d0a846d18105310a6e023829aa11742342ea908aaa673c2485b47d78e661b7439887bd0f7e1f5a658ccb129011f5e94687d70cbe3394678862319ed54bea978b510b522d5aa97c5af0b5a373aa58d2f52961131e23c94b5098d54b65ee8b9d01d62dc28aacbe117ce188c5ea4abd8cd62af2276d15509d954ae3da89269e833d04110853b21393d067a38f410a4208647a686091e4141f683e852120f554a63f78e24aa4f1fcc3ed55258cba431aa91d20304c910ee1e3843a8d1f16d43474243848612faa20c3cf288154863ca94b8922f1fc448b551b8caa2b8aa8cc475048d53de03f89b2a41f483c2cf535b89124d6a989c65b2625530e33294c29c8b00e47224f7389123dca4b2c16b12c937c62418df08237010c08d54df88ea53da908c1372421486e3b1921a88d311a4001874708ba0d529c3c0391ff5216e039885a84bb08d412e419789a2065a904c047270d27fe90489fea8a319cca6f529189025142669c1d119a5436e03e92909c1f134486d4bc988ee383a5e2cbc91b6a18945e24bc98c52188c5e44d438936350aa84c4712a11493e36f924eaa2b11dc124551183ea48f2a86ccc11915542e30e8623153154269b882489a9f06a46a755078dd613eaa81c493166d4e2e6a192a51aa5449e08a9126a67f19ec30650f78c824cfa421c8430d0d3c9633688371072430c4758267029e1a1a78ac28b1e493c4687b8f111e2a05447a9520f9cf6146a792c46507a6483a5a5cf2516952c769c58b1d1e2a055c7c74cdfaa06337c30b8ce0aa07188c30e8ceca9df1e64a774ecb9d9613d2a77c2ab0de153b63358632a9af11c431954cb88ee091aa5cc4850fbd32c6658893c957b2af434354b588be115c2045229a4521692a56c46f0c655286013801902095176142945c9f2712041a88f9306a9526e33387dea9131254401518d88f24632285c50b0e393abe11d8eae9c1b11dc7065487838e10325a5cb4b158552161a694d2a9073c2c26054798cd61a1aa31c4710491517614483509abb194c3288dba98bb194c3288d5c962b317458a8ae49e4b18a43118ac691b7409c80c8f2511b6401aa2ac0670a452b065608625168550a63a380029a9f17246a74c03a852300c1ce8bfca8530e7c1cd8c14a843194c3288b529117451c279888b0dd610325a0c6671dad2bfe57f8b4085470a8c02c840ca83f19543298651188d3b2e02d8eca9517194c3288a8a9da32ad43128af2997f3b4465f53d3890645bc2058409050a3c2a9e4c285050e0bea9e3c1bb2165246638c91a112314cde14293c692a719b44078262929b4cdc4a9839912994cde1cf839d1415353e1e89336963b4e2c0a5814f1e5905066a78c1512d22c7200bc017002a0502777c0511ddd4f1e14382f49df33be474753c5890250a29dfc6e709e53b0e3738ec29e23052c0a38f10a71f4e3c9df8f65028a3cb29dfc149029a3c429cfc07b009a030a421c84304c94e3e7c78f5302a63c529c5cf892792407a054c06f01513ba60db81a922953b2e240805500b23b2a768ced11eca05447964ed182aa055c7884cbfa03e3b447924c5983de183258ac39f18b12bfe590839916292bde57b8afe9967120c11c90f11dd211aa658c8c70d0d2bfe65f8aff19652bde6588af698b72b9462e839d18b54df6336849326ef1a1c421826695ff0e6c57f535d8c76063a99fc6470b492be62208afc95ef2bdc57c4cb1873e0e746584b4b8c4a2d2a57bc39915ed2eae49990c306120eac2548baaa667199471742cd816e1cbc16653219d52480c5c9531d825e539a97ac021002a0732978c12f29d1098624e823504c14a7e71e90eb1ab14a3633194ac86e719cc861893310e209943f3837303a25212942c4ab1609488611981a329063aa290fce25290e524a90bc6e50eb147b68f68cf6a3fb448c11751f58a2618528f9c2d30eca0e3a580c67f094e2c028f6d1ed019109868618883111a09841b48424a3df0b14a3c51ed81da0ee45af51bd878e36da8ddc1f105a210da3e1c6dd0dca1f0a8d5c1b504b10b3616682fc8ee300ec3b8519d813221445645195858a478c51b512f8106)))) (q (q (ReplayFast.packedGroup 6 0x455c2ae80b925b209dc26e859d0cf600bc01282031f4e269296cc02f003a136426f931f25b20712538c66514e14316a8190c52a2d4e564d28aa38c4a2a8a9c3c65508e21972988c6550ca2271a92dc8c511d948c632a882a9383195432989c0877b0ef4064520d8f2a1fc4712519d895607b49b64ea78f363a9a875d44b21d543960da90e4a30319fc846510f89b6137c62c50ff879e434a87ec4a70f0143ae3ac9492a1cb136426f910ea1a71e54242840a98b319f462c50ab817208ba854c4d909be198c2f5508d8472199c8725051a1d6091a821c29d08193bfe0868262953b07443d186109503411c2eb8fc2937f16b4343495d8f462186335891c80571a243478a810cee00ac357c661292100ae3478689137e1abc4ae8677003a00ac07281031c264142347c65f0d1d1e0e17882b48d5f19dc35e86b709b613742dc859d211a2182344ca9d0f06410c34486b70d5e3bfc9289230a0a3197c8724a9d953a136c26f9051267d429e25393b8a0a3410c344851d0f0637f433d87b50b761af435b84db005e009426e817102ce2c042d282010ece02dc252949708b630323c1ca7b215214b485390510fd213643c1903ea153136485384db2075429e82887e90a4214e426d87832095414682884db09b2550c82a50898cf219843485051a0861a2426d9051205e1364290902ca0a312d48288effa112136c77f85392095422626c85210a5a40fa828c6b70d5e136492890510a42406a828c4db2039410e82184db0a4214cc824504389b6136481e852720753d2e31c84c09e931bd478d4f438fd629ea54ecdfb15391a26344852f1e913bfe26d84d9207537ee3c98aa489db011c27646899dfe37ec34484db0a4214e47a587bd0f2637f454e4f29875e04c48ca4eff9bf62a9455184e315292a9626c84df1dfd2a76a858aa50c322a726fec4db09be4c426fdc4d91e511a266fe85210a5e13647a18dfb0d1137f67a184db1e9237f43444f4989b2136c29d903a8d131a24a2249cb89be19ac24d868711d224cc66087e313961e8c8e548438cda12644214f45924640da63cc4ad2191218633b8c788d1719dc326468989ba137c344868b0c991e0e28e86b70d5e136c4308f4520aa1cdc3e0800520a2414c817876b0a763cac1788ff907d61e0a7a2c52110c3147435b86af09b61364823903b0e6e1f040029043208a40b43b587030a5e3ca4175900b00e61064939886111c222227a1d08909b613647a48f430a4e3d127a4c5330a423d22844c53b2111429614082831001428e072941aa143136c26c909f8e6a02f42b0509d892a12ea84acaa90c2e2a8a846c1310ecd422626d84d90a8214bc84f44458daa1112843d29d0a6a43fa842c73d0e820e4283ec6a90d661d623c1c6d9008e42343c1507b828a024a7fdc061029a150c04b43ed80c600e410a8098834b176c71983ed03493fc633c86909fa31e84a2044e78aea139a79dc6d31e7517ee3428f9a8bf317e47e885fd20a517e62fd85f91fb13fbe7f78fb30baa3efa7f7c5d90bae410a6fcc6d51bf13fb63678e669c07197c7014feb80b62cac2004f4d8df6055c7a64ded80ee37b27e9c61321fa3f4a7f2c54f02e24e7a7eec06d24d93cee0208f3a8a4701b429148d9843223627d2c4130bea0b027d1c8fb223e32de37c8cb69f3b019c01b821b013121969068e32868f0d1c93242c390ca0b0a7c1c063042a3ce27a8d2cd0135101620287689e9f22ec9364f4d8e4a496ca9d4f4782c246925e9c6c917a53d0601a8153012d3cee2bc84e89e7314f49ca4f21a3c223fa78dc6c90e453c3e3d8860a9d63087c3154e778da217542b984e49cc71c1c71f90d30461380e23f95269bf30c8c5644dc580d60d8c056491d8fd652023c1c5d50dae1e0a444c5f90e061eaa443c2ef1a151d3e384873685631b8c177834505611cee39d832b0e9d02b637d80ac8e17012c6fc4261892611b41e384b704c22262350c465287d1976249866d0c65180e242865f291517ce33c84a704e9162e01d86d309d513b636d84ec888b0c8c8ce42a380ee012c2f940058f7e429c00282a305d6405a151c2a30a3a1efc7a090a70f7e1ef4a9c851d05460014aa290a3088a14ec79b4445a14a42147a390a1011e0ba42c7907b21263e8c01c93eb067321449b940058f7e0a8c82387bf0a3a1484002860920a900163df90a70a76001419c82f11e6d00163df87bd2a72429c15180050a4214ec15c90a921563fc47a8858f082e0bcc9588fa5212e16343da8363071e353219cc7bf2a720a8c29085d5067241f47f683eb08890ce63df87bd2a72429c15180050baa1b5c29d8339008e0fac9b98445109e21547f78f2121a2247c2c782f30f063e0c7f286a11c7d0ce63df87bd2a72429c151800505723f747588ffb1e72105c10c858f0b160bcc9588f9d20f216343da860306c616141c78d470c9a2e8432e80b71db9001628e85a7214654dc17882eb256218242fa83390a66429483d909d1fd6221c20b806f043220c400293ec867314cc84242a3a14e54e43de87bf06721c2c444851d0a4e15046e2891d1c0618241514e0385e20b9479d4dc59e9a0bac84342a38abe150479c937907d60a8c02c8e0291131474855908905d6023c1748f4d1e9e4e1c7fd90950c124de411093731cc6015442b80631b8a4eaa385c3390f7e1c2c83044458432) (q (ReplayFast.packedGroup 6 0x36bc4a090d125922cf408a826306ea0dc40ed875f24e54b261dc8cd6974b1fa45d28b3d2826335a5d2d11301ba1fa4a4987470cce321c64892c91786437c6ba8e59019212941cb8e551a9a34741818ba508e64f0a964c47d259218946d64c878fe2321a2f9c47d0cc24fdc2f984c0a5931fa4403527b8cfe43249778dfea4ef17240fc860e9c5b009c01090e48be717cc8a58e2ca42f038c85794e0a2fb11c4071917d2a2941863f58a9c8b0b142499f402b861251041d5838b21de00ac1a74137861203dc09b94a88aff35342bf8da106120e442568c91029e1fac33986530d0e23a44998def0f46430c85a81d102861a0490b85850bfa36ba2c2d2771dba161483052178cda12c42d686530d02050c3f4868726fa23a408690c3126642d40e894ab1bde485c3ad87a31b5e497619b8edca42f16b433886530fd21a1c47490c31b42124c132893323fb17f46f751b788e2414484e51b38bda544c2f451a5a22653d4333839d092a121c5308db10cd61fac32985ad0c661a1c23688e91aea430ca9087951d9a0d346488a0d0811464686190b4a30309dc6a64e158cce524c7128935242d25ce32f86750d1a4a343c9952512e6513402c8e14924311c44b48da8869714dc529433f867e0d2c23547aba6e61dac42789210f55420620d841721013f7e7f184191fbd45ce05980a7006145be94391cca2cf010427551518d9a01949e88f38943f00ec29b8065143d452e06880510039452629d938c9d4b432422b82568d531acc1e786b50d523a9249ac489126a3dcc3ee87550d89073e38887dd0e7a073a892c06b23bd1e3e3c7892899cf018467347138e7a1c4c362512380c200d483d5117a0be3e640a68f34a21f058c8d250cb80aa3b0c27d86eb0fbd007600e90caa1cf0074a4150e5803a4f4a78ac01d1e29436e00e916e9dd3007477450c5803a47f2659c01d19653bbe00e8eee9e1700747854d67803a359a77bc01d1ded42a600e9166a143007497b4f13803a3c4a741c01d1d05425600e92c8941b00745064fe5803a445a7a8c01d229504ce00e81329dc300747704dff803a37fa4ffc01d13fd3d1e00e91b6925300744944ea5803a3a92749c01d1d253d0e00e94f29e8300748914f25803a449278dc01d27953b9600e94709cd3007486d4dfd803a46423cec01d0f39073e00e81ce8d8b00743624031803a00c26fdc537272133ce37d80650d9e00e467992731bf6026421f930f279d37ee36791b299e71bec677c6cf24f533b61a48f4690e701944398a38970b059c8a84ab1809e152c27b4aa9829a45a2552c05726492a8e041826d085a44aa200c2e108012a2e0ab8f5095030bb47f24783809a1e0a12fc25f278129ee0c2822300961912538c14f0239297e37a91491e35123e21e848e87b311041ec4a539c8e45cc7a04a4585ce4d4a51cc0652a7d02b61b7806b015928b637c93009413051c34449ef87d629224e9c18921ce115c26049c7892611c432a824910723c948ba499b888643124b9c5c10bd11d3628992768e17119422d84068d130c843a644df819a39a226ec01d01f2497226dc01d0e1600c407981c489b3136426d8cef0c3e33b226dc6250c3633ca26ccb851712185c5c3402b803a1ba48db4025821a3b9200ec02b156229ec3f5866b003a136c26c84df11d21a2401286550d0e169c2ae80b912e500960158ab11516007434484df11d200ac5588a7b0fd619ac01284dd0d0e169c4e990e5257e425226fc4db14f600ac558893310c21e8c86184df216a074430885fd1551265e3ca94d289bf137c4f74977873e356226fc4df0476198ca1344dfa142009426e84db0cfe166c2d3801d1f0209dc8878a7b0fd64604988866b14f6125400e84df0d0e08cc23888e911d618cc499883914be3aa485b8191152a25dc86983c5111a0d8451c8cc1145925de5298cc1148900be09694e8803b282400e802b1e862ac200ed0a1132e00744bb86251336271a00ec01d14e24e5200ec795005e00746fd81cb2975266e017801d21522a943d081c4932f0904017801d1bf6071c26c8aa3132e3fbc30b8a810f7637f44cd544186120eac1c84a9d88da510248ed0c3126642d454e891c946312ec3298a30a88b0e5c1c85441888612eaa08c4ad282150fe3da94c4a63f19f44e54a7b941229ea850c02b15612a2e6fd8a8aa13b11c484e4a0980562ac498f868921422822a0dc4a326d94ee680a906f06de3e629d5c0fd069d26fe33589bea63f245c9ca52d9907223aca3c4a998fe2286a52fca991982297a89bcf6b1ffe0cac8334b9b97360322846cc6d226d3ace3f8941298f311f4a3d487b8da621ea54ac7eb29112a1e0e5825893cb126c401472b86461caa4e5c12d18f127062ba85731ed126e624884bc935302e40bd42c3858622f2122c19101ba09124d2c19b26251af625287e928651ade23f84ca89bf272c4dc402580562ac435e86b70ece009426f848b0fd21fac53d84a50991137e3ad86bd0d6e1d9c012827709bd252e3f893f489bf00ac558908d0cf6137ca5589ee89bf27bc49e884b09b2137c2508aa9166e2694a619094804b1af435b876700562ac4344802512961fac7d08a7a929725cc35e86b70ece09dc3ad89c10cd6200c343844b094223ac4a589a91d6627924b9c9730b5a2a52344c689150d009626c86b70d7a1d9c09884db0b6e) (ReplayFast.packedGroup 6 0xe6425b4fe388e24dc49a84fc7a7b24d04a554a4d84ce04340bb4a0f850e0a24256914c938711b42378a0e936b19ac3f24993936a404c4c949b5936a270c5264a638cce094a524ca771fe625ba4c4d453050a54e40028a4914c63f1c8769078929b25345218a59088626227f0ca3d1fbf28941cc8a7688473f8c2118fdf1fc1108e211908120fd3f8e84790811fc548a6499888d06c21f928dcc66d224d456641f9418a29b04b41c545358a6a4d32867c289051611eca2e942908d5408e11d84a72525404e4c281a312e933e633b9414938706644e14203850e008c016828b04064e9410343bb850e0a141dd902b2032401c7fa87c10f7e409c67c90289fe70e7c5124fe9a29a48a27e5c287051649e27cbc0b7266d3ab675693f0854b1ea41524dd9850e006c01182851bb22dba7b6c0c105f13a5639a87c6936b066c0ce89b4996707449f84b7b83ea235a523c7ef28851a3633b85b50d192526400894892fb11d45bd49398c1618343d181d1127125364a6843f087a26324a6c9850882291a203c01b005a0a2c1428409080e1e6c0e34403a0721a1481843bb85160a141dd877f08061214204440394aa0eec811814300360a1401481051eb20fac7af43bb8776050c14382850806128c25482f50776253420184a30952050c143897d086e1ef4659497d9d2a050c00d8023018208342099023080612ac25484570d720a2c142822303ea101c28d897d1eda3d7c7aa8f631eb20fa47e54f6d803600a4082497d8286280c143828520123fcc7c3897d1f593a560a18403094612a41dd873519670efc5b742f5877e0bd24bec3e912f9100e4a683bb2046050c143801b05120a2c0148413086610c44ed81011c2611ac7af82851eb2006c3de93c91ece27dc7aa84030446471a4fbc3e9201a087c8ac49db85160a2411c848b08d52536811814300360a24011828b050a00a47b68e95206a40040808fe921ca276c813894d08d609347df83e9141e0e7c523494d850e404c25584a9140625347cb49db8286006c01490231eda04047f48e9509164c3c878497d93b60454515494d929a0d8c517497b941e25f40cc89ac877727c48118289051625ec70983bb13f6128c23f846a8777408c4bd8f5f1c26050c35c86b10d860a2c258839f1eba0eec2548ee1222612141428f59003600b44fb83eb07d23db497b8f5492f7050c35c86b100361b0c1458029020208e44bd8cb31fd20eec254848b1dc132ce80c839f18f227ea4bdc143003600a408082390d721ac414480230d860a2c1428fe913f60e7c9888ff5237225ec86784a91dc232cc12689f707d23eba4bdc01b0512008c01484ab03da32cc4bd844313ed433e4fa8143219d46e60a18287051610c48dc84ab13ea433e50190cf13a94c4600d802902023fa44fd828705160eec8dc93111bda52ea988c2392622093424189f7088608bc4bd5311895243c27f4c2391fd13cde0a28f3684870454121529388fe43c28aec0bd2525408e8ae8a249d1f0c947fe832120450c9619583251fe939e673c832b1d1d4c3e25483bea2bb52348ae52f78f2607328aec0e3139d3fa6251847d21e13f164f880e313553ea631e8744838710f40e14f3f81620a7c17a4f1f8f424ce278cc2c522b9083e1078f1f1fd2086c7d4420f841e3c6410a8fc4841f08441078f3ea5930e447a3838a803f007c00a8102a34b1ed48ca519b894e11fca57495992b209928c0cea7228e48ca782c65b01ca5422717c49107324a7a624c493073a3c1489345838b062a725d2c1db222523b632985ad0cb915fe09792aa84c712b4096827083b7098c648918103b636842bf839d07322cf407e8d1c8aff51fc6d88da90ca6076c6d0849104c632442bf8b3d01fa03cc68e846f0fd619ac6ac86331132169c2d489331b461f94a5d8e2f025e1d6c2cf457f9b5251fc6d881db1b421faca3f8db10b5a194c0ed8da10922469433594ad1a39098e06e947f1b62076c6d0866d04c615fc59e839d022a449c424882d02b616b46d4457f83b63684a3f8db10fd6076c6d0947f1b6203f468e8da904c60e64a5d86670ca611bc24580f301f2124c06e865d1892169c2d487470ae6368c3ef8e2f233615740b5901a84c7199c2458d4d28fe36c40ed8da101ba15fc3f588ed167a3474a3f8db11b5203cc2608ba50b4e16a46d181311c5e25046d7861f0c2e098c5e14e2fa8fe36c453085090a1a36bc79286171b592e96a3f8db11b52194c07981db1b4211bc260866d09262984343937d0cba2a54479810d072e1d6c451838f19ae0b1c26e90e7034e35d454e8bc291db076c6d08d1d08de51fc6d8866d09260e7c3f584bd1142231c6d485ad0ca61a1a2bfd47f1b6236a43298e2f167a16b433681db1b42124c3f594890d0e4df43ad88e911da23cc861882d114609942bf865d02ba12fc23682151aea437c5e1457f821a0e5c2bf49419ac2167c0e887ed8eb6462a25cc3990971198633a949083b71fc40ed426384aa36b20edccd7190e324423e84c90ce612946a680c907720ecc6438c91167a045468e81db1b6239c46d441db83b611f43308ed71f35076e5d28db10c061fa423e84c90fd203242528d4d0fd2524c5d28db127f235d406e8747072e395468e847306060ccc43390c310e235343f48ba51b62395468e8303072e321c64886730942199c258941d0fda))) (q (ReplayFast.packedGroup 6 0xc6e1e686931119033e18d80cf0fef290456443cd82f210c43d5832910e2042c1dd8397091a115c229844d097a226c41c83cd1f2a0dd41be8a3c879b0a147ff843120e2107408581010d7e1ac400d8029079a107e7b5816f20b61d6408490670cce52ec3ef8313208215cc50f43cd886241c41428fff083a037488983cc883b1b5436c841f20cd0da618d836913e20ebc50543cd819a0a147ff803900d610c4838827b0c12213c42a8857083a247c21c906320f625144e787f726a21f041e483cd0f0a41b2304c2970532419c1f2841f8f9a41b220ec6fb00d6213c42b90d1087249cc937841f083a1474298906f1fae18248274329821610c41dd85fb072e123422b889910920a147ff85fb0d7e1ac44a68a15065225d63ac9066929b042c35f86b105160a14349846f1386444ca5d840902de0c4c3ac8a1d20b641042b99066909312f453b47ab8d7e1ae4143837f20211a4e23784711359146e28d859e82f31a4c22b85fb0862042c0bc8a0f095625344b787ab20320904246845705120a147f0834f01ba21224b7c5fb14ed253608585fb08621eac4e7810b141e17eca258fe120311eae4a687ab0f2a55023d5c28b050a2534204954082f30a1c0bc90070d2617ec218810b0f5625bc4ba8a3d050e12a4098838f0eb625344fc841723152536144828b129925d6144828b13b22754254894d800a3e5c948894c92df05e480c47ab86b605e422b843102161afc35c82870ece4b5c1448285140e001499b815f069d05e6349848d0bf610c40858289051605e47ef8a07289629dc4e78a911f2e4a4432d89a112fa29520bcc5fb0862042c143817913be28bc4fd84a9026229641c7875b2316074c7cb898c82f310c408581792896001450341798d2612342fd843102160a2414587ab12de05e47f08a07136228d47cb92910cb626044be8a2a82f31a4c22b85fb02160a2c14284a902f251743e684092a823e5c4a64179850e04c41c786bf0d62006c142802902121d647ad8f5902f23d4c7b485b70b1a0c9427b8f631cc63d824b7c4570d7e1ac4144828501ba0d3c3ac8e8f000a27c23d5c48d08ae17ec218810b0d7e1ac41438289050a25bc23884bb1132430c49987ab01ba0d3c3ac8fe11d1e3f1c4eb47ab891a10c43d5496f850e26ac4d889a7095204c44db838f0eb6462c0e98f9712e921264e787ab95221dae32d95088d27115c08586931f2e281a349c80707ea10c400d802d05160a140e38fc31a52264a2fdc7f10bf6042a218c10b0fd210c453b85fba826281a218c7e902161afc35c86b10d8610c43498eea886312c452443f582161afc35890ea821725bc080d45f02022b6c080810b14ed076e21e83c707e9042e08585fb13b6123414381db072e0e7451e84ad08622a444f5865326fa4d0440141db8ed627ac2fd89db0862444c06e842303b612a451e41db8bf6444c0ed85fb13b610c42468a910ca6290c42194cf03a626823b5c5fb13b604040a184ad0ed640ac89483be8ed717ec4ed87ab0ed5202e23884930cda4e1c25e81491e0517ee4e7810b02860404405843114ee130e32a84711311042ea2f810a875b194c0adc46f1311040608089db094a28f4a2f90230202276c0858143094a280c35f86b90ece444c06e828713d646e408a88491f0e3e544168365098617ec0ad410b8d7e1ae435886c31dd504060858dd928a60eb40a1801b0052040423f84a521e23f147094dd9894a0ea4867410ba04627ac8118a3d0286280c08a89cf02163d4c0728a9098bf03942114b6f88e254ca521c66d0d0e23cc45188e90c6612fc2368c5f1485164e32385930c152b6e3f48a4901d929862378c4894931fac53b4989892a2622509c47512d127be1458285248126263f594ec92f714248b7495583323d5a405c01b0052040c1448285072e514c5248489069d1eae4ed84a70fd21eac53b839d0cd610c44ed84ab14c21234319868708da23cc52a88a3299e42c44d047ab8ca62a423b5c4ad147913e623688ec886316b45484423a37204544054419850e3eb47de8fb91eaa3edc56d8fb2880f11c432d824687770ed45034203872e12f2011d42928b90016a2986b1050e006c011828b050a00a4101820d1f2e2dbc99b873514920eec1ee923309f2101c87294b5081a088c218841908461efca9c800520f2425c9f390928833006c0148101136e25549098a12880f0a1c14287c10f7a420c83c90912132424c20c86db008e4daa1ddd45304063e5c5b78a490e6a0a1420383bb03221eac3df876a8f5726243e244078f8240aa1ddd45304063e5c5b78a490e6a0a141dd87bf2a72001483c89ef212d0eeea2982031f2e2dbc5249337050e3ebc111843708460eec4aa42039bb2404c00d802d050a00a420381c5040640148158fc312f60c840848f708407404c2038b6f04061eaa3b5cff5204e40a47d786d90ed617641f791830235261641c94de8f57514c4a6802d0036071401182850f8240647f08a0f04023ec47d38ff7206a0fbc4c24203a8a600b400d81c50d7e1ae4143828508262dbc3e087bf1f9610dc7f0876704063ebc81285f520323fd4813902900861bf43d54407a026121420350138036008c01490130f2a4392809d0810cca404c8474325864a3d641918f5ca11f1afc358848b0eb21f7a840c02d1b4d404e01687931b4d39ae1908e6a9fe7) (q (ReplayFast.packedGroup 6 0x216a262d0530a5240dc37d8923262a0a521a3c2231f810c9602785990a9641bc485929520d10a567e082231fb109f614a9053064a3cd413e90450abe41941a38f990b3241bc1b284c50286057c3448f6e898b09f482283251e6a0a54829804f13f50d1e1928f35052a414c13e90450abe41941a3905f0a960d8c9328a09029e217c7b7887925060e841919068868f0c9479a829520a609f4822855f20ca1bec36784c5068e3e6213ec27d09c2417a13ec27d1f320a54829885d04fa3e641928f35052a414c380853309ce3dbc024815f260a41942a88a0c90bb166483744e184fa3e64262c2950b1e414a13ec047052a414c1928f3500f60e5c14682b906c601ac2708f6f009209f40a1814f20be153c2c6906f0e02477c42e885f228a24446fc823120d20c5447786dd25d61d6213ec363115e417c730906504fa27e4262823093f30c541918a0e84fb0a5482983251e6a154403d870d00d60434837920f0ad209f418a83231b0641a2457c3251e6a13847b7804900d60a54829858d02da41bc38091df10ba45141188315020a032c45744e180d61b6c14a905306424fcc0a380cd109e0dd4868857523be27aa192c29520a600e4192904513f214dc82f858f09c23e624fcca0320ca0c9482286db0072019414a905309c23e642c7905f02ae27e450f8b0320de15cc18a8a0fa48e41a2270c14b09c1280e19290450db600e4032829520a614f44978f4d13d7280c837432580ca0a54829832520ca1bec4f591df24ca41bc2cc8f9893d700e442e90d1228a28f49d18df90a3a3dbc37bd28320d10c9601c8065052a414c2a483250dee3e641b18ce7102620448a290d11bf20afc834869925064d247b746f7852a414c2c7859920be27e483743258a820c9482f44e186c60a548298a0f1bf208c483483150dee419492384e120de417c29b89ea8def1bec29e8cef0ded1386045829520a60e5c14682b90e1a1382507c065109e215c868843923be339c83785371407163482f4325852a414c2c78f99270a3dbc1928a018b1a41ba192c70126950a5614a83250a5e3cd2192c295064a148482243259c42280214aca01072e0a345208f35052a417c2ac8a03208a1fe49c2906906a60c946964a0394823cd427e8a0f140640da520c0391486417c5208f6f02a24812521c03902ae4812520c03914024e1482286db25a620444278ce715923e6418a8162940341942968a00947b1b3c9704295852a28048324a39a5aa399a14ad2971f3228e47b7804925a6057c4279209208a155c94190690daa37e4191903700860a547e083eb21aa41ca51cc4e7208a155c995839726f641cc3e089aa9407280c517c70700e629ec42e88b524e63e948c34a0d941a283c03b80c10446280c81b4a0f941e414a515c6110bf23382507cf451fb1283615c807b018240dc5068fd9086e105c59a8a0f20de16342cc905f029e3e62507c39705721d6c1b28a0f1a8a417c2c7838e941f47a482989f91e6a01ec3808143029e05547cc8f6f009227ec822930520ca15440609037141a3f649a1885d228a4822506c22314074cc47e049fb80f60e5c14682b90abe152c47749f982ae27aa4f8c039049e3e640688e99050e01fc0188f2503123b0c822853723ee494c82949eb947245dc5084163a21e058ca7a810693bf0bb4171834d205240548e991251f31276e0b289d59362270e37c88ff251e23ec7e0911f0fee26de9338fd893631b3417682e7206e400c80a80a926624f347ec8fc114f623f24d6c07d010217e24d5d037205241d406484b51b71269e3d783d708692686245949a933700ec0bf80090c8a204c04c498d807614ec92c49818a764f524bac181083608440f1490b8aee1b5414b890b0e7525be11e8ee508d100ae25483ab29f200aa4a6cd67125500ae254830907160b44244802b1dca08f4a17402b891212a4184846922c200aa4a2c7b52209084e23888991136430c41c90b50426091a2c9c6430b25250e236899a8d43117c350491f8a6639da44ec06524bd10ee21f843a879b12a41e648558cda39c2424c66318e91fde0258dec8f5719f493b4785803238b23c1c4851fa11df62948fdc85371b6c14d476d974a30ca3a9c6e30f05182623b922086e7127c1b9424b88ee092a228c4510ef9107e11d8752832f01140cb441d8572334a207d3bf1d950f9624190e6879b0ebc8f7436988da227201fc03f27c10ca636e924e85170a2c50643278b82161218dc793226109ee249897682f348cc7138ea6804712240118289051605e45ef418388ae2c120b4c487275504069ec83672955033e35f86b902f20dfc0858179086241c41dd80cf1e6205ac7b5817120b605a40b28f95019a0a147ff803f0f5601ac20e83291d220e5c080848d08ae09ec145836906361f348368375064e25bc25e888d113618243b683e51072214c42a8857103e247c07787850cb2091c0c88183081e250c4024375807e1fda18dc285226e28920b4c6bf0d620f32067c43120e20a147ff841d021605e41dd87ab0202115c35f86b1003600a420f896f01ba444c08581790f560a147ff83bb019e0da41948e91091a0c6a067c2851ffe00e40bc843120e2107408583bb02021afc3588f9502d2058482d8f6b06ea033c1e6c57712e90dd608581791f2a0584889837d065221c41dd8e91072e17ec2468375145e) (ReplayFast.packedGroup 6 0x2241739015262e40da044c04320063f0402a805b0a9640dc1f48cc90f8e1e64558405b80aa41947e0852d0a7e414c82f87f90b1a41a4837903714be4032021c0372052015483280430a5a14fc8298a8120bd010e021816120a5010e01b902912be41a437782ed1d563dbc021804f05660c5402a90650df21b2439088fd0b461a6a021c577052900de0449053008600dc80186ef00b60154832852d098a1ca408d88fa898b0ad43ca87c68647462480a411b85c64b4c80a4089808600dc0b0900280873cd402a9065006e400c021843912064b448a3404380aa419401b90031f82010c82f8e19228e414c28e806724d5010e2a18157064a026a01bc0371f3201548328fc10086022408d88fd228a0afe806903682373cd483282bf0236414a15fcf3520ca0afc2cc8322857f150c2c7905e823714c45164089a0ca02248a288fd02360afc2819052857f41a48328599057d046e36786e70ff2417c7338ab120a502269d1885926063dba01bc05520ca00dc80186cf0112046c79a854b0aaa414c82f877d23c2399a08dc0890a3a00dc801827d202a01548328fc10086018467393db098a204c21c8f6f20d245144818ec3023641cc3c78323a0de1bd49804089806e400c13e901500aa41947e0804301120d6c1b3906f064641a427084c51e691386924841309c1140e36786f90e45138681b805520ca27dc7e044c580aa419401b90031f82010c6fc8857087215146734323806e400c13e901500aa41947e0804301120d9c837871506b60e5c37384f7002a013c17f82da811328247b79283011241a48298df90646214c8a2887911fa0e840a7905f0b1a0afe7a4906e81131be4367928320d2543c6fc403780aa41947e086ef0112000401e80371ede3cd415f901524ca218c45d816120a61df482f8555244d0afe377805b1d320b8c03c8feb1bd64c8c82990690e2a41bc7159147122a14747a740898dde016c02a90651d32022479a82bf05c601e47f5932320a61c54036906f228e1474936951d116e3dbc4888deb1c5641a215fc0891e6a0154832901524ca218c45d816120a61df414ad05f0aaa451a0b0c6ef1561022602a90651f820c948a3851d0112414c2a38a8b20bd02268a3851d27d6204488f806124d901567e081611f320224814829500aa414a14bc445200501562af8f35006e4de4222805520063dbc19090370442392c42893ea852b02248148fc1052a417c9c285531ede38848a38f35098a400a14ace211f82022481481611f3201b40a782970b4e3cd40bd80370a56481480a903704423e741498ac310261a6411291451d320a5214bc4fd1d3214742ab8f35006e481410e9015012a204c4089145223e140c28086990bf20a560419383206e4d1480142938a562aa2044c1611f321b847e080891e6a157c027855705e6244c829906f09a601b437f8293270a0b640b88f6f202a030c01e80cd04fe01dc7ec85f90302141a149c55f0dc2155c957408982c23e647e0808b00c200dc10e808909c20bbc1749037045e400c1f4829320be445c2a08095052a204c82991450a920a6456186d50dee05d2149d0151f3201849c28f6f20f6204c408914521a20a4c14c8297062a1a6483482bf2a624ee2270cf990dc213849c285530e9e38dc7b7906f20a614bc9ab44e19f32022c82f91170a820a5471b9052852b018404a8811223e46249aa9015120a41ba044cfc1043a00dc0b08f9900c2022c00a80891fb202140419053202a14bc383829509c2445c90544e18dc24e142a9874f1ede4d5c83742958a5e00dc03082ef24d62aa481b90031026417c8a293850ae2392c7b7832b20d102267e0821d006e05847cc806101160744113808905d240dc80a81df2246024c7b79385222d0226045829501121c342a48b811c92150482f42959f320184045870f010e392482985f9222e14bc92141619f82058403a808100fe3cd48299015006e26b429784e122ca461a0b0ce99052a400c2229053270640547e081611e6a00dc297936309c334bc81b444580b64de20b0ce992706405402d82f10abe155c0b08b8520a640a482f85270abe414c2ab86e123d21d3c83742959f820a5480a83792052111482f93850b1e154c7b79053098a3cd4175804f17091316190804302a208740338093102645147259036888b3f0414a9015088a0de481484c509c23cd4175804f0185138604581570a8208741178ac2898b3f0422283792052010c28e85570a923cd48298157043a47dc83791d721662b2a222c5a706f240a438782870086050c262851d0aae152479a817d20a6087403391f7088a39bc837906920e61cf43ce8ec2898b0de481484c51e6a0bac09894f6898b050c2d380430116150410e817d01364a0c4099069228a37e214ac27d2052058479a84c520a615248b8858f20be40dc2a08294898b09f481481611e6a010c192852f23e10c9610d9036852b09f481481611e6a00e403282210132204c8a2937320e6204488f86e11d3217d48c390530a92165c2ca85df09e5058603a816505e64c1a0a9c1531ede0c9479a853f00ea09f4814816100aa1bec367872511fa23ec8a290d125a6414c2a580c1206e40349a18294864b150c679903682a7043413e8e97064a3cd4032854302a6251c43943258df61b3c03a832520a614a4262903712464c547ec8fc1030a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x493402592b1136612a42fc818504461fdc7188429006239a4864830f0c8218e4321846b01b6093426d92991f15016e01c905f003a411474c808b007614dc02d8fd900c602248018aa5275240dc03f9073042a445c36b80951026446c27485730aea41a44a88f6e8113016c7ec803920be40dc00e904500c614dc01d808907da0d2c8398813102a3dbc88d9145119e1f0483a808d029a1a142d9408d803a411401d86db15920c546fd9069248e41bc0288f99241203440a189f10211016e01c905f0e1e0a1c00e90451d3206140418f0d206e2a941ad90030442016c7cc8379229640a41ac8f6e80b700748228537007601840a6834b01323dbc40880511046492c0184039806e1c3c00e904500723cd401d805b0a3a153482985f900ce020c81b82dd0442104c4c0809920e6204440b911f209a111c3e09075096a40a41bc89051f324864837408986720fb202dc05b007300dc2fa855925620a8c2fc4037807200dc02dcf35003a411429d8ce4807300dc79a9037050e00748228e990a3a00e4829854d010e249c82f8aa508260884801805b06f240a427381571ede45248a5805110223f64116883100c6266c0f1405b803a41149f390731e6a088482f91172292205c89d87c120ea1a143164039806e3cd4033851d206e00748228501116a22f488d881b1c6a391483993a9200500de1438079009626cc1ad8037054606143fb851d0aa200c40a1812320a6032c7cc806d2472140201bc07913660d6c387924d09523a6499a9003009640dc143801d208a3f6499e843504320f5401880cb006e14742ac855120be414c03880391f320de406890290087139c7b74039803a411428088b5116e22e488d8827227638ec08e85ad0c5900de025828700f21c3c92683d5006211944d984a91d32007482292bb018a00dc82992b1220a3c6ca37403789fa14843088ce0803b3a6401b8059003a3cd401c905300864194370855721aa41cc02d90150e1e4cd416c807905d60b6c926900320be40dc06282a3267a54441f585270bf2361a02dc039006e010c832801d1e6a155c02d82a30bf218447ec841d206d016e0219065003a3cd402ac2f305e240a413e90028087010c801803920a6007479a80550aaa417c02d88bb12063fb202dc05b0086400c00e8f3500aa155482f851d0072414c37c803724ce1df47ec8f990fee05940af808880b7010c801801d1e6a01542aa905f0a3a00e482986f9006e016c47d911f24ce1df47ec8f9902a6405414382e72296022681489611edd016e02190030d9e015428e80392386414a021c03700b6015428e803920a61be40218fd924ce22ec48192ca80871bbc00e8f3500aa147401c90530df200dc02c8e99030a01dc11191530196010c80a82e3017e0acc15a82af028637f41fd846b085a2a8c7608f9906b65412021c01d1e6a015401b81850446010c83986cb00ee147401c885b20a5010e2f391408073007479a855f0a96010a00ec08920ca00e4801801d088a414a00ec0370112419401c9003206e3a6402c808d1fb2399480a818504420a1429780a91f3201f48a5801d1ede036401a800b0a0a20442fa90d123f2104c105826f0bc24e82054c039200602248328e99006e01640468fd91cca4054383852f206e0884382906f0e1202a481482ef1db639247b7905f006a0a4a054cc4102964f7c431408d8112419401c9003206e088404581d1045a023482986110bf209a480a82e5170d02360449065052e00e601b808920ca01649bc9053062641cc81b86d9007239141f593ba8113023480a808920a602a4801811b115102a604681612029023602a851d006e40dc0468cf32052400c1428401052a3dbc1a18e1d242a41cc36580a91fb2452c262816f2742070408344c58a3a022c88b938c88031bec02a851d080200da14ac0350a3a34ba046c0550a3a40dc38f808b006e0e5c0468f6f098a405417e86fb19e62274801843927520a52262c0550a3a0224829806727b60584801408d80aa147401b84c501120232262c3970e3e022c81b901505fa33cc8018285275241cc36580a91b8a026e7ec914b1f3102360b09053206e0a1c046906f072e1c7c04582ff23ae026a0b0c1612052022482986f9050e015428e9037098a3dbc01a815122d1131682986f900aa14742628fd911b2173c9d044c5806e452c04dcf990296414c37c80550a3a00dc110809b080310e4189829592064b2c839408d8df2015428e80370442023447d8903223e10e4933921900163f6414a8f9882c302248298161206d0dee90c8f9882c300dc11088a920061bbc1708eab1c023dbc834803517a5022614380550a3a00dc74c854720be022483786f502c240a4200900300724c0448184391ff63e6481b822107da002c7ec8295a2963dba0b0c0550a8e417c28e8a8b0237088481b4089a06e01542a3905f0a3a00dc74c8221151640a4200837b2006447401c841327da016e189907280ab1c7c021c03721aa1f1a01bd03700b6414c02a906500863cd42a2803720523f04044900319e64c544fb90150dea104c837837b2239022602a906500863cd402d90530a8a00dc8148fc11d32100480a92cd1c99016e7e080431e6a0154832854500ce40dc9388f9c8087010c801808920a6015483286f900b63f0498a90368113010c801805b006e40a402a90651f82) (ReplayFast.packedGroup 6 0x1fc7e0808d10ca41ca046d037043e417c01f808d20521f0483a80c90d2a0e92046c01d208a175c02280371e6a015476d895f138218bc34287c120e901fe81b8007202a00dc79a803f00c6414c3838e230ea6120402a801d208a4ea483985d511b23f641608e3123c63aba038c0371e6a00fc0318007202a01dc0538fd90bf21844986903680cf00fc9eb40638dc61c3451f4055807e0074822851d0a42414c386805527ae400a02ac03f006e3cd400e90450a42414c299905f0c963dbc28e870d254e41a42bc8007202a09f4195902902e2494498586df009641cc7f78fc107de13b201fc0371e6a001c02a9014806f40dc0039015003a411401d8037007e218c21c8d2e807f001c80a801d208a00ec01f80631161010e00e904509d239042b985751f8241a42028f6e807f010c829803f2006001c80a8065003a411401d808b00ce3e6402d858d20be445c04b80711fb223c415e81df09d240a47e0857305de38048344071800e4054032801d208a00ec033808b0086414c02d858d222e025c408882320be3e6401f9003010a38d483980711f82097c34c86d311f241a48148345248d01c61428007202a015c0c293a900620bbc065902906c629c2033c04320a600fc8018007202a0074822858f0b32417c8378a1120520bbc76d8f6f0aea3cec96f90691c023f02021c007202a0074822803b008622f4031c81b1a5d010e0038322807f001c80a8065003a411401d86db006e1dc47e0803f1026204488d9145223e08c414c9373062a0f7c1f3804320be018c2c7918920a5018e83986df062a00748228e3b08c6447c8688007202a1b6c13f84d11d2e3e6402d809d20d20c743a4858d20a61c1c71c918711ea0db42df88950edd016e80a906f27724d92021c01d208a001c80a827d2052019401d8a531bf63dbc8348051248e33b483793611f3100fe0039015003a411401b803b1a5d00de00e853b2089001e00e9045000e0bac79a853b006e3f0400e9045000e0b9480186db05d63cd401d903705d240a4143804320a6019c01f8f6f00e2204c8a28df90462016c834831500c6491c8fb906e80e30074822803b19ce0fb404d405b803a411400382e520061b6c174902905d63cd4021905300ce00fc7b7803b1bf208c48348315248e058c83788191f31010e00e9045000e0bac79a803b206e0ba481482e52006010c40988152236451443c8df904624dcc834831520e61f04923907520de12d402d854d1355016e00382e920520b94801801d208a4fcc7b780371f820bac79a905f00c602341b383a2808700dc7e0801d208a001c1758f35007640dc174902905ca400c1438ce707da3e647ec858f2296010c82f4037803a411400382eb1e6a00ec81b82e920520b94801821b11ca215c21c93eb1f3200dc829858f20be018c29b88e6806f14947ce4007803a411401b8fc1000e3cd403f900300b640a41bc8f9900c240dc29d877080b701fc801805b00e2001c79a801d208a00dc7e0814b1f32163c829852500ce1dc481b407f80b6001c79a8e99012640a40a8814b1ede3e64029807f2649024e02d80071e6a0de476d8f99028a3dba02dc07100b6001c79a801d208a00dc7e080450e1e02a41bc8f9900c2024c4098817228a44ec81b88e5200633f428e854d20a6175ca9e93551fb2476c83740a980b6001c79a801d208a00dc7e08045205202a47cc80c71162206c9f540c7a05202a402d80071e6a00dc7e0870f003a41140639069254e147481b822f11ce2adc801895102e5031e0038f35006e3f0400e8ef1208902fe0439324815301c402d80071e6a007482280371f8201143878ed90b1e104c829852500ce0254409881722364134719907300b640dc3e0890920e901c602d80071e6a007482280371f823a6482f853700c640dc473900300e202a403f932500a605f404c40a9800e018c038803700b605ec04cc22f156d01c601b8fc1003a41140038f3520be14dc031903711ce400c02d804506f23b6c7cc8f6f00c203342ba80951026446c40e84e901de1a7c0cb4063a0be3cd40ab911706f240a202dc0071e6a00dc1928fc0800f007482280371f8201143878e99266a01e480189b306b6016c7b780071f320334031905f0aea05240389029256e41bc04c80f1065641a46f9851d0aa2137c82940998aea1b6c410881f121a22ac39d8e4720d214746f940719f323dbc82f8149003a41142ba80cd0db60c841ba4063803a41140228559254e41a42bc832b00e240a40c980631042414c486858d244641ba038c01d208a494436f903720e60fa42ed84ec80c700748228521120d001e02d8f6f003a411474c9335200601e44d9870f249a00dc7e0837923ae40a4837800720be15642c792a720a641a4290887a800f0c8400e904502aa001c82992b10aa2031c88281310a664ad202dc01d208a3a6499a90030db601e44d9870f249a12a420980371f820124044805b06f2475c1c0815f13fe4c2c95d80bf20a614740f38fd900e2018a044c5591691016e7cc804900f200dc82f805b0112414c2a88229018902267ec8069003a411474c933520061b6c387924d082600dc7e084fd0a3e018e2fc8e0e80b7012400e90451d324cd4801870f249a01e401b8fc1206e4fbc829851f003a4cc48224039a56e41ba01bc70f050e007474c80370bea00e402d8f3500f2)) (q (ReplayFast.packedGroup 6 0x371447e88fb1f32446c96990530a9e417c8808001125e2172020c039205200dc0039065003a411474c807900821bcc37c90530a9e417c02d804320d215cc395900305c64c8c376907325ca247a021c00720ca00dc02086f920a6153c82f86f520de0074822872911fa446c94e8f6f0086400c023861320e61e24494404385c637aa020c01d208a001c83280410d9a1c94022905f14fa3dbc9a6857320d215b447e911b09d6195c2e7914500f200e481480371d32156c7e985d11c821c6c8398fc10086400c118829914f64c1418a831f062e0f747ec8f99125a1fec0a78049017202f4572903707be0972024c231062a1b9438d8049116652840c380bb124e253c25487891dc1011600e9045000e419436688fd223613ac2e788fb223e00dc2a790531fa6390493390731f823f641118a7b030a45048014041806e001c832801d208a01040238f6f20060b8c6f59069008a15cc82f854f02da270c8294045803a411400390650d9a011c80182e30e4a23f488d80451f824ea483985d509c900e600e9045000e4194366806720d201ac82f857300721c9429a8a7d11fa01140238f6f22363f04801834309ca48542ea90728073001c83286fb0dea00e480a406b806e001c832801d00d64112033c00720ca0074822807120de01fc82f81710b1a019a03fc95f200601c483792b7202a001c83286fb003a4114023807f1fa641ca03fc73d0dca0074822800720ca29f47b783490eb101c600e904512be400c023800720ca1b3437a872511fa23ec88d9145223e243c118831500e2417c53e8f6f009205ac9829401020a3e640149219015a414c80a871b05ce493416d84a91fa639041ad90731f821d843728a7b0e721b143ba843480e300dc0039065003a41142a7905313b60dea035c1710a9e019e4ea9052806f00dc79a800720ca0074822806b00ce01bea2a905280d7001c966906480cf019c82f9037003a411401b8f350076001c83286cd1ff63e0c7cc8fd90b3241bc37a8727210e23f47b7911b278234bc7e09015050e452a033d037003a411401b8f35000e419403389031f46414c21c858f1f3201841108f3880cf0074822800720ca1b348e180558e4e414c00390650dea280201bc00720ca015482986f9006e405400e904500ce0b8c8019037266223fc7e088fd11f629ec88f89b680cf001c832805520a61be400e904514560a8c9478fc080ab01548148037202a001c832801d208a019c171900300d63dbc9c984e713d501ae00e904500ce00dc80a82e3200640dc9988fc1000e419402a90292476387c0358a7b245901ae00e904505c6400c81b93e720e64cc47e0804700b617d403c82871fb20cdc30782190b92171c01880d100d623f448091450c8a44ec6fc80b70c5a41a434089291db901ae003872920c9019e02a902900b600dc80a8e1f0bea48ec03c8287003a411400390650d9a3a64493894f082612a406280c303ea441499e81311fb2183c7cc80690b92383c0188fc11e36484202dc00720ca00748228049009601347b78fc12006175c7354055806e405470f923b00f20a1c00e9045000e41941738965124e253c90880551f822294458880900b6013415f900280b701e41438a45006207d41ea94b680ab012c15180310312183a01bc055200600dc834895f2052016c8298067252e3e62033c03720d2001c832801d208a1b3402a900312be40a402d90532a3e41bc033859120bd019e0039065003a41143668a3880b70154801803720d2257c814804d000e419437d801d208a01ac7cc806700b62e147b78a7d20bd01ae00e9045000e41943668e6100d6417c4978a0080cf01ec02a9003006e41a44af9029009a001c83286fb003a4114366859920de24bc930806f11fa23ec7ec911b21a2277c7b78a7d20be059c7208347018100de02a9003050a001c83286fb003a4114366872511fa23ec88d90d11e763dbc01b905300b60bb4814903724ca48ac7cc8fd9229622947e0405b800e419400e9045273e192c0b5815f20be40a47308f9880ab001c832805b11fa015202dc03720a601ec13e9029003a411400390652236019c47d90d100b6417c94e8f6f009205ac4d880c280b70ae42c6858f1f3201ac02d4067800e419402ac01d25fe411201fc6bb0eb100de00e9045000e4194790800720ca01cc936400780e23f04033900300aa00dc79a8007202a00748229037007e15448298923145e3f6201fc007202a40dc0388fc100aa00fc01b8f35054633447ec407180ce400c02a801d208a4cc481b4067806e3cd401f806320a6388c1428055000e405400e904500ce3f049d4807f20e617d430886d70baa461c03b81850fee22d4772911b0135019e00e90450bae019c384906f000e405401b8f35007e018c8298707009a015498c8fd900ee01c40468559170a02240618f9927723dbc0a184de80e3019c384906f006e3cd401f806320a6015400e90450bae001c80a870726323f6481b80770322388c3a98481009a41cc20586d71c660f441e790db2212229c2fa911f0126082c90c80c302423e62033c06700e200dc79a803f00c6414c711828500aa001c80a801d208a40dc04985f50c22461c45a88b9223644ec04b8fc1275206143fb90731dca1b5c2ea809ba2ce3dba04bc5d71d61024e01b8f350ab2001c80a803f00c6414c02a801d208a) (q (ReplayFast.packedGroup 6 0x41652382af020a27a411a93f901ba0ba426884d709aa237c462857d15190bbe52382e30cb20ba415784d109ae1354a1b8e030c061d1c3bf8a510346177446a88c50af62a32176c7f5055d0ba615787f50b4e1a52157c2af14f10b8e17182af05d229b4a6c89bc85d31fd4a2b82e319f22712172ca470cde19cc4e4810513d10b8ea238233148e0abc26b84d514da29bc3378a690cb6237c46284d109aa1fbc94686950e8e169c2bd42db8cea1aba16cd33d130d0b0e8fe82a2855f2a4c3f786950b721a3c54282c312e20abca6c89d085870b0c163c6790cbe5242161caa128fe195c24a868f09ae135454289ed13a2189c11a867313462374151883703a24a2c20342af8b560aba160c1d10afd0afe0d380c4857b135c26a866f1126330215ac471088649d472942b38f6a2772158c3cf23f50abe26884d523b2196c85142a3846a135c26a8637109a099214cc509246a4afa14bc39d09650a5624986a50d4624dc422889b1bde09949179516852702e411542898a122502143c67d28990a1623c917e84fb0f3c9d9808926d909be24a830308de2522134c4a9058a0e342328bf88203430c499810084bf069488a8a12800b0114332823900090976022867b0cca08e42e0860b000b14548d385690ad6001212bc4d509ae2242129c4a92981094607892dd01b508c60d380f08443014466681c684370e9c51b42158e5e0a7485e832913e60c343c6806a83bf3c2412441cf8472274c32641c5873a18ca0d2c653137d065e2458b4083271d1c3f494928313196c415418782d60c3c06d417d890e095a0b6c45f21e5059ea25907d292501ce03982c3231105960b2816716d2068c5e8416783320674621416598462ebc0cd8d8482c71cf4a05416182be4b3a0abc6e5006f1cfc0354005800a00da0a9c00524f5053e002896e829b00144a6414b800a452a0a4c00522e504ce0028712823b00140e7411b800a24d2085c0051c29042600286a8820b00142f940f1800a1372077c00507c903660028ee8819f001486240cd800a3bba065c0051e15031e0028d66818b001477b40c3800a42a2056c005214102a60028f12813b0014741409b800a425204cc005083d025e0028fe4812b00147a84093800a04ca046c0051bfd02260028e92810f00147a1407f800a3d0203cc0051e4901c60028ee480df00143ce406b800a1b12018c005006100b6128825308ae18e413a40238ca6006e2368988800b281c00d84310046001200dc431003500a607590d71c79006e143802d202e3a6c2fd810b072e0fd403790f1091a033c00d812f095a3e6c53b89cf06de01c41da89f48037042c1cb83bb1d3643c406783f5050a401435f86b90d62006c36180290eb2042483587dd1ee2193c32f806b0656242c51086930cba275a037c02d07ea0a1480285fb02160e5c35f86b1003600a422b8489160a1d64084906b1ee2281c19583af00de2872016c5fb005901be53b806f139e4a7c512402d80f200b403f89a1140e0a1c142928880ff01fc1cb8a770d2629dc4e78495097a226c41c8a251c7a2a4203fc3bb021501e608586bf0d6201e2016c10b0d7e1ac4016807987761d62016c10b02d605940b88289050a00b422e92e314660d5c77c8e131cf22872016c10b02d605940b886bf0d721ac400d802d222601e4878837f0b3e2ac450380b700fe27bc9f481c680ff042c0b5911302e2006c01682f3016e071420c84cd132501e6085816b222605940b886bf0d721ac400d84850faa1f4450383af01760bcc05b84f70ece006c01681c525ce17c44c9841880e3282c94f8a3480df124424989d880d728544dd80eb14cd018e49990c30ce6018c132406783a24eb2032d0c312664fc4031d4651bdd016e2568bde80ab0a849b440378f3a00da024cf9b1e6e3dc2023c5c123ba54ac30640458b8219ec021c5131e1d00ee1638f22806f199479290c6806b10b4214846a80131114004804700864172004c009088a40f40318f2d1db63d9401a80430a7600dc82e8613008a403a004c0631e5a3a2c81882210092111481e80430a7600ec82e898d001201940d2900f154a3eda024c081010a2c740bd822d156d011e1788f2d05ca403c03290311302111481e4043a07a010c17882e51e5a403c818853b007634bc40890d1240e1ef40004043a07a3a2c03193a90086403c0439325006e014c0be8cbf1e5a3edc10e8098808740f40318f2d0a764ea47db80650086407c935825f10221a648688e3f14223e3c2cc905a8087018c796903d27523edc2eb803b0a76010c022c8b1103634bc8184043a752162c82c82b107fa434a01bcf2d007614ec76d8e8b010e2a941bc8fb71f1e4e3c2eb821d00c20254409911b1c66162c82e90590f2a0ac200ec069019a1ffa000c001003a4114003853920c900060038037003a00042b280011e6a0074822800720ca1b3402188110872447c4818cb700a9010e0008f35006e001c832801d208a010c2c785090a1a3e640308e6d1e723f04106821723aa3f62021c01d208a000479a800700de4192020d4a11b4d00e67a582748003001c832801d208a010480a93cd006e000482f854f20a6010496a90148003000483480392052010480a827d2006001c83286fb003a411453e8e611ede3e641a691d28003001c8328041202a1bec01c9029006e007482286cd0e4a) (ReplayFast.packedGroup 6 0x36ba0a9c48702a510762218cca883315ac97d4405873e056a200d0e121c6081a1d2c5ad1bbd05562208ec6828f271c405814702aa4df21d1c933194d052ea5d814b22250dee07b82be866b1d1c204828d06690de63f7908886eb062c041820686c7128411a90c31266108444643178f2a1fc426342e3927a043442593d885b30f3c5fc42c38fe6508a15ec3a923190ace32d84a10ed64ff4a31429588c2461203dc0b70455004624484cc801b0c5c26b84d505c601eca7889370cd61004420865500220644123844b0fc61e8ca8c82bd001a08cc46e88d10fe21f143bf879506ea293a008c2bd001a0044171807b09ae1354a78884514320a547568362852b00340088a19056642ac14a42b3857a135c26a82e300f653c449b83170cd61e8c6f787e30746126c1594295801a1fc415e807b05c6135c26a831708022104a7888eb0f8a1e5414a81a512e10a5603d8a4b1d522a22008c00d122e0c5c26b84d505c601eca7889370cd60b0c14a865511d61a1c2d389950022188c14c899085870a54200884100f60b8c250849f093625e44c1898b057a26540088ea903fe1ed416c429585c601ec32a862508022104729800d052a128424d82bd13ce00445278a5d03fe0de215ec91700190a5617186290c4a003414a82e3001a0af448b8010857b01ec1718655062e135c26a94f111d619ac34385a706f50a5648b8a82801b0b8c335831700f6195426b84d529e223ac34385a7126e0a5400682bd131e0e9430f862914de29942e094fb14b6126c14c42bd85c60c5c03d84d709aa53c42008841113611c424a84bb216e087c4d1400d852a100442084d709aa0b8c03d94f111360c5c2028471092a12ec85b821f001a25e214ac20d057a10144f6800d85c6135c26a807b29e224dc4308655062e19ac23882c3001a20d414a440585c619ac18b807b0caa135c26a94f111d61a1c2d38845126e2784a5582c327b24fc46f7875b14de04340e887a307e90af615e928514f20b8c335831700f6195426b84d529e223ac34384011082226c20c42bd880a0b8c335831700f6195426b84d529e223ac34384011082226c15e841988e21254a3184bd02aa25c215ec2e30cd60c5c03d865509ae1354a7888eb0d0e169c119893714b6255c24d82bd0b5e29bc14c8a64880b0b8c335831700f6195426b84d529e223ac34385a70802210449b867f0afe04bc582848d0fca1d6c2d0856b018602ac59280dd01f6518ca8a8a16862f0c5c420840180f60b8c32a823309ae13543358636862f0c5c48b8aa100f63aa418b87e905c6195411984d109ae135433588dd117e295c54c8747152638f42bd85ad144e25c41fec3b701910c5e18b82e287af0f5c43b43ef8f621f121f6c7b10f5a01aa1efc19110910e362e08cba808f07d446b95112476011a1bcc7b528350c963f891ec864711c40ee867112b10a5e3ab87de84d7124414b41058cf6144c787861104d643da03dc10500f62aba143c48701fa0962126c24d037e0de40a5808d01020a1a178c0c704e1095e33e808704f101ee03d89d083c716a4343401183c6189400841e3932a187c54b407b87be01ec12b81e30c2e2a9a0f1c66b03c61fa43f5838d05e208d41f641e3952e19ac1918a890586078c1d180dd21f5095e1ef832507be01ec33583ef04ad0d8e4f3862313c5095e1b1814309a23a1412b83ed11d61fa41fdd52f0d0d0fd619b8e7a87df0f7c28483ee80f70f7c03d82e51346134426986290c4a187c5418a970a1240ea1d2ca6d0c4a263a03dc3df07ea01ec1d289630c4614244ad43a5a22652ec28a823080f70e94a5d9113046201ec042822c87eb0f7c1f7c4d109a60b9481d43eda226524c76187471c4a1dfc06e94bb0322134426b84d5208e1a0c34288dd27022344544837589a2135c32885dc86c70dd472f836314c50fae078911287cf1b7c36e89a087cb145499f43df87be523c4d143df8c3e2a9c01bc48b099a199411c85c104ba01148d394fd0f5a00da1ddc5e929fa13da151c25d000a473c99f41e389a2135432985ad0afa496c34340118c2e2662006c011001a135c26a823509262374151889903c6106c25d418383060952161c4d709aa08d444984a105850e964b3861712c50e8e4f4861713cd0e36537861714d90e060d98d4f294e03c40f9837f813e089a016c02d29ce06c40d3831e852b135c26a823511220a521bdc93705331f8c3f287a30eb60a621bcc67d0b82199411c82731d4a498c043402d83de5394a73802d08be115c09384c126ba03c21bac05921aa519c4d0436fa9ce52eca7a81a701290db633e834a86c73b0c4d043598cfa429c25391132976052c13a434b8cce04bc1398ea529ea03cc0434347a5d202521a1c5c903f206b495e433983ce07c4078432ba976444c0798329a9ea0afa192c10506462a6c32b8a8e864719443298a88863f049c18f4321a9d20bbc18fc12100610c76256809304e10c5e3f58a7885e328644f3406399b2018c16283c284a30bbc255866504e243240fb864301e2094417442ef824e538a176c4ab26110ba603c923685cb122c33390cb14c6016418984fb0dce2682171c105155d0abe3f584ba820b0b94082866f05d20abc17185cf0d1e134426b84d5286e1d1c9df861914fe3a149bf42e585da193ca1d4105855e0b8c52382ef13920b9408286571519)))) (q (q (ReplayFast.packedGroup 6 0x142484f44c58f6a07d4a6241c588da0712247c46d091d11762e08005267d0fee0f984d685c71d6c2d38a94854719ec335868129124df434388e90eb6043470b86471db90a6e07b829a839f0f545ef40ef85120b8c14c40cb819603bc0a5c5c1054503be0e780cb0d02199c88980f707f6346ca9080ef0eae1d5403587b10a32184491a81d10296462c3ad8edc87f70d1ca5d8da7030a05f4336867b267e385c28488e907f505f6243863b0b9205f426080ff039511162728cbb11d10d0e1448db2839f10b424382550196073ca5d911305ca069c07b803109aa0d0c1a3c6510ca6376a1a1c66d0d0e23a428a891c839f10b4243825501963574a5d911305ca069c07b803109aa07cc336868711d224cc6f787a309b9008e5bb802316e5032e1a18445039e125406581c1194a2df464486530b0626fa065c6810bea13843339113194a03dc5be85ad068e5224644875b0f2a032c077935b073a31fc01d8c62868f125454e88a1118e18942634343888a326c0e7d4f509d213140e783431b1e18945db41cf892a19ac26294eb0cfa0f743338da7174a17240fc81cf087a0f1c139859512710d0e33e8343068e02b422e846125de37f2274c4c509cf2f3c3128dc689cb06946dd8625178d138632886531941131e0d28ca0888b131c22284e1193632942d68653137e23cc4518c89092a200c3ad846d055e10f46318eb71749138664d8ca50b5a194c63f839d131211b464444dfa652158226ec5150c21136e3118c9289af07a401844d58b4e54bc0a485110ab9131e97484c689a700c40a494bc898f06cc6a794a701ee00c40f98228898b121c332817d049a130222ec419010d0d1e1a18346888f10f457e4445885a0afa040c42d29ce07bc30887ab2396020431d803101a205f215fd4e508be539c0f78135018a0afca5b441d8cda203c8dc4317883a0074a118b5d003a0e442088c55195a245c2238de31ada0e5c67a91b9108a20e47548d93053a0c5a208ca19003910063d18c4f071d0e9614e90e906a61f34779439188020074a5d81a7180a107471287890b9a514c72a8667105e11fc11c8e0901aa1a2c5ae8391003a3964252841d01da32b4a2983970cce20bc06e83a5082110763f8801c807f0ffc9ee89a10d5a00fa200c01d241a245c6d38667105e1004a504411884635b2200d47700390d261a480c88043008400a81ca875b2f943128de2874b0e946f343918cce007425392c329ea02621bdd4d10ed2268204cc67f26ce02621a2c19d03b50cee25494c519860b1422c8465023a0e5218ec489100d0076a2f801c846f08dc1e4826e83bf11c40ef42d58ca2194c6eb401d803a379a14dc0ff006100765ae8207003a372c62a83a50caa19ac34388eb107247646ef4291861212243ca910d28d21034205829d08be0f4404b83950722249c1a292c72a41081e3f58dca803b2d746e58495003a0c7469c84c51ab1062e1478291084100760c5801d16ba024c6e58495035a377c0d288f3114632b46e58d9308da33d425d8205087a36ba0d6c66703661e54a90948514c5062e5ae8dcb08ba0074a6784d2829b52ec0d8837b2225004e2088012803b379c6e58b5d003a0c741d28d39075a377a00ecde716ba053422e830919ea0e5c2448dcb0fd62f9424a818b18aa11c432a897d003a364c75790e91b5e03742209508831712543f5830916ba0e946ef8653034a2a54479875b114641846c98795264e0a748748785296a27fa0a6cb5d029a062c0d68be31b9203b40698d9118a632ac3f4844309263c146ee41ad831605345ae8dcb0fd611120c5c2771bce372c0a68b5d0fd635b462a826b1bbd05366f381ad16ba0e940a68dcb0fd6032c6568ddf09f2364a065d11301ee52ec333831507ba1e54a9081c101964d6c1a682e500be407c7fa901b0b760a6c28e850d109e4edc80e414d9b9612b41d28309047205345ec865313122a54236875b027e24ac19d8bb4829b199c11c82d5031600d624484ad04720c248b08137027e24ac0a680351bee03fc1ca82e514c6027402b83e70f221d5c378418b874a08e418484ad17be199c33f813f1256062c103927f27620f6c04189a10ef60e2c1ca864d074e0d242c3841d1eed0b5625683090912548476787570eaa01ac2568309027e24ac04e82d508010cee1ca80830801090e3ab875500d506b66f38b5d074a06b43338315203e444c2dd80f70a3a0cec07783dd2a42070402f850d069a0b9480e8ff520361404899829a835b2d740d68e5526b61fa43ca833b17c637246b58cab1b22110c121433b89a6372a0d6cde704760f042448dcb0fd6131c25581ad22264d6c19d879307aa369a269c7eb092a0e946c9866b08da18cc3298dde835b0a741e781ad1d5d13463ca8ea2898f2d746e58be51b5e42c4262c8a1118e06946ef444598aa111465644479ada31546ef8447195906b6385924525420c2c0d680308967471c7d844638e321ee218ec4631a71024e2568309090e10b401c831d0126030c97e90c8807307940d3803888c70e7c6e5445d9ada0e746e5444b88ea0922223c5ad18bd111640589c6885b121c3bc4421884210b213ec48104760f3c0f684ab29d245b406c827c8873480ca70443188823c1200eccad19ea0f641028dae801b003400e4013801a004a216c00d0d4d10a600688f688430034402441f8882) (q (ReplayFast.packedGroup 6 0x7a41ed8103043a0c2424482970f761ec4121921b0fbe0fb431e863f17be15b42d2809706fa0ab41a8429789120c240f485090cf63c048e6863b0c92008c5ef826d013a3fa404b837d0166137a136c4890f220a5a10ec00b03de017c284867b1e0207a41ed81f3095e122410e87bb0f62090c3ef863d0c7e45b45ef876701ae169210ec4890a1219ec78091cd028a18ec32483c100462f7c06b830b029215848658f1082a3407427f9020828b02f42638735045e0c4c3e341038a1214742fa8e8b2092040c1848bdf028a1eec3df905d20ae1b2c27f41458a1225ec91a8389257d040e74581ef03e6142433d91c5095e1aac2448bdf22da035c1f6897a80bf1a042dd952f0016032c745810309d6017c3da8e5b045a3374114405f8d02032c005952f0b763a2c02f8103091219ec0a2821d0a62183c2e382430fbe486c0a8421d89121eb41168229048652c490d805507d9051624484af028a18ec2e385c907b6090c8b687df02a31e4403541038d0216eca97800b0cf6032c0fa81e903de054418481030c8e171c30292870b360f6c1c48bde8207507c08186230cd61a1c47488eb1072385c6508c9723b22fc20a8c00b03de07a40fa86810b7654bc33d80cb095e05142e38605250e0f6c92a8bde828b507c08186230cd61a1c4748e171951040e335868711d2385c5f68c8304be327202fc00b139a54bc065941f0af2122400581ef2a5e032ca0f83370c2214c48e58e5b0a26171c1ed82430fbe1e44035830d0e8a15b48b6400b8016032c2a881c90aae3f0c56084950cd60ddca8d81030532169c1518ed103fe017a081c93f11461512019cb7d0c4a32a2005c0cb283e00cca7584130aae142428e81c90cf617d43da8f01247a00048e6863b00163f0c7da8703004644fc7dc88b911c20514444400b8206008c00541458d3a13fa011c4890e5a1f040a2400b8aee12240e88001082614740118703227e22d445c88bd1176446c470881b1206222434e8e410e42147482b903f2196155400540238a3a412482585752076432c2af85551ec6254c795821d02a2008c5ba40338aae142433d80cb1e020724a0f80331f863dcc2bb826d0f620fb41218569061a1d143ad9039043e279454a8bb884db473431d810382361cb43e440338aae142433d80cb1e0214740e485f506ee00cc7da857700be09b410085c91e1e182c12187bb0f7e3eec7df81031f7109b600f807d00ee153a02fc5570a12032c0e48fb506ee19ec780851d04ee07e40fe83db04da1eec3df89191f7e3ee402f8fac84db3edc2848fb51c9e0ddc244867b1e0214742fa80010e0644fc45a88bb228a240c2b8826d0b2245b45ef8fbd0a0e3ee472e8fbb067e0d0419e8fab1eaa4e8c7d743778912142433d8f010b0a184431d87bb0f62051612187de82071b4427f405f8d96216a019c4890aae142433d868101963c042bb80331066017c3d187bb0f7e10ac3d882430fbe18f431f81450402009c08183770b4a45ec92a90ef06fa2f7a1bbc0cb283e1d6c335868711d224cc3f0418da74213ec8cc835706ee1aaa0a2c01f010601dc29b856108923a7a02fc8330912142433d8f010a3a00048e6818d0402017c00f807d00ee05148f588bd103613dc3968735048650ac74f44f78cf617d427b84fb0d8e13fc0054145828a3e32019c5770196507c13b80330af31e8c2b9c66b0d0e23a449987e329021492019c5570a1219ec0658f0103f20f6c13b823b0aee122418a85730ae204d4136809522da141c0198f790ac218c405a804d1d823a7c2858242806700cc2fa851d00021c0c89f88bb120622f440d88b5228a473431d93a12196013c005891b10b2479480087cd1ff9002e7978f67043a002a2b8c509246a032c2b845778b5a376c3128bdc8ae7155c28492350cf6032c78081f907b608ec244851d0bea15c4890826d22da141c8258573207615d63669109205d15ce284904b0002413c37e851d27423fe498a902e8ae3507c33d86811dba43242b6c75b091a200a2afd0cb0aaa05167b181451e55155e5a580cb02cb0724340952f0b763edc0b286230c522db45d9825f17ad15464568adf158e0664596454f9ef63c5c0a28f548a9b1b8427d454b890e00c414d81b104b1111e2238afa8a9319b49bb44db89b6325a2a3c1f303d215222a1c39d175914de17d93a10ac114d62d68dc0819700dc2a180cb0a0a14dc29a8e5b0a8e46bc2a4c29b2225151ea10853f2a5e0a8a29ac0cb0a0a151c29a8b4a8a6f141404085368a0b199c3d88505023514de2a39421092a19ac5a585491132228449988c70a6e0a622a4c4950a89151e33395210f2a06b468d87570eaa2d2c12183ed0e5a1f1a16ec3db0d6a0b722a2cacb153a2cc22a1c0cb168d150624a88e911e64f8c45182ae8a7f2bbc3118af28a771424a8845378b4e1a1a29ac17d239914c631d933a8a5f13ec2b0452d892a4182295c309074e0d3a294c7bb0815149e24a8525893e350a290c1fd010e37f406d40ff81ee03fa28fc0950b92494c99f45198c7617245434511a2b6012c2b045078e5a1cc403545058f5a1eec27644fd9d3a13f426645038f5a090a27ec75709f31d541f640ff81fe021a171d33f21ee0b8c94344f7a46a158463044ed84862682275c7b10a261842274c48722c5135e87b933e89ab07d499e40a5874e0a7405294cc898f) (ReplayFast.packedGroup 6 0x32e3f5800080871fa49cb40119aae46e464d400b8f2a286c3cf84f90f8900060058d1b000227f42ba863b0c72010a000c4ff00022d1c065800b090200443ca8139283e000429a82770cd61a1c47488eb218620e4100837703a24fc406b8beb191632544f293130eb60644148420181961a04005941f000219ac34388e9090200443ca8139081e16ec81e903109b64f8c100428b8cc63c7a100cd9b1b32138c6cb40d7992e2fac5ba89a5192900460008b470016346c00080cb0a6a13dc3ca941f0402035c886828b00220c2c335852510061a1c3ad88e912661f8c3d187c70046141c31e87d30e890a2e34085bb081e417481e85d51b8d0806340800b09ee000410084e511d2430c499828b088a52ac9ec864702b31d6c0ac428b992e18945ba4201801613dc10080cb0f2a346c24083770aa21ec4121809b08ca0a2c1548d0306ad026e3ca809a8447156c027856284032f14000c00b1a3600044fe8575031a18ec3d891cc8023353c26940018002032c00584810f2a13dc09c8010828b090ca904139879e1ed425484d526da026e20590dd1f15004600082770cf6002c3ca8d1b00221d543ab824307da027428984eb0c1648d42d2807d0b92025c886820080231a04065800104ee002c04d84f70f2a346ca8d95210c7a00446a7910d012e3b7404e813900021a0400595210c7a032c04d82770022353c3ca910d012e3b7468d809d09ee1e8c3df8223081e53ba09cc1390a6254bc29f81d107050046a90863d0d0213dc18480111dba04f47c9837d21c208041bb8b4a80231e5468d830909020274155835704421032000c00b0022346c16b818d0a9e142482a851d207200043e491af028a26cc912901685af002c008809b09be1e8c3dd87bf09ee443416b82238016032c04d951b0a120ddc2b88223229e13ec2af855a89bf002c008809b0aae460416b40d789a244e2008c09b0016137c2a285cf0b821e6c2fa818d0a3a14248e680d720aa004445c913b0af218aa2a2c4df0016151468d854f8f6215d22a2c09b09be2d2c2b6800a89bf002c27b80cb0016026c26f8b4b0a8a1efc3da87a32a361204284837710663e2c2b893590a51151627f800b0136346c2a78b4a89bf002c68d85450f62137c2ba45798f9654e439a8af88aeb090c50d44df8016026c06584df169615143d88d1b04861efc3dd87a32a3614241bb81f903fa15c42ba83c1219a1fdc9e24575853a02d4a4345718ac6157e2d383888a8b002c2a2855f0adb473431d89fc8abf15142abc00b0aa3346c2a7d1cd0c761e5427e45458016026c33e81471695103e27986eb081d14de2848ee28a1f188c5a8409b813613fe00584f78cf6051a26fc67d028f346c2e093e9085e090c2878f0e8137026c26f8655028e329432a847112d220e447589be813709dc26f8471092a026c47588f31072228c8ec84bd073a358a04dc49509be11c432a84f7013612f227bc39d137e358a04dc4df0caa002c44d8839216e064404d866b0aee1a1a04dc7951a9e07bc88690d308be026a26fc4df09fe13da285c95d0f8d13fe27f800a8a0316b462544ff9a3623a4499879510c21e8c8e6863b13fa13f601187c689ef002c0658c510d0216eca978c451896138c445903c89bf032ca0f84de89e350b414c44df819626fc62544c7873a26e2224c655028d10be2e0866309121e4c42483dba80a13321ddc6550ca230e21c4c66b19610d066da8c351d5235da02dc30900b50cf65099519034636ea151c8e903c50a5e2d6841c81af142482a851d082647342c2842f2232405a037c6630ad215ac037807f0bd901b68c98242808b01bc3ef40118a02462489f806d202e1bfc7cd92f920e1002e00580450cf6035c2848f010021035e33d800b008a0a5c2e080cb01ae1e4c424866309121f7c0dc83ba852f47743d680118486004206bc5c100bd01ce06b81ef00e5035e2e0805f00e7122427e405f8f26198c8d9400b80be002c06b833d068201cc275821d85461612039cf730912032c74d85092a2219ec78081d103d207cc1ed866b0712169c039821d07da4afc3b182968683002c19e850901ae07bc62c84eb054718ec08d418d8d0254bc9b740d78016032c02f867b06820a8c2848f012a2212241bb866b03a207a40f983db0712169c03987bf0f6208742b1855b04864afc2ce80b3232e0632039c67b0a123c048e6923512f618ec32492bf01ae09b404e80728713546c343838311d62b345748bdb15e50e0e3368687108623a48c88b328547032c1a0805f2a3654bc29f83830c460a8c5a14383aa5e0a8c59f4341801607bc1bb833d80be0b5e5a8862316b5040e11e886c80e712bc5ef405f8016017c284951100be002c06580730b0a1724116822901660732039c05f0a1219ec7808103001607a40f783db1d3601cc3d884891ee6090c1f6921b052f12bc8b6421d83d2142433d8f010ad215ac1f6850702920fec278856080e7002c02f8103019607bc28481f303d2074433d8f01283e473491a814500e6169c2d6859b0fda3292039d05500021c0c31d8e9b07b6074428e80730612087487b811b17be1cb41c1850a843b027439887c880e70b5c1e090172056316c4218953022a01ca081c05f0a12002ca8880cb020616b429a8d8b189636a46ed846d1d5210f463e410380be0ddc02f85090cf63c04065941f0016))) (q (ReplayFast.packedGroup 6 0xe644c44165873235620a8d44b000104e623784b8826719ec01b8667297653d4a498e2513fa072c8d686e50f121724081856902ae0fb48fa40cb93fa52840e540b580e243a2043c4c90f6225ea03bc47704660f1c8ac405d8b6e4afa026c08b009a01041df80051b82194c2928d271aae36840738303275e524c71287470f2a36041e384730c6901363f5808b000a002475f40419aae0e6c69340098f160e7c6824007856e015c0298a62800b002428487e90116001c002917b08563e1484d80171ce60c9c31d893100b900160048509000a19ec02680090a1211ec003800509ee022c3ca84850082041c03b87350ab2119a03bc7c72342017c03b852280bf44ac89685288083444ca5d94012255001e0048509000a19ec11d805f000e183473982750c761eec22f845721ba147a003c0050012017c09a823b0a12147427b808b0bea021c3ca80b50b22162402081390f7e1cd42ac800715ee236a020c4850f2a43742328d1b0cf617d43e387b112d6181c32687d323fe3c5402086c715ee054205ac7950a12346c33d82230f7e141c8e690ad0c76491ca5c405f84760024002867b01161a0402f90c908be115c230879521a6437420480871dfa15aca5487c71dba041c12787b10c0e1d0a02fc5090cf601363068e7309ae18ec3dd8e292971002627b82a70d02001427b808b223a14542dd952f203e059457b80c10f8200240de8e10803f1aac09940058fd2022c00282f9003e065c026917b002e39cc193805d8f461efca0f805d0b4e15ca02ec3271ce614dc1bb855b0d5614e2026c01f000a19ec09a804d012a021c2e4860c809b022c27b800505f2007c0cb823b00be162426981c9020e147402e80cb0aaa02d40268af720323ebc7fa93312035032e2b082091c3a0bfc5c5405f800a0be433d805f04ea1834739853708ae18ec3dd8e290fbd017e04584f7000a0be400f819702ca04d402f808704461cd457b90190aee111c560401f800a0be433d87e908f6169c00f860d09ae0c9c2e4875b1b4e507c40182e30a49007e17e82f9011613dc002847b0b4e1fa40e8883300be46b4a5d8107283e007c2ac8382803f0be404584f7000a017c17e8833235a52eca0f810703a211ec2d387e90706155496285c9003e473449287bb1fde032a1c1c2091e220e0c55a42fd85f2022c002847b0cf64324955846103f2017c6d38107039252a404382fd00bb1cd42ac855327f6017202fc5c1006e017a17ec08b0cf6001417c84f708f6432495581f908c2369c08394a9010e0bf467480b509b50bf617e8523a94a119e7888b0885fb155405a8af7003d0be600284f7054f022c34085bb2a5e05940cb847a82cb041c80f8f65124a300c07180e51a650106297806b054e1bc402782f8803f40747c490210a46406a002c4f70fd2022c88e8509000a1654233819709a605945a540058a121a042dd850909ee022c00f80050082444a00fd52f003e249480f42f78a7a4542060c2f705fa013406044f781160efa001c00309ee11a229fcacb088b18945ad408b811611145844539809e13ea222c4450d2e0002264c50925c61322297c7b10e3914868a38e0b06a1136e09c84da8993142433d91b509924a1c3a1450387f61612148c513052113e62d3939b2a5d0b7600c829f05b913de3a38cb889a7198c8d340cb8196134a12bc27103f2095c2b5852089e71c2c87444e58cf613242cf92870c2a1edc3a144c98a12455a23dc67b0b3e167491a85690e221d9a215d17b0b09022e000844528460004222808b01910ece5b8862518a10df6901951885af1f6428187c483d318ec31c8f0e8117111400083b308f61a0433d82d70b76142478084f90002111427b868105ae16ec28485a70cf6245c7b983b3072e11ec27287c90f96164408e87b507da18ec31f830d0b0a10ac0e8848d06fa07a4264808b029252a406e815d1052430c335826518c5132611783130ac10df695488330a5d0b5e33d844509ee00041d9837d08f61324230931b09e60b5c396850902363c048ab8243002e465c87a835689e73dcc00089170f9613cc28484fe89e754bc2799057207a14e467244ff8ab613fc2b142d785ae1ec43eb873685af1f1416b86df0c8e1cdc2898709257113fe027950688571424780842b09f31cb408d82430c761f643de82d688573dcc3e487cb0f6a1ec41f6879522da0a44215858489ef0004253844508f61322272cf730f924a6c3d883ed0486046c1868fa889bf0a7c17b420984123c5c10f8f2689b70bfc33d85090ac24e842e0944d2342473226ac6251ba1134e63d88431a8d11163f8800088330fec116440f853a3bcc874401f963a3b5400f92b286fb00043f880c928ea00021bbc5630aba1f5c27d42d78f8a1f2436f82d6867b46a403e84dc85af19ec3e4860b239a144c39b42cb86aa1ba41a740db80620a6c06d42ab86161062148c5c7059645b4035417d8b5a358a09cd11d0f7e1c3c8978610819719ac34388e9218646e465440018002032c06bc7eb168d032e00080cb0fd20c72065c0cb0cf600043f48d1b143627f43cf85750eaa18ec1f685130c15032e09c80cb1aba00043f4817d1b02371c61f8c9b067a20dc86193f103a2035a0bec0cb02fa08766e382018c4636e20bec5051ce647342a3817c8273032c00087e91b8e18945e781ef01af188c275821d1b71) (q (ReplayFast.packedGroup 6 0x5c3f483bc86972b2c5be88551739066e3128b5b10aa34da0a8c0170fd20004a09866b002e1fa4000891706962c040cd85b70a12054425c8be116fa2dc45db81bd106e3aa225cc62519e111ee24f91bc8413082441b4017802e2f7400b800108cf245c223c6251bb510ae48b941e87673114a6e83b2884b142403343f58b6e4e6a1ebc45f111d0d4e3ca87c4802f005c1a5c001122e0ab634091550c5213520cdc7f10265058e3b68e3d1a39042e038824306aa0d4c1868dfd055a01aa00bc5090cf63c0400087f1122e11fc0b1819b0116042c11c80168337058c00087f1122e14242db81510266021c08683b307ae19ac14c834b126e189441c94df1b1d058e000891706b22c04045810b821616b429f410b8cd6194c34388eb10720ecc1ef844f26262e740cd8d36802f483433394931c4a41f4085815724fa058c3268017221e1462033c933218619eca2893f11bde191c03343df95c638f458c43d7893e128463f438991d620e41bdcc771c7a2fd21b2c36501ca039c5fe4365aa6a2b4a193c5ad1595036e6fe80da85bb005416e43238fd60e22157c495055d084e24c832283130e7c0c440418caa084a004c0410286002200fd1e7003d0c5e029837a850b128c14242f98fde25ca171c08b062d09863d783d684370c2410d40bf965602fa111c4a91e310426254810882c3126c49c407d887a098203ac49312b1017e23b9216800b12049a34001800a1fac171800117ba18a46e740018002169c284808700be00dc172855b1cfe1cd403a81612225017e00085a7010e142400282e317ba088c17c85c10f260c9c33191cd236601f43da848500be054217cc087021a12543358299127a212c13386251941088e1718005025e022c1df82f9044640aa17cc00915fd0b8e00287eb000a0be400082e30b52169c5ea8c9f03d220e43128dd1109200dc0c890b718890be61718653000216a40028bd52a5e356c248812f171e368c220836d188a3f8c8db83df1ba10b8e000800505c612542d38087021a0d2c043810d092a0be424a867b18fe19ac14c893f1146189454e8165195232240a38c7686972df417cc66d09e10b8e2d685a7010e04bc0458b27163212540b2866b0412226215bd0b7043e4272108c491092631fa104c933053107a649b88451bde52ac9f893d90f461d6c0e8810d07e9052e0a58c9a837b1284284867b218624cc1338265021a07448da92870eb649a430a40059b82000400285a91b72326c342814a82a3286c4fe81e9237e467a0a5d4dd09cd001629a8dc10cfa169c2d48db9168e04bc28484c9236a16743888592800300043f58004811f0dac400400580021fa40998001179e1fa431484e71b72170433187931f2246cc1934001829600040028151011e00dc62e408f975a124c336868711e6228c54e8d41092619b434388e9218609940e88d1507121e8c0478d4c82a3052c00284930cda00042fa81690d0e23a447588f3218620e4451826503a205441c48ec9153a01cc3d18c11011e304a0b4c6550ca6305a0a8c4930cda2e9c4bf8b650ca60e24343937d11d223ac47990c31072228c13290b728c642740c0806912ea00f40708012800b00040028c7e8297355c000c0010ca2194c0a580371bb5052e3298655189501ce23890b70422545a000c14b092201cc00280010cda1a1c47488f32186228c1328101043212fa047ce73011d0006248866b0d0e23ac47988391146059454e8c7718c6322433d8001028e0ed414e879519523bcc9a8816917e9052e00281510caa194c6ae8c95029630da0a8c073037a19ac34388e921864fc40e88d15093e1524086841d168e36840a886291b71023e2428795079e235c204808f0f8d06f60028c9a82a314242db92e309c901ce0028bcf00e61954329865116d600dc5eb407396fa19b434388f3114605945ce84910cda1a1c47490c304ca07449be810d02020b8c00d93870a262edc5b88d1b0f2a13b2026c5b7236900160a887eb000a054403984950cd653ac045804d16362c2c5908abb088211bc51840738cfa04bc1a58b8f00e606f433e834b183d06f633586550d0e23ac4798839114642dc9a8909d032211044248d4680e719ac5b28ba7174219542388687131223ac47983971072228c1049463091e03745cf8b7f0f2a103a002c1510fd653ac039808b02a200143c58ebe80e7054433e834b056e01cc0de82c18ca6312a0dec1bd181d01ce0a882b705f219f41a582c1283e051c03942c18cd604bc5c78491152a1a1c3b688e911e6110444188a3216212ec1b2844d0582109215bc2f9025e2e3c15b84710caa19ac4c48687073223cc68e88a30707110484e42b788e219540978b8f0cd60adc34385b711d623cc217883911464d4484e84411b590be633e834b16e2195423882f913120dde1cc8b9c85f311c432a812f171e1a0415b85b7085e455215bca9513121d6c1b283670b3e44747cf41519aae05443f4813302a20adca7582f885fb0c0c03b42f98fd2370461f8da11a4e08cc24b83031c7a11dc41b888d078e139c7c88d80856f0544153c7e90912201c273415182a253ac0268b4682a319f41a58c3f02a219546938dc125b238f20a8c2a702a201cc27342a7800204bc955800103f207f403887950002336c127c3b5081d088ea75800482cb12440b24209971a38f45b241bd88de) (ReplayFast.packedGroup 6 0x2a643ca888e888f11fc4a54401922e363a1b4c3af058a10048ca4245853a103c122840c86971e548b590dd0112031c9b6421f8002187c10f8dca8687245c6b2421f922e0eb20fec12d1a62098a0bdd4f5235a52ea0aac12b014605da020c12b02f500060198bdd000200cc01b84468003087c3f5821f03fa00cc0208add0116301c233800102aa09dc5f741558cda124c0aa827b185a22643da90c3216a18940e890f9188d010610f87eb006607f410f8001008209dc32a808b15e231bc24a917c83fb07f43f5821f869600cc6e041fd8066000425c812d171e0d0c25f84ad273207440fc81fd06d2189410f8c4686d330b418483ab00e20e2c60682b921d20da461244bf868611c432a84b9000212b4096939903fa07e45c780330cd612544be84bf043e111a25fc3ab097d12e60198c4b068600cc0208ca486870004019834b186e0d0c64a84ad025a2e3c9cc81f903fa12e410f84c8868730dc32a81310cf613540158d9903a6210c31485a70685135661b86551a3e132423b85c11092385c0c8954889730eac25c44c98c4a36ea25fc309288201c4606875b21d22f342208d708973366424d866b061251040388c0d0eb643a43f28d79130a24da233c46f08e2301a1a5c03306962f72226c7f113f911162d381e8884f2d5ca6d8d32869700cc23342dd8fd62f3a12bc46f08da2c320ffc1ff287d00ce00082770065087e33e823b0b82198c3c9864d236617a4a9086e71dbd08669cc81f903fa01c45c7823b09122f7c1a782dd04ad01562d68404806701540198b7c82f7028c0bd405580aa1fa401980010fd62f3c23f8073a20e2e2a02ac66d0066194c1a5805501160c9c343807301161a0425088030916199c88981970eb6087c7044055806608641a5800100aa23a486193d9021a23cc45184a1173a2f3c6ac846f072e15045c591a517850ef65ce8e3d16e10156019821911d224cc6f787a329561d6c86193d9021a00041d58bab28820e3c22f845706b20c244998def0f4652ac3ad90c327b204349f881d100ce1d34493824323fe015403543598b8e21da1a5c03306960c9c1a583588207040c6d343b3833e065400642198cda194c00086870b4e16a45ea819d82620a22065c39f08de23b2039c8f3114623ac41c80731c7a2acc13d8b6680e72ae45b18449172100ce0198073033a0a9a019c0730fd200cc0458001033a08642458667222653d4a5d880701950e263f58d2686f7480ca6d419d80e61af4000414b894a50ca039c03300e6052c2d68af4829701cc019808b0ca619ac34388f311462bd40a58c9b033a31da0a5c0010066022c329866b0d0e23ac41c837b09161fc48838c6280e700cc03985ad2a5e537422240738ca619b434388e9126652ac3ad90c327b20434019808b00021a041c48073222653d4a0094a1043e00c2039c07302950e2601983598ca619b434388e90fe20d621c2c2c505f50d66212818c837b169c0de952e85cf0b14a62843303a23bfc350421f81aa3b720cec49512ed058649990c327e23f1c0e891b0828f12a48bf403380661fa40a3834b0916201c3f584e68067051c000819d05ce087c32981310cf600cc1c285a70b52327c5d283590a121104335875b250e05842268bcc870b1e8c19142e7833a051c3da803384ba00ca10fc19d043d0ab60918129006106760a3834b0ca60004336819d05ce1a1c2d38ba51a2a074c24c8847110a052c2208155089a109c3d182ac85cf0674336814711d2430c68a8ba4833b19b40a386530002067434385a70f6a0ab6098825d12f60ab20cec19d0926000447488f32186228c85a8a9d03a21ed4a62933d199d0676000834b0f6a3ca466d40bb875e0b1405d94a4828f0d2c0a3819d054f1fac64d419d8002067410cc7eb0cda349c61f8e3d106e430c68a93f11b4207443da94c519b506763f582a6828f0d2c0a3819d19360e2433586530d0e18a42d3837b193e1254104419d833a052a039c66d11d223ac47990c31072228c85a81d100e60ef417387b52679052e314814a828f0d2c10c8c9b17ea125433d865312fa00cc0a38c88843f0d2c64d4219869600043368653070a1a1c31485a70432052c1d984930c5219b4238821f02aa20dc0de8da28297052c6dc42198c521ed425c819d833a0106238821f0082545c41b8219232112e66dc813112f50e1633683ab061223a447588f3218624cc41c88a31a2a12e424990b504ce2a740e88073021a00ac6108c6d1a361e547e38def070a1e8c033874d124e090c4d744b98cda23a48618d151b422eac474421fa16e11c4020821f2a2d0ef62498a9d18510d66098804c8697526400042e791d223ac86188391a2a058a107c1310055067631483b2802f16b45934001802e000448b8bad0c4a35a20cdce3d01d642ba0a8c233107e536a00bc0170002119c5ee4017893e005c3f4800102a2022c1de819b094e0d6448b86b709720e5c0ce8acb17c22e745b883032462017c0868747171e2a645e18077176d067600084a70d6e005c3f489170972022c1ac81070d02083c15691c10f2a07241738c5118521db46078ae3087e06740738f5685cf111489e86251b5a363c21f8954841f1ed415881ff2206072446b85bb05ce083a0cdc1510116066c1a544b98b4e54bc284873509fe47020cdc00102a2022c48b819b00650ef60a8808b0002))))) (q (q (q (ReplayFast.packedGroup 6 0x36c41c38cc107d6037449b80e518ad0b0e05b82911a76315c71e883721860d249f84291a22652eca67831706ee08c210ac03b016e125410a82c30fd232bc14883a3876a0c32148cd6f1a7611bc18183990522315c1d3819a8523533c1488d95074636c421e8e80858702dc16183b5195e0c362bf812f03ca07ac038817283bf196c0ef42c3995e34ec161832b18ad0a4619c9112842b00ec05b83f728960ed415082910fd2315c6b7830d042a36c2148c3f70912512c12d8c571ade0c34257829087ef08d40149113299e0ce41d1cd6f1a7636540738db0867302dc16bc3390459058668d848909d6042c12183e50c76548205ac48905ad02961d18160804f1e5405280b5004e410a1f8cd4f0169009e013830687df196c0759515107621fc406843d078e0fc4a278bc8842b0dcc6ca8795042a3a1c72887550e5e0f4c0354373863a379424493210386379c3bf82d6852336c423880b7076a0a8412582b3254a101c06e8de7032211a414e82911b290c3623880b7076a0a8424482cd09a236541f788371076092c43f87e9063a046c6f2863b0c7a068c130806b04860c343ec874506a21dfc3ad828d07f20fdc25a845306e50fbe24484071d5206446f286630f2613342f685c304850a4633d83dd091e226403382911c2d0a562328294805312541f787e91a76315c6b78303073200a41d3c14b0e8e0e9a1f7cd3b0586315a150c73305420bfa10ac3b5016e08520fec263005e12b409681e503d607f4038838684370eac1628eed07de086a10ac2151d0d0fbe09481231e7e00c216bc3ef05ad13268c080b921b102d61d58309016912de0c890d2885304ac556408f811e41fa020c5b700810e9e50d8d94870f02dc1d7817286ef027ca6a434983a208b2185c5b71c0d0c1e0d481b7006102d605280b4853b0ed414e84f2860b0c2ca3742f988c2117c1da929085070a04141888c85cf450c25e42c39ade38bc6e642a9855200c2152c377179d09be25482c501120e1a125c495106e20e4080917483c338f466c883683130f1c152415d81d63b9c71e414b8cb603ac1258bc881cf0e6421e83c704dd039641c82e680c3004c0f0403b97ce00ec03082c301ce2f745b880e51759047e9908b7c81cb50dc3a387f328722b2c07288451d9a466c5be40e581ca197c41c88c114262edc7c88f3317c2169c2da84cf09c62f52073c7f3286e01841a493f880c350dc3a387f317ba2e740308bad0606515c5b8847703360e6ca1c8aca80c31fcc0a5403b80762e745e78bdd092a180c5db80e716e20ef4a96865b106e20f441c882d113601845d683030732092c12840619266430c32d8603176e1fbc24a865f05f22b2c1cf8cb5049610f41808305060e2f0c5c582c5074e2df40ff8be50cde2df4254839f06b612544cf868d027e2f541ca85ab0eb606240ae87e700c21e8c3d287a7023e0e1c412809d0d8e10a21d3c2c509524fc49ec81d1021a5314661839508b2047217cc603176e1254a0b8b7d27e24f640e8810d074e0e5c5c582f907d3528c5e142f98c062edc5c9843d078e2f9430482f917c10e9e32d8bc9049610f41808bc317160de61d78a3681cf180c5db87ef173a2f7432f823929b254a4a498be10efe1e243a3907d02ae039ca248aca81cf195c24a846f01ce0e7c33b868d0c9a2f542de85ab09c6133c46188c911a6228c43785dd06f212da109c43d04250de61f4833085cf196ca31403b971600ec244865f179e2eb424886030fde09b4a308793176e1f7408d877f17c211b43aa872f074e2dc4a2c837915962df41ce8ecd2186226425b843d05cd0e9e0e182e797860b2604487c880772e2c173865f074e000c5e786030fde51843c98bb702361dfc5f082c90e5e13245b883a7061213a432f87ef023612243ee868d00760d3488944c9874e070c5e181cf0436137c04b42e78fde2e2c244865f0fba1d543ed86e50efe0eaca0b9459179e2dc45be86730c06201c5db8be11d52070c41b8bc32186022425482e686af4e841ab44b98f9a3ae4121403b8eca1cbc164803b1ed9073e18484a9039d0ee61dc86b6890705f459040c78c3e031c0008dde867f4fa43d0874108120cfc89a42e9861e00c2128c46f09223fca10fc47d284903c6a098cf4818f000410f861f0c4a081c48b8de2811b0bbc1288121011a0ba403c845901f203c4063945a87af0f5c54c441f8eb6094a1d6c0091249014e02989fe87072e4c68940838716020c9408bde86970eac0024147861e051a15bc66709060ada111c3cf095608ec5ef830b090245b41a5421f843e12c41118143000212e2111c61f04450ade3ca84bf2a41088e26a84c9043e000411182b703820eb215bc2b7070611bc20f82ae870734641c18c0a8447132410f8001044613240008df10759088e11182b7913620e462a8e3d1a71088e26d8d6d04460adc62a4223906e24cc43087a3044633d226dc1651a711356264821f0002135430f84da848b0ed412244db96ba512c24a866b0ca6136c44c889b1142430c4998839118e1f9434383ad0eb6169c6d78c550f42198c68a90b7195a064409792e70bd9136e6d7838318a9135626480010c3e134467a44c9843e000430f8d930a5a226430f8629126621843d183ad1ba61e4c74a8cf4897f3abc3a091351de5054e25581528973187c00e40998cce53d404c94ba88cf) (q (ReplayFast.packedGroup 6 0x54b415281df17b903e6753923321b202dc71340cda1be529c07c80f30199049e09381b7024e07bc055822684d716b45ee4055a83e311c02a8c0883af34dc1478c50825304a40eb826b16621e54171861716b606ec8218b0884d7075c171812904d635040d6822302fa05a424a8d4d0f521fac55e426b859e09ac0a68c2884d71fac1358d8a859f124417181ad04460b3c62585010eda1fac32982b4859f11c43f5826b098e4ef46d441d783ae2c9c0eb81291662533c5718795090a124425883ad16320c0c23882330fd635645b7889903223a3444642b58f522af20ebc12903ae0ad46a0428f8caa0a3a15ad4cf183e1954682828f892a1fac8be41d78252075c3f584b1051e0ad400e8c29297606d430b8d8e856b0a3c1b78c28851f195485c8d1083af1fac0eb42198606017a0ebc1d7299e0b0460785010809075e32a826b217234ca0a7ccc1167104ce0869230825312c40638bb715962eb42a182dd092212c45ee8001064e194c00e86690c6611bc1918b9d0f52088c5e1412383d64b0208bc673093a0c0c2398e3d106e430c499888d27e24f641e283cb0792074421a87a30fce1d7c3ae8367022d039611792150f9502be0f383e28033043422840158032005410540a3815e028c01840a188be2c1202dc0fb1d7500a667b805b01ca083401483b50f2a410c728840f07a203f407d81c71f224fa43d083b5074a394403883d30142090c167946c80b70c94072802902660c241d5805b1afe36fc1478c3d0cb6048c0158d9f087e0f1c0949411095a1d6c1c581d704323722094cc3d19321b047644123987a04340968c990d824f6202dcd9501ca0a3c014813302460eac184820d025208ec09684ad00b60e2c10c837504c504a66d88441066611b46d8849507b20ee2091c02907560c24244802b024604a40a781cf00e200c41a7829f19ed04ce0998dcc83934efc1ab41c38b6e021a099cd9500520a3c23681331da603941068489074e0db43f4831d1ee637846b78db1195e379462b81c9140a196c1e3812f269e08cc0e182b5106e1dfc44687d906be0d841ae8f7f1efa479c7a3436d9da60db407243a7851e0394221802906660e9a1dccca3068a2fca099c133077204cc0728029092a0a3c657836d0fd20c746f294eb0c36379a099cdcd0942039401481331b2a0db422183338fd20c741994133805203941068d9507ae1fa418e8de50c3604cc6f343d7888611b42508673153a250c03a88991bce0744033845d0a120fe21dcd28519310e9e250836d9bc236541a28c56866708340e483331f62363461343458cb625f2072c02928fa039213acd4f04ea027c038427581ea353c1fd8ce9085201c20d4c4890f9a4434204840b069a06a41828031013e04ac0b942738172463a0c7c3b728f5049ea738d4f063d0336061863b0c7209d4139845f024e0c7c066818e851f512c01442258156030a090c3cf29d207b41778121060e089405b917883370ffc979415d87aa06aca2d4117860611cc0cd815d27b21d2c1478119022e108219fc5651c3a0bfa199c1c9140a3ec2014c029064a373216cc47f0f021e541eb42b188f624da0bac5a702e909e605b822c84df09bc035425189460f3c23f83b908cd07fe18c888c805300a46f041a18c9a171c04e405d8302068400640298962039469d846f00ba315c71e80eb106e20f441c888310d6226c014849503fe36c42208cd5179209443f483971ade04b425682b11b2a1e544fe8a1b0c72421419982790eb2074469287c2856308cc237819907dd07fe69d805d18ae12c40728029092a08ec71e88371266083425581ff1b2a12143ca83cf1d5e43fc25f82b121ba0cfc50d8de71f161fa4337940d26d907fe25880e51c7a20e444d844304a233dc6b780bb03fe37543108de6805334ec62b8e3d106e430c2588caf09262cdc6f380291d924fc46d881d10f6a531467b405d9a7611bc25880e5041a199c245805d195e52ec88994f50322037416c8db108820d143f48e2513fa201c3bf8d95235a076c13181931add0d1616c8db100ba32bc25880e506da379c21d8d950382186c6f242d980ba4a14657405d8916199c69d846f0962039402e8db107b23b243f488451c4a27f4403887d0efe36541a28de480bb12c407282d90fd212c4072848b100e3794712861b1bce524c3c4907d02ae487c02e83f685b3122c3338d3b080e1e54a9083cf05b21d1c2048d6f051a0e9c197c30302ca227c19744079a7636544a18de70f6a19cc237844300ea07444a18de708ba39cc1fccde507ef189c6ea42d9879e1e5416c9402800f122c333949d000d0e9e1cc8d3a861b0a44055830c874702e4116433588be11941e992c886670f142298485066a1f620c9c3030732220443e886b11360ccc0c98138870f048405b8307044903960728de086ef0ebca5141fd87560c240fe4373816e0e8a196c12b006103966e680e519ed0c5e2db89a885871e548868291960a15fc23081e503d6030c038946e84371254196421583ea08b2072c03b042a03949c4821b28960a443f4802718ae36c41b98d948523086c244944b016e315c6d882b3254a03746f383870a56048c14f841881cb0b0c07287e9052232bc69d8c57139a272c131802f1c7a379c31c81d11b6220dc3d489fd1106238c6ca40e5858632bc4e68263005e04b46f381e503d6) (ReplayFast.packedGroup 6 0x34dc3118d2d238232f2012c49d0cda1a0471e8837004a3b720b0cae310aa303a02dc2b30256021c05f803308f20584045818f076e42fc064845f08c20be40d4805b04ea0d520b0c033299e02d432982970d020f7c41b883900ce503c0f4412b817e021c159805f025600cca6787e9016a286c0058af50e8e2fd410c8c768257021c05f805f025602d40458bf515ea31dc2d68372825702fca678032817f000405f8087056605843f4812b036703241db81ba8257022c5ab94cf0856312c3369127025621120b0c087016a000405f82b3299e0584145941e82c3022c5ab866d224e10744228501025720e421340bf80be329205ac7f10f2a02d40dd40878566017c043820700020a9c24e8d1b0fd212143ca89fd1436002c05f8e250f9618fc327907d095e0e2436e806b06061d0423583c50fd608d46e08c3f01d611dc41f8248810f0acc02f8087003a372c6568ddf0ca604943ca94cf18aa11c47178d390496092467a80dd049d04960638be4810f0acc02f81b304b200046a784910f2a0a2c095812505c64434043815b06ea0e5c0b081f307f601c4182437588e21e5488680bf16de12f40c888992086434c8618275216a0c140e8837f21b5056e628862318890496000828b0f2a056c3c58399024a0c4e69b86231a59056e00082590f2a04ac14583470cda353c2488313024a056c2388b6f270e12f40c885a71132226c86990c31072119413390b5049204340e880dd295235841158515015600c20adcc4b181e31142d4815a862719b424883bf0626409c2248b6f0bb22d6a12ccca500020dd45fa8e2f18ee09641458ca9010e188c64f43758ca60e040458af50f1631dc2d6815a86272b8c5308c0e84b319540458af5217231da0d9cc9b000237040d987950516371c09282008367022c5a388551a4d04ae00086810f2a12141c081ad132e199c0d989a10dd2096483e87591f0a46fc2b48edc810f19ec6a78d1b0a1216dc04380b9024a158c0958e7f0626141c03893a124fa3a82092c5090b6e021c05c855d025604949d0830708190dce335844e86db031c5e543618b8219ec28485b70172157427785030ad604942ce435f99360e6463b42c3a8fa0b8a159c0431a8105f61c688368087017c021931b02f9005e00b848282fb05f40ddceb305b105f663f81bb02fa2a64226879520fa18e431e91bf164e1fa434082b3021a16842dd8e050f950ace32a8d0506f64f620becb270cda05f42278d048377483460f404385de017c02181bb0565017632a84930cda23a447590c3107201720ddc4810f2a0d8463f82c3037634f47c8866323020f4c0118293239e1f1a161cb9518fe355c1618c1f06be43fc0c890b7106e430c49990b51bde0d962fe8d6c86bf35349528d6c858719b45ca81690f2a443405f8c1f08e235a46a685410d0e188c2d382c31ab5017685a826700ba42da161c0b90a1239fc2a685628567010c177805f05663a9c9198e27016e53fc0e88b4d03760a2c7c887831bd219ac3f483d10416474463f938b092642d442290c3107222644748c1f0caa11c4a318687097a03742d3835e85670bbc02f82c3056631fa02ec05d28c50ace1b08d5706ca35b460f80bf1a0a358c6a680eb056502fe3ca8485079e54443da8b7b21ba102405f87c686cb185c6b442c3a99e0bba021c05f008631fc16183618fd6355a021c043035a0bba021c2ef00860cc69198ea71c4e4f1c8c0404380860eb41df81071eba0d946258cff01c62c82021c05f18fe0bbc0218d691a0a0efc1d681b30f2a265c53190ff13420a3406e87471d860cc44338d4d27c6422a1afc39702ed0b0e6ab8c1f08922c9a0ecc66d21864f8c85a82672a1246dc0ec803d0019028e051817681432c046ab405f80be028450c8d56856f16b46c5405f80be028450c8d80824f0e6c68840f9877a2f7202fc0a1056e017c5808127058603e41aec3571b9509f66608da080bf286415b80a100be022c00e827d0fd23e441abc6171b8d09f602f808b003a09f41ae8b47093e19546d087a90a6a2af202fc35d075a0d5c3f483891436017c5a34357875a0d745a3849f0cd6349c18194e1089e0d5c41b85a70b5e36844998db919820a6400e435d9432533c61f4357893e0f3ca74919d145204343d182b90fc624ec1b84333818e2f3a15bc0a1018e43f45e7421987360862122c5ad089d017e181874700bd04a630b8be0814302846a08129048a02843f582b7065630a215bcd8b1c5e34441b98cce844b2c14230857f164a51bc1124245814204860638bb6819b16842fb946a8143048409482b705de033426480a11836185c60c40a19ada1fac12284c9066620e485b81910142434a199c9371982185c6a342ef818e2eb215bc1270001091625583cf29d207b495182ef070d077e1cc8c0e824304a4258812103be0b0c111c0c705b9077e09082c32896077c0638b7083bf19541118795018e00045e18be5198224dc5c58839048904860ef87eb056e121409094cf024e0b3c49b886901f2049c3ca94cf160a15fc22f8461296a07ac869828d060e51bc06e83331812185c605433388de0e649ce42cf8eda330462a42b7890a0484582931d08be12dc2488b6f216e0e6441b8d1d25b634e20efc7eb03be1e54063800116e20adc4d091130e8e03745ce94c717ca1db496d886683bf090424884b1018e))) (q (ReplayFast.packedGroup 6 0x330449f88a3091e09120efc27700be09647548837107224cc44d81df0c2e017c142826303da188c137428583de539c33594810f461eac116827981560c7a137c279045a02e46704263891e35240b28d1884b34c7430b8c54833b09dc9428d511b3606749564245960230e2110c399043710f410d41df9602015430b81df04ee2c1498e9285091a36f46918d5305fa36720efc05f139a35f20ecd375029f2ce4158814e836f07b413c822d254602ac1ea8320834311ec956419d9a4211ec6cd417983be307a059c1b7016608ba0b0c27700bd03ae33d81a1072501561ee81610066001414280eb00aa17d402f804306be098491993e9051a1d1c1978c9a81d70f740b0805500be31da02ac3dd000a533c1ee816100660014142805501d61954328819d02f21e0ca0f419d98121e0c9528c0081d70f740b08033000a185c0ce80eb0f063142075c19d07ba0584019828501d6185c02a817987ba0584021849d006619a4002825902f2098c0e882652186212c44c893d02ca09f20cec3dd02c200cc021828501d6185c002819d0f0643fc0c894cb1072226c0b28dc6833b03ac23b83dd02c200cc02182850c2e0c0c02a849d046a0014334819d02f237a413183c503a2225c132419d833a38bc6ed40eb981e0f740b080330c2e001407587831a6d03ae1428d2700aa0f740028161006619a42fa805f03b21a1c2d3824502f237a41319181016e0f441058735010a158a02ac3dd02c200cc2fa8285000a0cc430b822100860eb41df81071eba03ac61c805515bd03ae13780eb16a508861108b1708923022142c3dd02c200cc2fa8281889a18fc3f88a990f2a1f143e587d720fa1d6435d8741050a1ee2137c4391d69098e05b94fe82c30f74002833102c107964bb8af482c30f7400294cf04ee058463b816103ca303a122c617254a345a110cd210c2e348a0f2c3dd000a08840b08fa11a4e076468e865508e211243ca83dd000a05841ad8187106e42dc0c8840d0cda1a1c2d393a11a6e2c6465e8623016e442c69641d989260f74002866d11d223ac861883904ca51cc85b416184ee05845fa827702c207640f2824484c332a430b8cac848b1e546528c9f1c7a08fe41b8c6312661cd428541e58c4632a20ecc16104ee3e8464d405d91d6429402e419da54a366a0b0c16103b231441ee8005044211bc33686510eda1504952868718aa056c2d38501033a2b8a0ecc16106b60f74002822103ca07646d641e587ba0014110835b0c4607640f24221890a030c87f41e58f2a368c6d48e3d19ae20dc39a8933194e1f1a0ecc655092611bc11a8187106e2264a8a94cb2a2e12f418c819121a60f1444a8455127e212c6f7841b2169061e32a844909260764140836282c305846288161090a19443ca8c3f292a2a6422684a50fe2128457186390c7a441c280888f1006152423283cf0eb64d7a0a2cc3b028a30d20b0c66d02c2371ca4a8b5b048a376a0b0c6550cda185c311818702c252546e58db91b8238f441b8839218624cc47593f129561a1c0e8875b0b4e14da0c3c6550cda536c2278837107216b40c381c1888a372a0c3c44d0c7618e470b8dde82c32d1c5ab8b5d089a38f431d86391339051e1c18d22828b16dc1444125a7e200349ec41118292041c9084109873e2fda03ac1dd00e9030e1e7932f060e021e11f8146805f098c0f581e51396190c017812d095a02ac05b80c3030e0882002c049024a031c00282bd05b9001609283dd009202fc1d58005018e021c127827516f902fe05f80c7024a0f74024811105b902fe09283dd009202fc87181090c9218fc1308144817f031c043812505c605840e080be82c3071c334825116fa1a1c0b088e8824b0f74024878704460f7402480870002031c161826f024a2e949528b7c84df1e544d08239090a12a41e7840924021ba413742c3818e0f7402480870f0e093c3348b7d17ba03e45e78b9d16e220dc24990c3253e42d41338b9317160e5c0e8810d07d109be08483cf0f2a12141378a2284eb4a945e1426b8a0e1f1a12cd2a5185d094632a865316d5093e063800117c908861748c0c843311dc32a8246838f0c9c1358ac48377199c3b989a0836711e4883409b87560c242409110810f0f7413b804880b71fc40d940498066017c04380c700921fa45be8917153248343ca84790f02032422f84a3296a437404d88871a164e844af805b1faa0b8478e8fc905ee3f3a024c05f0066021c06380490fe2245c05f8ebd04a102fe30b80be809317d423c87950f0248343f88a99122e117c25194b50192026c86990dd12be3f6c11081c7157e426c02440bf817e2de20d4d2a51771063e39a82fe810f031c16e805f0066021c0638b7d254a2f0c2688b8a82ab16dc0aa408780660acc02f8485010e1e54095849d018e0b74152818f079e43fc2048191051a185c5f08bcf27d22dbc3a3832f16c5063e15282dd093a2dc45e78471097a22640b0d0c317262f0a095c0c716f9021e01980871be2031c0944087810e199c73a8033018e185c0e080bfa54a2ef2043c0330382017c063861716f1016e0ee8bc28067021c16182b300be021c0128cad006634e442a81bb16b900ce6ef8025810e02fc159812b00b61fa40198024816b13ac39b403387fa022a012c0b500660a2ca6787e902c20d4c50d844d0f2a1ec431e91bf004a) (q (ReplayFast.packedGroup 6 0x11e28e804682fb124c0d08dde82c736a46d7817d02c501ee32a866d00aa362c03d8d930d0e16a41b08d88833f015430e819f042606dc05c85b70426124c0dd80bb034233aa0ddcda9253e0e5c0ed8cd6836f124c6e78da303434a7c1cb81e0833f362c6c48e3d106e333c86180bb172635d20bac0450cda046402a8c0f1852312c0ba86530d0e16a4622836118aa4a943b680bb17f5061e44c889b033e06548618839216a099ca3190a50019011600c8045037631dc0c38bf4808b046400c8055191231dc5fa8ca51c7a20e4331889b091e318c64880b7075e0b141bc950123e60e3c22d8311248e01120c3c211253e32920adc3771979051632a865317dd04660ad80191b8e0eec02a8617028a046441c88eb193619b40e08686828b185c311814517d504660d081b681bf430c4998069a3fa4fc2007c471092619b475481a3106e092c5b790c3030e42d41338617074201a400788748027039c2388655092619b411a81650732092c44c8b6f0492430c4998283033e065406f90b504ce1f8c2fe81190026495a073c23501ce064e238848f030e226203ac43d00e9056e0ec941f02b6064c0f48d371d5220dc86190b50c2e188c0e88d3907ea34b20f4c1d9283e056c0c9814303d2376c717821b1ad107a6a0f815b0326124c75481a3106e2dbc8618399216a185c0e8862303d2356c1fa8d6c83d3124c0ad941f0326068c5b783991d5220e444d848f0cda23ac3438837218642d410681430c46185c13381ff072e19b447586870b4e07a40f08dae83270154688866d00aa01ec34385a71b16363c71e8617107207a46c9415b981e507c0c9866d02ea1a1c2d38c5102b6185c1448c5484372a7c2388655092619b41ad821b1132226c8618839216a099c12383b30491086e2498d59091e0e5c6788dad04332fe42328a3683ff01a42d888cb001f208c418800e83b71cd419f407b88e2195402a88e911d6430c41c90b5048e07440c8807b199d05d624988e911e6430c45190b5091e35640e8817483b3006402a8c8903ae32a475486231072226c63b819d091e318c64880bb193d075e00c8bf4839b12545b781a3195106ee1af8c7e836f3aa468441a19c7a08646dd81a31af106760b28c7e83270154614417582f22fec1bb876c80df073411e85e4805f46ec25480af0061006650c823b003205d4017801d0b8219f40f7860d23ba1c5c1f285c100de134a0c1c1b50cca47242f58797244d05d600c948f02ea19fc13b8f8100be060c119825f1a66358c0d08da8830709dc02f867f1f021db412c8a19187d05d633f802f04ee3e0402f8ae304662c6459381a1167904e605e873505f644742b040a18c824322017d2f1005e347401780a100324bc409c8161922e368209cd2f104ee35347178da8814309dc0db876c805f0064050802f0272245c98e8d22827304e40b0843d044e34e209cc01903064c74605402f814219ac0b0849b003204e4119802f04ee05d423d89370fc61e8c53989171b9505d62e7931d0686354a017c6550466126c335843d044e039ca848e0d03fe03746af8687025a00bc0ba4139814200640c18139122e4c7461d4139814205842098019030610f413b819302722264499931d059d064e0c1931d18350286050835b00be330449f88a30326123c5808d26832700640c180a1092e0d6c02f83c7198224dc6db823308e608845808c3e8143330449f88a302c2123c13b80a0824711b410d403f895a08eca5d86670152122c704830f007e11aa00cc0190246065ca7391130916199c70480d5280252ec0d394f504ee08ec02a867f015a1dcc0dd93e520fa46fc3bb90f725ce457c3e341238656006201cc4a708fa00e4a7a83eb063e048a0a7c303073211b421e81930272076c44d877f10d248744d04019848a098c00c8e1b04ee053c33581d71a423544a70844f093e20dc2d385af12660a646da414f84c609dc02f84750032386c1198245033a2c8c58b8b43093e059418180e71136200459c83c50956233200cc263048a006413b814f1432017c23a86551aa23484335849f060653840a88837078a0f1c4998d9b0fc607b425593fe829f09dc02f8263046609140ce8b2316ba076458b401984c61954122819d096211c400e866904de017c00c8495051e09646808d17098e0e740f684ab11322dbca6b8271126606442d7813510c208ac69587a3015e052200cc26f00be098c2388233048a06745918495162e05941cc8303029e226444681ed095653a4438801884df098c122805504de0a3c68782591e0e345a137c245033a015459682591e0e2ce2131cc51048b0674328824504c619ac0b08ea9106e20e449988eb0c2e1a1c31185a704ee104470d81ef04de142414c86110f6a149a137ce1b1b71098e122819d096209dc02f81a3092a0eb45b741ff892a11c411988e911d623cc499883911462184124909d1ab210540ff4245848a098c70d8c3e84c7067450c861700390916335827700be125423684b1033a2b8c60184bd113224cc30b801d0ca218cc2d3829902b5077e6608c2a836f12ac0db419da50a091413b81df16024c740ce4227a9ca117c0f794e70caa46dc0c894b704f2089a0cec23300be06746d58d351aca039c6e1419d8466067412c8d171a8e38bc6d24259998242ec247424584ee017c0ef9285185e091498e8c4c848b) (ReplayFast.packedGroup 6 0x4a9462a86530cda029447486230d0e31142d38288833b002400c8bf4808309cc0208070832700041b6418da74e07220c3c4a9297d06160e3803a813703ec04d4179818e0942012c5f5004905be11e81ce82cb1eb41ac4159862a0022024c3dd009100161ee800480670f74019404387ba010a07ac0f50609031e10680c6820b1ec408241478476147a09cc511039504261cc823681cb1fac2a0401983fa017a004c009122e0062065c47306063bd2058c25f1bb501ee2b58edc803301ec00c800900aa02143f8847f1cb2252c5cd84a5017a440c39a90b301ca0bec97a91a2810b1fc423f80072226527ca49894b17361294761813880f7006400487f10319006600c800928a63acca5d911305ca08c40b5816f045a07cc042855d19bd006600c80091d6633c200cc623003202c40048e591d66123467283a303a22fec33695231d510066004801900f502c600480551d66333a03dceb318c5011685580b925ea08b40c2820a802716ec28d4009801200640098c6b0cda347c32980b1162216b434388e921860a5c67d86810942200c55e93f127b201ec3ad87a303a2043492e81468027015400c8009008a02c40098c9b0cd6122c3338653168e16b434388e911d621f408487470fbe3604065877f08e60f1c1b193e307e5042600c8009002602c433580450ca6042400e948d19362d1c2d6868711d62304474893321861a042c0856727b20564a55410981620114004801919362d1c0d292a511d2032e861800900322d1c6d0807b002102c600994bb222608c4a4782e50012371c0658200808b3704004c18702f20594084866d0162011447988a3091e0022022c6530d0e16b458c400991e6228c474893302f211b40b28109016200240224187816234ca0bcc1650212124c33680b100aa1a046868b0d0ca616b49be8687021a23a48618933216a26d443081d10eb61e8c0bc925d003905e6084866d00aa02c4686865302ca2c342d6868711d2430c85a82970566077403d8d0682cb004c88994bb0462523c17280cb002602c4a478312821319ac058801918de059457385ad00aa319c23686530d0e23cc451848f098e31a4632849500362af454a8397021105960098019016205940c38c7282cb0064a47861718e1032e04f830a816305e40ce81930162004c02a80cb1662032c32984930cda059444c88a12186231c85a82670d0e074408684f882cb05942478b27161213145d2419d832605e400c849503ca228446381a515e9064e00994bb222608c404f80b101e653d420c41798162004c18d8013016205e40c3866d068e2d5c13d8405037a22620c3d4bb29ea444c079823107f6027c116417980323292058c0b10032004c3358143003a05e413d889921862e4c237839f11da31245d2807b1ac505e624a89771142231c0d28ca4816305e4058801d02fb185c5ad410982122c52058c0b102f3523c009417582020592058c0b1002619ac17294bb222608c404f817505aa378c0bc86870c46169c7038dd282f311bc2a08ba5067233d20bac09f254a0b5c5d2415b8c2e376a080c0df1131039e06f88e881630064130407b8942018a022c49300aa095c47488f30a82228c58784bd072e040466c8b0a8013124c25e8397001232f40228d1c802702c403d8013021a00640738131193619b46ab849d04ce211441c815a82c719b432a85490d0e1274475883905663aa46a8415d8ca60a5a058cc3f00f7058c0ae807b0cda004c086849304ce430c44c8845107242dc0c8822f08e212f42248055075a2c2459880b11d52123c04b8b5b02322cf20b1c01918ee057403d8655003212548be8af482bb01ec009810d02ba04c4336849304ce2114861889902ea20e432a937d02c63aa469b8663107242dc0c8865528c61e4c2f685bd1a6615bca784175907238f40b28d6282c70154688415d803231dc00c801300f604c40ce889b107238f4652411983ce0572084c7a3083d01ee009810d00aa01ec0eb866d0926099c861884b113224f408c8ad117fe11b424784bd18020e5c601804502110466249846f04f62b3c0b28d592a2e2b545698397087a011456b407b83ae19b4009810d0926099c861889900aa30a423684bd026205e2022d4ab0eb609a2009c019008a004c03d80e79a4e326c3368b470a6a113a034c937108a01a203dcc3f002701ec0098019051e112463b4013823201ec0228b1900aa2cc40738013072e0eb458482191679004e249866d08e219541198b6f097a004c0c341198032011457a407b803201ec5fa8c0f08de0e7c4768c4a80f701145714047a6fa19741b38a94803f4b9c00f9286808b011c3368045023201ec32a8d271b8238f441b8839218624cc47586870b5236e41b080691b95056e6938e3d1b8102de0f8822a80f7011461f40478032326c022c119008a011c03d815b1a0a11c432a866d049642dca31819101ba34cc65e80b702c634e41b0838d054634b20b1c471092619b430e8d2d0b6e0a4c0bb81d1072e0b9a0adc119008a011c03d805502b6358c71e8837218624cc1c690b506ca21820adce2f0026362a03dcc1f181e059444c90c3216a24cc1c688610bfa3152023c045023205d4023807b1a720154688835b032634740fa815a80f70154688861d042634b468e80bb1979011e0cf807b06b6064c0b1817d03ea0ddc0238361036d)))) (q (q (ReplayFast.packedGroup 6 0x4bc063800d04b2009c5ee85a701ea04bc2d48bc300562f52013c49508da08cc00080c70d0e262447488eb11e620e44518249048e0abc06e83e1171622540cf8301004e0d3c255829f05e100f63ad80cc805712ac13881fb03ee01c4051402797522e8c12c8ba0803f003402480012976008409791d50afd006600693330666023400080c7222652ec06e819100322ea45cc814f177d00660069333066602340638bad054a048c5e14015861200ac041400f8092017c5b9400d801251f40048015075604c407a800f001a006405c85b702ee03ec1ae83fb27350066006801f007a1e540048015004e006433680a50caa1a1c47489332186083c1d5813101ea0c242508803036e3f1c3ad845f296a249c86992c7060e548404f834d02e500f600c866d014a19540068015003e1a1c4758839001e0d6c12081430682188c475883911d2430c32a8a6b1b7635ec2259519032a03a4092400f80120054107800f0b9e003400c8161254a070200ac03d002a003400c80a500ba20dc6e386171d5200cc6c0405d884a037c6e5403d802a00f40044041a54a366201ec5b701ea02e424484cd0eaa06ec0dc81ab00fe0674286859f1626158a00ac0190942003c006866d014a19540048489003e1a1c0b18abd10060054474810d0f461d6c33d80671c2e430c72d81050a2a171c30292e7021605c4116401f9b8216a46dc4015801e003400c866d014a195434388e91266005413e8dca802b0064052866d0caa1a1c47490c327e2128455e80090912003403282951c3e06346e38dc11b72372c27186012075003e0068009085e36e430e8dca801b0064006801500120eac09880a50caa003c05c85b702ee03740c79463106e24cc5d58e7d2659003e004820f014a11c432a801f001204c41ad80f5014a19b432a8159041a050c007803d00821a1c2d389410a2a01743118d8880bb026c6a780308083124c238823300b900f630b86231ba5007e3368dad1bb6374407281e2802b003400c8009075604c407a80a50caa005405c85b702ee0374a318837218624cc85a81d1052601fc2868e7d0b3d005600483ab03b1003600c8493014a11c4336865502b208340a1800d002a00f400f839716de12f444c889b218620e485a826728c6074408683f501be01042b78dde8083037ca7885d31bc5007e05285a7028608340ac803d017200240c7801f008200cc30b8cf080830294238824b008242dc6ed81a31b1501062d38493014a11c433686550496518c85b80dd0ade05dc0868267108a53c42e98cf0807b00f401986170c3a374201ec03d0b52188c6ed403d9ba2003c6c4401f8566003c6b44015801200342d3848909260294238866d099a1e4c3318015072e2dbc25e8191113217b48618b1f003d0056004800d0b4e033c00a81bb0356010200ac009091213343aa87570f26169c12d81a10b8a170c00f819d00d6043405581b91cae08ac0e387a3002a1f1c8f182cd29ed003605281430cda195434388eb107242dca31803d11d2430c85a818126fa11c40238a3b0019063e150818f22160a7c27d40cf892619b4052800909121334424842f0eae1d540c881ab01720fb485b8b6f235e20dc1cb80712186293200cc019193607241cb80a500120eac00c849516de064406785a7039e06ec0e681bc8377122426687930cc617bc2f684ef0b8a067400f40cf814a07241cb84c2803300240e48397014a00640dd931d0b4e075c1ae81c9001215fc0dd817103d603d406741d788ea19544c441c9839204c418b81d700120c3464981db0c46325a0edc0090392076609880f5061212240e38793063a198c266852100fe068425c85170eca43da0ebc1c903ae029432a80b9026216dc0bb80dd28c620e444d8009061a00241078c91091e32240138c6283af19ac0e481d7014a1954004830d039e1a1c4758839216e0644a3180dd02620c24244820f05960d540ec833521a5076664488f3114623ac41c8ea9091e32320ebc66b0012072418681d7014a195405c81310b6e05dc06e9463106e24cc0048489041e133424a834d031e4cb43ad89b483af029400483090caa073c34388eb107242dc0c881c683930724004830d193507263358009061a07240eb85b7014a07640dec1bd004a09820ecc495195209841048ea883af029432a81cf28f202944758839001242dc0c8865528c603746548ea918c60a740de41c9814a002418687930cc6072411f85b701721954a3190b701ba06440bb85ef0bda13bc2e2819c839300241868495014a19548c081bd0cd6072434381cf994a16a464f41c9801211c411988e911d623cc41c88a3216e12ec0c883e1038e0c0444641c789121e4c29085ee8383371c1b08dca837b006464441bb852203ec11241b78cd6195484641a18cc60f6c2f6419f893e48a20cec0f506590296004947d014903be2e48502814b0024a258c3f033a2fd405282c10012124c336846d033e307c02385a7189616a462281a101de31520d0c46d008e16a462284890cda01d430b876d18a2198c266879304da1d545fd80891d29067e336846d1896067c34385a70b5204c41078c450eda0a2403a8c54833f23a40728bab0ed906760529285263a1db412c8c54814b06746148c4b014a00cc952876d0f06185c62840a580120eac04d834b0eda4a9462a83f11a9e0a2c1568c510eda) (q (ReplayFast.packedGroup 6 0xac3f48025057a06cc16c402580560064012931b050100ae0158a1900323222015c00b00560b8c30b8019080100ae3f4802b003211fc8838cce805700ac00c8120805700b401580190566049c48b800b010a444c06e952f084500b60158019056646e44228839003230a4a708d10805700640058b3080331fa4016800b00320e240458207063a185c02d4019805a088c016804d054e0c543f48049007200ac3338e2529760064a7a9113008b069c11d867f015a0ca415f80d50ee500e60248045005a013415384730fd219543f580651b420f1c24d81510606355c4e6820706ba18743c9803880cb1fac022802d009a0a9c18a800b0a6a3c1ca7483ad026501763878436809b0c5401683dd0fd20114026848b1c4a001c403878900b601243f58dc105ca188c42a8db91aae02f439a915d0ac21f241c2850908c5016e01687eb1b8d0136022802d0056538441b90c3009a188c02487eb27e236e405e8348809b0114016802b29c220dc86191b90fd201243f593d927e2355c6e3810d03a2201ca59845708b608b417982eb0715012601687eb19b50116016803d8016035a016c0c7005a00f4000861717c900f648b8be1005b0f7400587e90d0211fc0168c050cce524c88980c91caa02142dd921f1c123b5c83e940101aa483a016cfa1005a002c01e89171432314460f8bf51896215430b82e3181d00f6016847f0016245c50c8045007a01340248c76809b3aa441b90c323720124682403d8cd635a46ed8a13106e430c01e4045808a013430b862318fe327c6528cad0606127c03b853b19210136a70883721861fa48dc86230c2e4f649f88d5b1ada04340e885091ce6161426b863b02390116a708837218619ac6b4803da24e32a2016c00b122e00f41ee87e9005a032472a80850a1d00b6005847f0fd200b48838b08805b002c5718917007a00b402280498c2e0b8a022c00b163100b6223800b14322bd448b803d1d5220dc23a8235164e00b459e403d80162d6a00cc255036a532422b822f2166474c0508018802b10f400a402d8606172a013c6652355007e2d68ca4802b11b49da400b80161fa4a09801f001600543f480c9076200cc667401f803e0004005801f0fd203240138e59091a28642158c630cd62fec0168171045a08bc0e8819106fa0992016c00b003e1fa40648027286211fc9fa8ce917f628643358c63085639642468917080600b4a8c88372186099401e841719ad00f6342900e805b068c6784027a9ea444c079816b0831007e00580150fd203c2005c7eb004e00543f4801f1b0200cc7c887951436002c6e387cb0262491c311804d1b71007e11180270fd2007c015802d063a371c98e82a70cd63aa441b90c3007a13ac08d863b0b0a087201ec1d103ea099424c8da0805b009c3f4802d0cc61e4c94685c106c2501a016c02d1b82007c0158389004e273415381311c7a20dc86193f103a20fd410e402d8712007c6e080270fd230fc01682a7094238f441b90c30cd6099c08681c3043a198c3c99409251900b698e8026803f009c3f482390cce3894a4994f5222652ec0b387910f12055c0d38231013e0b5c00f82ad01d5009e00a8206803f08e4016848b1c4a524c88994bb095e066a00ac7e9004e50c43f587e9004e007c18e880708b609dc1538389002a00ac6e08e3d106e430c5c98da1079a336a015c7eb187d009e0158049004e00f45db861b080100f6013847f0fd24fd40138917018e0054015803d004e2f0c5f08b01023d00f65b8861b18a100ae3f48027286a1fa40139413002a17d4015805f122e016c20080450c323622015ca1917f6245c6318cf12642335a013c7eb06661fac00a85f50fd230fc6ab80271b424bc464d802b1b023e441ae4039a38236e2015c23314ea1fa41ab831d100e349c22b81171b81009e00a8c3f0466355c3f48497004e326c5c988450c2e371c7c8831d1b0246f469340278fd22c1422b880706ad00563f48027018e0054a098b8a802b1fa4a4980272896199c41780dd09161d1c00a8039299e4fd4a0980c9293e0e5c2468c63046a333c6638cbd0196335a013c223291e007e3f583568033060ca6440158fd61fa424580c7043e0b7412a8356801f003c063800d049e09d4223800d018e2f3c00680c717ba00540068005018e2edc0068001018e2f9400792a50032037c329800f0cda031c00688e90d0e2e942d48b8b01762f5200cc1310056003c95280c7001a083c5e140158032199c00784a1001a031c5e78bdd001a093c002800f018e194c00a817502422e7423680fd050e03d430b804717c216a406f807917aa226410181548033003400780c7049e2f3c00c82ef02ea2e7200cc00d018e2dc40bc8bdd002a11c4006824f001e031c023824b0c2e169c2d4824717c22f540c881ba802b0034177400f801a031c5be8b01001a031c5be8277001a031c00780150032007a00ac00d018e2df40068005018e009c5db800d018e2f3c0068001018e2f9400a812d005719a400680c701f2096441b8bc312660da45c54015875612b4096823b001a000400a892a804f031c006800f179e0034063802700560a945d64027801a031c5e78027072e00ae00680c708da2dc411981790cd6093c00d8495025e19fc2d384bd113224cc430803d0fc9009e063800d049e2f3c00680c716e205e4244866901ea) (ReplayFast.packedGroup 6 0xe00080191851000600187f1002211fc883801b122e000434084d880370094001c00b001e006c0018027005e009c005861f04b22f0a013c00b002e0964013802d04be36a2016c00b04b22cf200dc0030036064c008800b0c3e09dc01a401b8006006c008801704ee002c016825f0082011a016cb33254a2bb200dc01915b2006c5b3861f0091006e00c800b002e077c49e88c7034a30da001c00b001e010c32a800b007a013424a897d0006125432a866b001600b40c294d68007010c01e804d009e198c32a800b092a25f4244826d099a06143aa8a95003602243ad83970005013e32a800b092a25f40278053034600b45b74053958e0a3c5cb404f82520b8a026c333007b010c32a80110952002c004801709120c2430e804d009e198c266879304da1d54044919304d6090ca9782d3007a01c464f404f802e185c00580b116b501360058009002e1874244804d0cc613343c9826d0eaa02248c9826b1b7101361ab80168087002c00780428093000461d40438086005c01740438032187c5b8861d0c2e0064005800918a212243318793099a09b43aa8089232609ac622402f80020072015c7a305a61e4c03684cc804f002c12c876c8007002c06380190022094c0018b611706097c55b4003830e0b4c254800b001202bc244830900064584121835500a60d42012c47f0022129400580090752132a00cc0c70032050c015839100860094002800b030a009c0178653176209645dd402f892a002c55e87a91785009e0128019028606140218005004e00b45db80690035009e01780250032050c0c2802b0722010c24a80050022002c024802d176e11b400d84bd0ca6009c5bb4049a22612a40b7829b1b4e0b443c9935b21822df2021c025091600445e787f100e500d60d48b74805f00d4008402580320094017804900861254008800b0012024c00f804d0ca613845a68c84809b004400580090126005c55e87a9035a3202024c0430962005c008800b0012024c0a18259005e019a023c00b192a54343e781a48087004400580090126011c00f802f0085011e32984e1180a3252021c0170cd20044005800901261a1c47489330bc65432012c019005e005c00592a5004a194c6d4402780160402012c01700164a945d28025001600240a182390022009c02190e3056d010e00884a9002e08d4334800b00120c240458681152a0c8c9be86870eb61e8c08688e9072a430c16882d327e207442ff88dd015e159c09b80130086036a013c143004a0044254800b0942005c0048309004e00f42d6815a807b00440058a9526fa006c3ad810d288900be01e8010804b005c00592a5174a005c250800b0cd2004400483090286022c34084a9004a14d43438549157a200c474810d0f461d6c8618bc127e20b4416981d1026e004c057802f008705240d8822a807b199c0058009007309b401e4025875231e200cc019159600440058009004a024c00b866704da06b457492a5007a2ca2013c00b0012121c01380f71bee06d43328011023200bc2a587a3016e2af4053952e804b002c004866728ee09b401c800b0012005c008809304b2009401e8aea804b005c00580090022009441c825900d600f609b86670612121c11c84a902de45845ef854b013a0b4409e816c8073002c0049477168d005e0058009001a0b8a008c0c7002e28640084017808e01240218169028619ac021801100be002c00b868711d620e401e80388093010c005800f164d011e0218011009a2eb2021c0c7002228640278043009e0124023407183da10da023c14300160024171849f0cd6004402f8071008e096444c88a11266231c3f181a50c3a1e8c005800905c6185c6d48ddb1b9e12243318793095607b44d384fd100d01c6008805f001630fc12f8dc0809f013c005800f00e1013e005800d00120b8c008805f168e096459e94e9027604d430b8b5b0f26046403f822f012a013c2f740498022321c0088049009a010e0a1866b0022017c5e78185008601a63298bdc80930064008800b009201c2021c00b09220712008c019002100ce0058bef17d216b415a4025801601a2008c077006600ac656800b0086007c63f849f194a194c55e87a91922069447988a311d2430c09587830022322412f802480ef00cc01582608023002c0048c7f035a51dc6448011008f11b4263404395ea00ce0238043006601dc002800b02ba185c952800b00aa12046d48fd11bb501de023800b00664a9459e83cf000a01542408d3d02f9011e02380771ac60acc015800b04be01e41c88c1a80f3002c07381a480ef00ac08a800b02ba031c72b8ddf17ba1e8c3d486170c3a00246d48ddb1b9e122440387930cc6464c27e4047964e011c5a38917005605f45ae404796ae002c0388009091200ac5ae8653254a2cc42368617008e2d6ca9784cd0f261d5459e875701123a545844071818e2b2a035c76d167a24846d0406780161db46488b3d08923682032c481010e030c1e792ed265e0aa202dc39f18ed01360058049829a002201ecc1f23b2358a01ccc1508ea0502016cacb073e2e72015c00b0002022c00440258016312c5718c1f02ba2fd200cc00f00171fac012800b005600646c080bf0fd23e446e3802d272e188c3ca83571b72007417180b32382353c08881070786025c788402d8c2e00ca015c03d004b))) (q (ReplayFast.packedGroup 6 0x3c0cc800308863ec430d805900ae01448168ff71ebe038c7214027842e3f32011c4b1010d0056012800f01060054010c443010d005601a8025001e066410680631f623c9c02591c71f9a0754176805e80030054a5d8000802b00f425684ab002a00dc0a1802900760084011923f0002321c01f83c100f6050c0138f3d0072010201fc043007a12b4255803f223a005401b8143005200ec0108023247e000417d80c100ae072c6438143077e14143d54043807a12b4255803f223a144c00a8037028600a401d8021004648fc22f8001190e010c04187c102ca0f9c27680b5000e0bd2021c1f91b4d00fe01d8001005200540bd80010076199c01480150cfa18343238102804700f422b8015005200ec7448001006e050c04186670046382201ec099000100ee000867d037e06bc04a8665049a3a9201cc091009d000600d803701061fa400a8001007253ac01d813f007a000c03b8345006900f60428036807700d401b8083007219f400a87e9000243242468345010d00e6a75803701061fa43f8802900d2012400a8001006e09dc02d8077086100de00f808a805b007c009402b803e00aa014c01f004a004a013c0790085005616394e703de08b4114804b026a03142e4933f0b32036409d836f263a13aca7282df29d6273470d8027009a011c01f804900d60e7421e846d002a3a04804903311320dac2e5402783de539c11682290096051c327819129d64c744e68e1b004e01d4033803900d9009ea7381ef0452036498e822d0096051c327819129d6273470d8027007a020401591b6804f07bc11682290096539c09a80c501de4c74013803b0059009ea7381ef045a08a40258135018a03bc06c813b00fe0dbc98e867d0ffa05fca7284eb05be53ac70d820d04b617d401b827f057613d401d8065004e01c401484e31eea3f9c07080e900c100eea7381ef045a08a4025931d028e193c0c8803b007311c401580388077386c0014039a0a2131a01bc4f5201e14cc8054023806e1414333867f1ce614240fc80ff1e02298c01181388037517c01c401380261fbc009865f00363fc457a401b8036511c009401b80261fbc009865f0112006c59e8b47087a062401d401b811a2b8c044823512da006c5ad8807063a116422b8b1916ae0f7c08b883716122c9c8618cb31985006e009865f011a2b8c0448ea9106e430c9f893d903a2043402e8b191612006c049833b164d024e0468ae3168e124c044830302962d5a02ec11b04da1acc3d9805d05910236046800515950236044808d168e022c5ae89430c361fa45ad862116122d443c991c0811b022c5ae89170c362d6a045ca470025022600786030025021e3f787f1000501f60e9807c810b1fc4041403ba83a2d72015c7e90106004a007c00f0cbe00aa000c0010075020e00080ec8103000469f407b80021d4203cc001198901de0008ed280eb000459d407380022aaa038c00116a901b60008d4a80d700046184069800235ca033c0011b3d01960008b5880c700046f3405f800232ba02dc0011afd01560008be680a7000469d404f80022e22026c001187901260008c26808f00045704045800233da021c001160d01060008ce2807f000460e403d8002355201cc0011bc100d60008c56806700046f24031800236c2017c0011ba900b60008b4e805750ec00087ef1b2900a6068815f0c61009e0008b45167610f459740258002034a00fc001005100160088001000a0e44333866116bd004600880050722199c3308002802300141c882db002200040028391032e539c24a848b0cce03b400f87e911323824499807b0eb652ac657401f800203b43f489771a75006e1cb94a30759004600283910a0a00141c88011085a04dc72d83fb09ba00c2008c0050722141400283910102004419e9112802300141c8842d090e0aac1fd8611066e14c42608515002100660008efa802306c40d380da800b533c00294570fde00160008d9500223e84002401180060014008801b007e000400980ed0fd2006402d8123191d00660008018803700040028093195e000400180110033004c07687e908da19bc03a8db0802300040018005015200440098caf002f000407687e9092a018c44c827b1a75004e0008b5e802300143338038800b51fc00294cf001f00046ca400d8ce23122002c005058e00142fa800d2226122c3338e0901aa3b5ca0094bb034e53d4a4782390cfe011432689a10eee173483e87c723ce3814009400d829a0016002947f001700046b74005a8fe00040028caf000219bc2368b5f000203b43f48c48800b0014a1e8005001300041924005a8fe000e6e68001802209dc001800f0016000402a800500220af400680090caa005c00c801b003e019c3d483228037002c0008005001a2bd200cc001000a005c005800d00aa004415e804715d9003e0058001000a003402a8011057a005c952800900cd000e0008005002e002c006805500220af400c800f17d62b340018495028a00ca007c0010016001400b92a50eda0026000800500160154008800382de0192000c00b001e000409080030036005c334800b0caa009400082b70d0e23a44998009198235d200dc0011661002600580090022009c783801a804f122400884a912660c240058def00562f02012c0011b1e00043128617002e2eda00dc0011911) (q (ReplayFast.packedGroup 4 0x17c006800308da001c02a8005006200ac1ec4001801a000c23680050062001c02a80830fd200041ec805e8003001c02a80050062003404187e90001003e0068003000a00c400380550022003c02f4011801a0014018800700aa01f41ce802c801f00ac000c43b0002018a006c029001d001e00f80130106008c0098025001e020c3f480050062126c0018011087a00d4782801a800b007c00980090006001c02f802b0052003c236800500c600340058017040a0112002c009003e00a400a800503ea19ec3da8945042a14c46fa8337009601ba00ac029001e00ac0048003000e017c2498055003e250c00e8019006a1ed400a4019868a006a00ac05504ba00cc313817b1ce600ba003c00726ea0152003c007250a004ca758014800f4a1400984ab005600a40078c8700060044236849500aa110c54e8899113624cc13b800b003200041c8866f179a52043d1800708660f140138021077d009e762808e800f4a140158c8700061254014800f0026004402a8a9d113224cc13b800b00020e4433794810f4a110c2368bcd0ebe1d7400c887100e60ae40108053077e001c181810920ee0dc40878113031500860a9861b006500561068035010600940078199002a00dc0108027004a12ca010c021001d00de00a80910106018c0118035004a) (ReplayFast.packedGroup 1 0x1c00080030009000633b8000800f1fbc00040058d220002001c65f00030024006800700aa0014018800f001600040098003005610ec98f80628007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41041 : (runProg 6 (evenMask 217) (s41041,get4 s41041 0) p41041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h56 h63 h80 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s41041 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3323,(R (R Z7408 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z559,(R (R Z4280 u20 20) u102 102),Z559,Z559⟩,⟨Z1350,Z5090,Z1350,Z1350⟩,⟨Z2209,Z6006,Z2209,Z2209⟩⟩,⟨⟨(R u65 Z127 65),Z3568,Z7576,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4556 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1531 93),Z5235,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R (R (R Z6305 u16 16) u80 80) u92 92),Z2435,Z2435⟩⟩,⟨⟨Z294,Z3797,Z294,Z294⟩,⟨Z1042,(R Z4789 u20 20),Z1042,Z1042⟩,⟨(R Z1787 u39 39),Z5424,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2588 49),Z6654,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4066,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1186,(R Z4942 u20 20),Z1186,Z1186⟩,⟨Z1948,(R (R Z5604 u56 56) u120 120),Z1948,Z1948⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7053 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3378,(R (R Z7428 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u44 Z585 44),Z4350,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1376,Z5115,Z1376,Z1376⟩,⟨(R u44 Z2251 44),Z6070,(R u44 Z2251 44),(R u44 Z2251 44)⟩⟩,⟨⟨Z173,Z3618,Z7740,Z173⟩,⟨Z922,(R (R Z4659 u56 56) u120 120),Z922,Z922⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5278 u102 102),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2496 49),(R Z6358 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z328,Z3850,Z328,Z328⟩,⟨Z1107,(R Z4817 u102 102),Z1107,Z1107⟩,⟨(R u44 Z1820 44),Z5457,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6778,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z477,(R (R Z4106 u56 56) u120 120),Z477,Z477⟩,⟨(R (R Z1224 u20 20) u56 56),Z4967,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u103 Z2027 103),(R (R Z5659 u56 56) u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u126 Z2991 126),(R Z7120 u92 92),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,(R (R Z7449 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z671,(R (R Z4408 u56 56) u120 120),Z671,Z671⟩,⟨Z1419,(R Z5148 u102 102),Z1419,Z1419⟩,⟨(R u109 Z2318 109),Z6138,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z189,Z3672,Z189,Z189⟩,⟨(R Z960 u20 20),Z4740,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1632 u16 16),(R Z5330 u20 20),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2518 113),Z6438,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z347,Z3887,Z347,Z347⟩,⟨Z1131,(R Z4850 u102 102),Z1131,Z1131⟩,⟨(R u44 Z1836 44),(R (R Z5517 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2714 113),(R Z6838 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z504,(R Z4156 u102 102),Z504,Z504⟩,⟨(R Z1252 u120 120),Z4997,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u109 Z2110 109),(R (R (R Z5721 u56 56) u102 102) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3089 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3503,(R (R Z7467 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z745 u16 16),(R (R Z4498 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5203 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),Z6218,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z256,Z3738,Z256,Z256⟩,⟨Z1016,Z4763,Z1016,Z1016⟩,⟨Z1712,(R Z5376 u20 20),Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z6546,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z382,(R Z4016 u102 102),Z382,Z382⟩,⟨Z1152,(R Z4905 u20 20),Z1152,Z1152⟩,⟨(R Z1868 u108 108),(R Z5554 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6936 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z534,Z4211,Z534,Z534⟩,⟨Z1310,(R (R Z5038 u56 56) u120 120),Z1310,Z1310⟩,⟨Z2171,(R (R (R Z5807 u56 56) u102 102) u120 120),Z2171,Z2171⟩,⟨(R u63 (R Z3232 u61 61) 63),(R Z7332 u92 92),(R u63 (R Z3232 u61 61) 63),(R u63 (R Z3232 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R (R (R Z7412 u16 16) u80 80) u92 92),(R u1 Z9 1)⟩,⟨Z563,(R (R (R Z4300 u20 20) u56 56) u120 120),Z563,Z563⟩,⟨(R Z1355 u92 92),Z5095,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2235,Z6022,Z2235,Z2235⟩⟩,⟨⟨Z139,Z3582,Z7611,Z139⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4595 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5243 u56 56) u120 120),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2469,(R (R Z6314 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R Z298 u102 102),Z3811,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1070 93),(R (R (R Z4795 u20 20) u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1796 103),Z5432,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2602 113),Z6674,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4074,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1194,(R Z4947 u20 20),Z1194,Z1194⟩,⟨(R u103 Z2007 103),(R (R Z5613 u56 56) u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7070 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3392,(R (R Z7432 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z4356 u56 56) u120 120),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1400,(R (R Z5123 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u44 Z2260 44),Z6090,(R u44 Z2260 44),(R u44 Z2260 44)⟩⟩,⟨⟨Z177,Z3633,Z7795,Z177⟩,⟨Z926,(R (R Z4680 u56 56) u120 120),Z926,Z926⟩,⟨(R u93 Z1590 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6382,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z332,Z3857,Z332,Z332⟩,⟨Z1113,Z4826,Z1113,Z1113⟩,⟨Z1824,(R Z5464 u102 102),Z1824,Z1824⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z6783 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z488,Z4124,Z488,Z488⟩,⟨Z1229,Z4973,Z1229,Z1229⟩,⟨Z2041,(R (R (R Z5676 u56 56) u102 102) u120 120),Z2041,Z2041⟩,⟨(R u63 Z3018 63),Z7180,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,(R (R Z7453 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z695 u16 16),Z4430,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5160 u102 102),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2324 109),Z6158,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z193,Z3679,Z193,Z193⟩,⟨Z969,Z4745,Z969,Z969⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5342 u20 20),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2523 49),Z6458,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z357,Z3980,Z357,Z357⟩,⟨Z1137,(R Z4859 u102 102),Z1137,Z1137⟩,⟨Z1847,Z5526,Z1847,Z1847⟩,⟨Z2744,Z6848,Z2744,Z2744⟩⟩,⟨⟨Z508,Z4167,Z508,Z508⟩,⟨(R u29 Z1260 29),Z5005,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2122 109),Z5738,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R Z7294 u16 16) u80 80),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3528,(R (R Z7481 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z749 u16 16),(R Z4519 u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1496 93),Z5210,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),Z6242,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z265,Z3758,Z265,Z265⟩,⟨Z1022,Z4771,Z1022,Z1022⟩,⟨Z1735,(R (R Z5385 u20 20) u102 102),Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z6562,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z389,Z4028,Z389,Z389⟩,⟨Z1160,Z4911,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5568 u56 56) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2893,(R (R Z6941 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z542,Z4231,Z542,Z542⟩,⟨Z1321,Z5061,Z1321,Z1321⟩,⟨(R Z2183 u108 108),Z5954,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3264,(R Z7345 u92 92),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3351,(R (R Z7419 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z568,Z4319,Z568,Z568⟩,⟨(R Z1359 u92 92),Z5102,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2239 u108 108),Z6038,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z159,Z3594,(R Z7642 u92 92),Z159⟩,⟨Z901,(R (R (R Z4606 u56 56) u102 102) u120 120),Z901,Z901⟩,⟨(R u29 Z1555 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6333 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z305,Z3821,Z305,Z305⟩,⟨(R u93 Z1083 93),Z4802,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1800,(R (R Z5439 u56 56) u120 120),Z1800,Z1800⟩,⟨(R u113 Z2612 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z459,Z4083,Z459,Z459⟩,⟨Z1198,Z4955,Z1198,Z1198⟩,⟨(R u103 Z2013 103),Z5638,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7076 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3422,(R (R (R Z7436 u16 16) u80 80) u92 92),(R u65 Z34 65)⟩,⟨Z618,Z4382,Z618,Z618⟩,⟨(R Z1407 u92 92),Z5133,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2297 45),Z6106,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z181,Z3641,Z181,Z181⟩,⟨Z931,(R (R Z4696 u56 56) u120 120),Z931,Z931⟩,⟨Z1606,(R Z5313 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z6398,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3875,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1118,(R (R Z4834 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1828,(R Z5476 u102 102),Z1828,Z1828⟩,⟨(R u124 Z2668 124),(R (R Z6789 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z496,Z4134,Z496,Z496⟩,⟨Z1235,(R Z4982 u102 102),Z1235,Z1235⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5698 u56 56) u120 120),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u124 Z3033 124),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,(R (R Z7458 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z718 u80 80),Z4447,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5174 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),Z6178,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3707,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z979,Z4753,Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5353 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),Z6478,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z365,Z3992,Z365,Z365⟩,⟨Z1143,(R (R Z4864 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1854,Z5535,Z1854,Z1854⟩,⟨(R (R Z2758 u56 56) u62 62),Z6882,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z512,(R (R Z4175 u56 56) u120 120),Z512,Z512⟩,⟨(R u93 Z1286 93),Z5014,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2138 44),(R (R Z5770 u56 56) u120 120),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u126 Z3197 126),(R (R Z7298 u16 16) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3536,(R (R Z7485 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z771 u80 80),Z4534,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1503 29),Z5215,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2395 45),Z6262,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z270,Z3763,Z270,Z270⟩,⟨Z1031,(R Z4775 u102 102),Z1031,Z1031⟩,⟨Z1754,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1754,Z1754⟩,⟨Z2574,Z6582,Z2574,Z2574⟩⟩,⟨⟨Z398,(R (R Z4035 u56 56) u120 120),Z398,Z398⟩,⟨Z1169,(R (R Z4917 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1931,(R Z5589 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2921 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z546,(R Z4254 u20 20),Z546,Z546⟩,⟨Z1328,Z5066,Z1328,Z1328⟩,⟨Z2187,(R (R Z5970 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u126 (R u124 Z3303 124) 126),Z7396,(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R (R (R Z7423 u16 16) u80 80) u92 92),(R u65 Z21 65)⟩,⟨(R u44 Z575 44),Z4330,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1369,Z5108,Z1369,Z1369⟩,⟨(R u44 Z2244 44),Z6054,(R u44 Z2244 44),(R u44 Z2244 44)⟩⟩,⟨⟨(R Z165 u20 20),Z3614,Z7687,(R Z165 u20 20)⟩,⟨(R Z907 u20 20),Z4652,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1565 29),Z5263,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z317,Z3830,Z317,Z317⟩,⟨Z1098,(R (R Z4809 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1811,Z5448,Z1811,Z1811⟩,⟨(R u113 Z2616 113),Z6756,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z471,Z4099,Z471,Z471⟩,⟨Z1203,Z4960,Z1203,Z1203⟩,⟨(R u103 Z2022 103),(R Z5654 u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z2987 124),(R (R Z7080 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,(R (R (R Z7443 u16 16) u80 80) u92 92),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4400,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1411 u92 92),Z5141,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2313 109),Z6122,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z185,Z3647,Z185,Z185⟩,⟨Z936,Z4736,Z936,Z936⟩,⟨Z1628,(R Z5320 u20 20),Z1628,Z1628⟩,⟨(R u113 Z2514 113),Z6418,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z343,Z3883,Z343,Z343⟩,⟨Z1122,Z4842,Z1122,Z1122⟩,⟨(R u44 Z1832 44),(R (R Z5495 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2681,Z6805,Z2681,Z2681⟩⟩,⟨⟨Z500,Z4144,Z500,Z500⟩,⟨Z1244,Z4991,Z1244,Z1244⟩,⟨(R u103 Z2065 103),(R (R Z5713 u56 56) u120 120),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z3051 u127 127),(R (R Z7196 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R (R Z7463 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z722,Z4470,Z722,Z722⟩,⟨(R u93 Z1485 93),(R Z5193 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),Z6194,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3729,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z984,Z4757,Z984,Z984⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5368 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6518 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z374 u16 16),Z4008,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1147,Z4884,Z1147,Z1147⟩,⟨Z1863,Z5546,Z1863,Z1863⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z6932 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z524,Z4198,Z524,Z524⟩,⟨(R u93 Z1299 93),(R Z5023 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2152 44),(R Z5797 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7305 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,Z7511,(R u65 Z117 65)⟩,⟨Z776,(R (R Z4539 u56 56) u120 120),Z776,Z776⟩,⟨(R u93 Z1527 93),Z5225,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z284,Z3773,Z284,Z284⟩,⟨Z1038,(R Z4785 u20 20),Z1038,Z1038⟩,⟨Z1762,Z5418,Z1762,Z1762⟩,⟨(R u49 Z2578 49),Z6610,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z403 u80 80),Z4055,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1180,Z4930,Z1180,Z1180⟩,⟨Z1943,(R Z5599 u102 102),Z1943,Z1943⟩,⟨(R u113 Z2934 113),Z7015,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z551,(R Z4266 u20 20),Z551,Z551⟩,⟨Z1333,(R Z5083 u20 20),Z1333,Z1333⟩,⟨(R u44 Z2197 44),(R Z5986 u92 92),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3318,(R (R Z7402 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,(R (R Z7409 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z560,(R Z4293 u20 20),Z560,Z560⟩,⟨Z1352,Z5091,Z1352,Z1352⟩,⟨Z2229,Z6010,Z2229,Z2229⟩⟩,⟨⟨(R u65 Z128 65),Z3572,Z7577,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4563,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1532 93),Z5237,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u44 Z2447 44),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u44 Z2447 44),(R u44 Z2447 44)⟩⟩,⟨⟨(R Z295 u102 102),Z3799,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u29 Z1044 29),(R (R Z4790 u20 20) u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1788 u39 39),Z5426,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2589 49),Z6658,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4067,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1191,(R (R Z4943 u20 20) u102 102),Z1191,Z1191⟩,⟨Z1950,(R Z5608 u102 102),Z1950,Z1950⟩,⟨(R Z2970 u60 60),Z7067,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3382,(R (R Z7429 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z593,Z4352,Z593,Z593⟩,⟨Z1380,Z5117,Z1380,Z1380⟩,⟨(R u44 Z2253 44),Z6078,(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨Z174,Z3619,Z7747,Z174⟩,⟨Z923,(R (R Z4660 u56 56) u120 120),Z923,Z923⟩,⟨(R u93 Z1580 93),(R Z5280 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),Z6362,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z329,Z3854,Z329,Z329⟩,⟨Z1108,Z4819,Z1108,Z1108⟩,⟨Z1821,Z5458,Z1821,Z1821⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z6779 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z478,(R (R Z4107 u56 56) u120 120),Z478,Z478⟩,⟨(R (R Z1226 u20 20) u56 56),Z4968,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u103 Z2028 103),(R (R Z5668 u56 56) u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2999,Z7136,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R (R Z7450 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z692 u16 16),Z4422,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1425,Z5150,Z1425,Z1425⟩,⟨(R u109 Z2319 109),Z6146,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z190,Z3674,Z190,Z190⟩,⟨Z962,Z4741,Z962,Z962⟩,⟨Z1641,(R Z5334 u20 20),Z1641,Z1641⟩,⟨(R u113 Z2519 113),Z6442,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z353,Z3923,Z353,Z353⟩,⟨Z1133,Z4852,Z1133,Z1133⟩,⟨Z1837,Z5521,Z1837,Z1837⟩,⟨(R u113 Z2719 113),Z6839,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z505,Z4162,Z505,Z505⟩,⟨(R Z1253 u120 120),(R (R Z4998 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 Z2115 109),Z5732,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z7201 u16 16) u80 80),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3505,(R (R Z7475 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z746 u16 16),Z4514,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1491 93),(R (R (R Z5204 u20 20) u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6230,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z261,Z3739,Z261,Z261⟩,⟨Z1018,(R (R Z4764 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1723,(R Z5377 u20 20),Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z6550,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z383,Z4023,Z383,Z383⟩,⟨Z1154,Z4906,Z1154,Z1154⟩,⟨(R Z1869 u108 108),(R (R (R Z5555 u56 56) u102 102) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u103 Z2829 103),(R (R Z6937 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z536,Z4215,Z536,Z536⟩,⟨Z1315,Z5042,Z1315,Z1315⟩,⟨Z2179,(R (R Z5839 u56 56) u120 120),Z2179,Z2179⟩,⟨(R u63 (R Z3234 u61 61) 63),Z7341,(R u63 (R Z3234 u61 61) 63),(R u63 (R Z3234 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3335,(R (R Z7413 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z564,Z4314,Z564,Z564⟩,⟨(R Z1356 u92 92),Z5096,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2236 u108 108),Z6026,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z141,Z3585,(R Z7633 u92 92),Z141⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4596 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5247,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2475,(R (R Z6318 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R Z299 u102 102),Z3813,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u93 Z1076 93),Z4799,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1797 103),Z5433,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2603 113),Z6690,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4075,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1195,(R (R (R Z4948 u20 20) u56 56) u120 120),Z1195,Z1195⟩,⟨(R u103 Z2008 103),(R (R (R Z5621 u56 56) u102 102) u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u124 Z2975 124),(R (R Z7072 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3393,(R (R Z7433 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R (R Z615 u92 92) u108 108),Z4370,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1402,Z5127,Z1402,Z1402⟩,⟨(R (R u44 Z2266 44) u60 60),Z6094,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩⟩,⟨⟨Z178,Z3635,Z7816,Z178⟩,⟨Z927,(R (R Z4693 u56 56) u120 120),Z927,Z927⟩,⟨(R u93 Z1591 93),Z5298,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z6386,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3861,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1114,Z4828,Z1114,Z1114⟩,⟨Z1825,Z5466,Z1825,Z1825⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z6784 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z489,(R Z4126 u20 20),Z489,Z489⟩,⟨Z1230,Z4974,Z1230,Z1230⟩,⟨Z2043,Z5687,Z2043,Z2043⟩,⟨(R Z3023 u60 60),(R (R Z7188 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R (R Z7455 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z696,(R Z4435 u102 102),Z696,Z696⟩,⟨(R u29 Z1468 29),(R (R (R Z5161 u56 56) u102 102) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),Z6162,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z194,Z3689,Z194,Z194⟩,⟨Z970,(R (R Z4747 u56 56) u120 120),Z970,Z970⟩,⟨(R Z1656 u80 80),(R Z5346 u20 20),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2524 49),Z6462,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z359,Z3984,Z359,Z359⟩,⟨Z1139,Z4861,Z1139,Z1139⟩,⟨Z1848,Z5527,Z1848,Z1848⟩,⟨Z2753,Z6850,Z2753,Z2753⟩⟩,⟨⟨Z509,Z4168,Z509,Z509⟩,⟨(R u29 Z1261 29),Z5006,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2128 109),(R (R Z5739 u56 56) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R Z7295 u16 16) u80 80),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3531,(R (R Z7482 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z750,Z4525,Z750,Z750⟩,⟨(R (R u93 Z1499 93) u125 125),Z5211,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6246,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z267,Z3759,Z267,Z267⟩,⟨Z1025,Z4772,Z1025,Z1025⟩,⟨Z1736,(R (R (R (R Z5386 u20 20) u56 56) u102 102) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2556 113),Z6566,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z391,Z4032,Z391,Z391⟩,⟨Z1161,(R Z4912 u102 102),Z1161,Z1161⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5572,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2895 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z543,(R (R Z4238 u56 56) u120 120),Z543,Z543⟩,⟨Z1322,Z5062,Z1322,Z1322⟩,⟨(R Z2184 u108 108),Z5958,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3274 63),Z7361,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R (R Z7420 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u44 Z569 44),Z4322,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1360,Z5103,Z1360,Z1360⟩,⟨(R Z2240 u108 108),(R (R Z6042 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R Z162 u20 20),Z3595,Z7651,(R Z162 u20 20)⟩,⟨(R Z904 u20 20),(R (R (R Z4607 u56 56) u102 102) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1556 29),Z5258,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2485 u80 80),(R (R Z6334 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z306,Z3823,Z306,Z306⟩,⟨Z1091,Z4803,Z1091,Z1091⟩,⟨(R u103 Z1808 103),Z5443,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2613 113),Z6730,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z460,Z4094,Z460,Z460⟩,⟨Z1199,Z4956,Z1199,Z1199⟩,⟨(R u103 Z2015 103),(R (R Z5639 u56 56) u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R (R Z7077 u16 16) u80 80),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3427,(R (R (R Z7440 u16 16) u80 80) u92 92),Z35⟩,⟨(R u45 (R u29 Z628 29) 45),Z4384,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1408 u92 92),(R (R Z5134 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2299 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z182,Z3642,Z182,Z182⟩,⟨Z932,Z4733,Z932,Z932⟩,⟨Z1613,(R Z5316 u20 20),Z1613,Z1613⟩,⟨(R u113 Z2511 113),Z6402,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z340,Z3880,Z340,Z340⟩,⟨Z1119,Z4838,Z1119,Z1119⟩,⟨(R u44 Z1829 44),(R (R (R Z5477 u56 56) u102 102) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u124 Z2669 124),(R (R Z6790 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z497,Z4136,Z497,Z497⟩,⟨Z1238,Z4984,Z1238,Z1238⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z5708 u102 102),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u124 Z3034 124),(R (R Z7192 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R (R Z7459 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z719 u80 80),Z4448,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1477 29),Z5178,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z6182,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3710,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z980,Z4754,Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5357 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6494 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z366,Z3994,Z366,Z366⟩,⟨Z1144,(R Z4869 u102 102),Z1144,Z1144⟩,⟨Z1856,Z5536,Z1856,Z1856⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z6886 u16 16) u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z518,(R (R Z4176 u56 56) u120 120),Z518,Z518⟩,⟨(R u93 Z1287 93),Z5015,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2140 44),(R (R Z5775 u56 56) u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 Z3198 126),(R (R Z7299 u16 16) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,(R (R Z7486 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z772 u80 80),Z4536,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1505 29),Z5216,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6270,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z275,Z3764,Z275,Z275⟩,⟨Z1034,Z4777,Z1034,Z1034⟩,⟨(R Z1759 u102 102),(R Z5403 u20 20),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2575,Z6586,Z2575,Z2575⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4036 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1170,Z4924,Z1170,Z1170⟩,⟨Z1936,Z5593,Z1936,Z1936⟩,⟨(R u113 Z2927 113),(R Z6971 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z547,(R Z4256 u20 20),Z547,Z547⟩,⟨Z1329,Z5068,Z1329,Z1329⟩,⟨(R Z2188 u108 108),Z5974,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3306 126),(R (R Z7398 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,(R (R Z7424 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z579,Z4332,Z579,Z579⟩,⟨Z1370,Z5109,Z1370,Z1370⟩,⟨(R u44 Z2246 44),(R Z6058 u92 92),(R u44 Z2246 44),(R u44 Z2246 44)⟩⟩,⟨⟨(R Z166 u20 20),Z3615,(R Z7689 u92 92),(R Z166 u20 20)⟩,⟨Z908,Z4655,Z908,Z908⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5264 u56 56) u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2491 49),(R (R Z6346 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z321,Z3841,Z321,Z321⟩,⟨Z1101,Z4814,Z1101,Z1101⟩,⟨Z1815,Z5449,Z1815,Z1815⟩,⟨(R u113 Z2617 113),Z6763,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z472,Z4100,Z472,Z472⟩,⟨Z1204,Z4961,Z1204,Z1204⟩,⟨(R u103 Z2024 103),Z5656,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 Z2988 124),(R (R Z7081 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3454,(R (R Z7444 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4405 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1412,Z5142,Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R Z6126 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z186,Z3649,Z186,Z186⟩,⟨Z953,Z4737,Z953,Z953⟩,⟨(R Z1629 u16 16),(R Z5322 u20 20),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2515 113),Z6426,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3884,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1124,Z4844,Z1124,Z1124⟩,⟨(R u44 Z1833 44),(R (R Z5499 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2682 49),Z6817,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z501,Z4146,Z501,Z501⟩,⟨Z1248,(R Z4993 u102 102),Z1248,Z1248⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5718 u102 102),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3079 124),(R (R Z7197 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,(R (R Z7464 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z724,Z4471,Z724,Z724⟩,⟨(R u93 Z1486 93),(R Z5194 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),Z6198,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z244,Z3730,Z244,Z244⟩,⟨Z985,Z4758,Z985,Z985⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6530 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4011,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1148,(R (R Z4885 u56 56) u120 120),Z1148,Z1148⟩,⟨(R Z1865 u108 108),(R (R Z5547 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2787,(R (R Z6933 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z530,Z4202,Z530,Z530⟩,⟨Z1304,(R Z5024 u102 102),Z1304,Z1304⟩,⟨Z2156,(R (R (R Z5798 u56 56) u102 102) u120 120),Z2156,Z2156⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R Z7306 u16 16) u80 80),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3550,Z7530,(R u65 Z118 65)⟩,⟨Z830,(R (R Z4540 u56 56) u120 120),Z830,Z830⟩,⟨(R u93 Z1528 93),Z5228,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6298 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z285,Z3793,Z285,Z285⟩,⟨(R Z1039 u92 92),(R Z4786 u20 20),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1763 u102 102),Z5420,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2579 49),Z6614,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4058 u20 20),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1181,Z4932,Z1181,Z1181⟩,⟨Z1945,Z5601,Z1945,Z1945⟩,⟨(R u113 Z2939 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z555,(R Z4270 u20 20),Z555,Z555⟩,⟨Z1341,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1341,Z1341⟩,⟨(R u44 Z2198 44),Z5990,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3319,(R (R Z7403 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R (R Z7410 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z561,(R Z4295 u20 20),Z561,Z561⟩,⟨Z1353,Z5092,Z1353,Z1353⟩,⟨Z2230,Z6014,Z2230,Z2230⟩⟩,⟨⟨(R u65 Z129 65),Z3575,Z7596,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4575 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5238 u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u44 Z2452 44),(R (R Z6309 u16 16) u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R Z296 u102 102),Z3800,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u29 Z1050 29),(R Z4793 u20 20),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1789,(R (R Z5427 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2590 49),Z6662,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4070,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1192,(R Z4945 u20 20),Z1192,Z1192⟩,⟨(R u103 Z2004 103),Z5610,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2971 u62 62),(R (R Z7068 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3384,(R (R Z7430 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z612 u80 80) u92 92),(R (R Z4354 u56 56) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1381,(R Z5118 u102 102),Z1381,Z1381⟩,⟨(R u44 Z2255 44),Z6082,(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨Z175,Z3620,Z7767,Z175⟩,⟨Z924,Z4676,Z924,Z924⟩,⟨(R u93 Z1581 93),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2502 49),Z6366,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3855,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1111,Z4820,Z1111,Z1111⟩,⟨Z1822,Z5459,Z1822,Z1822⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6781 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z483,(R (R Z4108 u56 56) u120 120),Z483,Z483⟩,⟨(R (R Z1227 u20 20) u56 56),Z4969,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u103 Z2029 103),(R Z5673 u102 102),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u63 Z3011 63),Z7171,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,(R (R Z7451 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z693 u16 16),Z4424,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5153 u56 56) u120 120),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2321 109),Z6150,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z191,Z3675,Z191,Z191⟩,⟨Z967,(R Z4742 u102 102),Z967,Z967⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z5335 u20 20),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2521 113),(R Z6449 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z354,(R (R Z3959 u56 56) u120 120),Z354,Z354⟩,⟨Z1134,Z4854,Z1134,Z1134⟩,⟨(R u44 Z1838 44),Z5522,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2731 u125 125),Z6840,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z506,Z4163,Z506,Z506⟩,⟨Z1254,Z5002,Z1254,Z1254⟩,⟨(R u109 Z2116 109),Z5733,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z7240 u92 92),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,(R (R Z7477 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z747 u16 16),Z4515,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),Z5208,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2362 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z262,Z3741,Z262,Z262⟩,⟨Z1019,(R Z4768 u20 20),Z1019,Z1019⟩,⟨Z1733,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2553 113),Z6554,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z385,Z4024,Z385,Z385⟩,⟨Z1155,Z4907,Z1155,Z1155⟩,⟨(R Z1870 u108 108),Z5566,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u103 Z2832 103),(R (R Z6938 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z539,(R Z4220 u102 102),Z539,Z539⟩,⟨Z1316,(R (R Z5043 u56 56) u120 120),Z1316,Z1316⟩,⟨Z2180,(R (R Z5843 u56 56) u120 120),Z2180,Z2180⟩,⟨(R u63 (R Z3235 u61 61) 63),Z7342,(R u63 (R Z3235 u61 61) 63),(R u63 (R Z3235 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3337,(R (R Z7414 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z565,Z4316,Z565,Z565⟩,⟨(R Z1357 u92 92),Z5097,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2237 u108 108),Z6030,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z146,Z3589,(R Z7640 u92 92),Z146⟩,⟨Z883,(R Z4599 u102 102),Z883,Z883⟩,⟨Z1553,Z5251,Z1553,Z1553⟩,⟨(R Z2482 u108 108),(R (R Z6326 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z300,Z3816,Z300,Z300⟩,⟨(R u93 Z1077 93),Z4800,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1798 103),(R Z5434 u102 102),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2604 113),Z6694,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4078,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1196,Z4952,Z1196,Z1196⟩,⟨(R u103 Z2009 103),Z5633,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 Z2976 124),(R (R Z7073 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3395,(R (R (R Z7434 u16 16) u80 80) u92 92),(R u65 Z31 65)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4376,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1403,(R Z5129 u102 102),Z1403,Z1403⟩,⟨(R (R u44 Z2267 44) u60 60),Z6098,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩⟩,⟨⟨Z179,Z3637,Z179,Z179⟩,⟨Z928,(R (R Z4694 u56 56) u120 120),Z928,Z928⟩,⟨(R u93 Z1593 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z6390,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z334,Z3866,Z334,Z334⟩,⟨Z1116,Z4831,Z1116,Z1116⟩,⟨(R u44 Z1826 44),(R (R Z5469 u56 56) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 Z2662 124),(R (R Z6785 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z491,Z4130,Z491,Z491⟩,⟨Z1232,(R (R Z4975 u56 56) u120 120),Z1232,Z1232⟩,⟨Z2045,(R (R Z5689 u56 56) u120 120),Z2045,Z2045⟩,⟨(R u124 Z3028 124),(R (R Z7189 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,(R (R Z7456 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z714,Z4442,Z714,Z714⟩,⟨(R u29 Z1469 29),Z5172,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6166,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u1 Z195 1),Z3690,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z971,Z4751,Z971,Z971⟩,⟨(R (R Z1657 u80 80) u92 92),(R Z5347 u20 20),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2525 49),Z6470,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z360,Z3990,Z360,Z360⟩,⟨Z1140,Z4862,Z1140,Z1140⟩,⟨Z1850,(R (R Z5528 u56 56) u120 120),Z1850,Z1850⟩,⟨(R (R Z2756 u56 56) u62 62),Z6855,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z510,Z4172,Z510,Z510⟩,⟨(R u29 Z1273 29),Z5007,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2133,(R (R Z5743 u56 56) u120 120),Z2133,Z2133⟩,⟨(R u126 Z3195 126),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3533,(R (R Z7483 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z767,Z4527,Z767,Z767⟩,⟨(R u29 Z1501 29),Z5212,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),Z6254,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z268,Z3761,Z268,Z268⟩,⟨Z1027,Z4773,Z1027,Z1027⟩,⟨Z1737,(R Z5397 u20 20),Z1737,Z1737⟩,⟨(R u113 Z2557 113),Z6570,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z392,(R (R Z4033 u56 56) u120 120),Z392,Z392⟩,⟨Z1165,Z4914,Z1165,Z1165⟩,⟨Z1925,(R (R Z5573 u56 56) u120 120),Z1925,Z1925⟩,⟨(R u49 Z2902 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z544,(R (R Z4239 u56 56) u120 120),Z544,Z544⟩,⟨Z1323,Z5063,Z1323,Z1323⟩,⟨(R Z2185 u108 108),Z5962,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R (R Z3290 u56 56) u60 60) u62 62),Z7369,(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z3290 u56 56) u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,(R (R Z7421 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z573,Z4326,Z573,Z573⟩,⟨Z1364,Z5104,Z1364,Z1364⟩,⟨Z2241,Z6046,Z2241,Z2241⟩⟩,⟨⟨Z163,Z3596,Z7666,Z163⟩,⟨(R Z905 u20 20),(R (R (R Z4608 u56 56) u102 102) u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5259 u102 102),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6338 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z308,Z3824,Z308,Z308⟩,⟨Z1095,(R Z4804 u102 102),Z1095,Z1095⟩,⟨(R u103 Z1809 103),Z5444,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2614 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z465,Z4095,Z465,Z465⟩,⟨Z1200,(R Z4957 u102 102),Z1200,Z1200⟩,⟨(R u103 Z2016 103),(R (R Z5643 u56 56) u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z7078 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3430,(R (R (R Z7441 u16 16) u80 80) u92 92),(R u1 Z36 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4386 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1409 u92 92),Z5138,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2310 45),Z6114,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z183,Z3644,Z183,Z183⟩,⟨Z933,Z4734,Z933,Z933⟩,⟨Z1624,(R Z5317 u20 20),Z1624,Z1624⟩,⟨(R u113 Z2512 113),Z6410,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3881,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1120,Z4839,Z1120,Z1120⟩,⟨Z1830,Z5488,Z1830,Z1830⟩,⟨(R u124 Z2674 124),(R (R Z6791 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z498,Z4138,Z498,Z498⟩,⟨Z1239,Z4985,Z1239,Z1239⟩,⟨(R u103 Z2061 103),Z5710,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3035 124),(R (R Z7193 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,(R (R Z7460 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z720 u80 80),(R (R Z4454 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5179 u56 56) u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2333 45),Z6186,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3712,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z981,Z4755,Z981,Z981⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5358 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6498 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z369,Z4002,Z369,Z369⟩,⟨Z1145,(R Z4871 u102 102),Z1145,Z1145⟩,⟨Z1857,Z5537,Z1857,Z1857⟩,⟨(R u126 Z2769 126),(R (R Z6902 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z519,(R Z4190 u20 20),Z519,Z519⟩,⟨(R u93 Z1292 93),(R (R Z5017 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2150 44),(R (R Z5779 u56 56) u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u126 Z3200 126),(R (R Z7301 u16 16) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3545,(R (R Z7488 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z773 u80 80),(R (R Z4537 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1506 29),Z5217,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z6278,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z276,Z3765,Z276,Z276⟩,⟨(R Z1036 u92 92),(R (R Z4780 u56 56) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1760 u102 102),(R (R (R Z5404 u20 20) u56 56) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2576 49),Z6590,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z401 u80 80),Z4050,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1172,Z4926,Z1172,Z1172⟩,⟨Z1937,(R (R Z5594 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u113 Z2928 113),(R Z6982 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z548,(R Z4258 u20 20),Z548,Z548⟩,⟨Z1330,(R (R Z5069 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2189,Z5978,Z2189,Z2189⟩,⟨(R u124 Z3309 124),(R (R Z7399 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R (R Z7425 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u44 Z580 44),(R Z4334 u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1374,Z5110,Z1374,Z1374⟩,⟨(R u44 Z2247 44),Z6062,(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨(R Z167 u20 20),Z3616,(R Z7696 u92 92),(R Z167 u20 20)⟩,⟨Z920,Z4656,Z920,Z920⟩,⟨(R u29 Z1567 29),(R Z5268 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2492 49),Z6350,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3843,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1102,Z4815,Z1102,Z1102⟩,⟨Z1818,(R (R Z5450 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2626,(R (R Z6764 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z475,Z4104,Z475,Z475⟩,⟨Z1209,(R (R Z4962 u56 56) u120 120),Z1209,Z1209⟩,⟨(R u103 Z2025 103),Z5657,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u126 Z2989 126),Z7094,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3455,(R (R Z7445 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4406 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1414,Z5143,Z1414,Z1414⟩,⟨(R u109 Z2315 109),Z6130,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z187,Z3651,Z187,Z187⟩,⟨(R Z957 u20 20),Z4738,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1630 u16 16),(R (R (R Z5323 u20 20) u56 56) u120 120),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2516 113),Z6430,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3885,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1125,(R (R Z4845 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1834,Z5514,Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R Z6818 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,Z4147,Z502,Z502⟩,⟨(R Z1250 u120 120),Z4995,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2083,(R Z5719 u102 102),Z2083,Z2083⟩,⟨(R u124 Z3080 124),(R (R Z7198 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨Z87,Z3500,(R (R Z7465 u16 16) u80 80),Z87⟩,⟨Z741,Z4487,Z741,Z741⟩,⟨(R u93 Z1487 93),(R Z5197 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),Z6202,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨Z986,(R Z4759 u102 102),Z986,Z986⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5373 u20 20) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z6534,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4012,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1149,(R (R Z4890 u56 56) u120 120),Z1149,Z1149⟩,⟨(R Z1866 u108 108),(R Z5552 u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u63 Z2802 63),(R (R Z6934 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z531,Z4207,Z531,Z531⟩,⟨Z1307,(R (R (R Z5025 u56 56) u102 102) u120 120),Z1307,Z1307⟩,⟨Z2161,(R Z5802 u102 102),Z2161,Z2161⟩,⟨(R u126 (R Z3208 u125 125) 126),Z7319,(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,Z7538,(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4553 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),Z5230,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2421 109),(R (R Z6301 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z287,Z3794,Z287,Z287⟩,⟨(R Z1040 u92 92),(R Z4787 u20 20),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1765,Z5421,Z1765,Z1765⟩,⟨(R u49 Z2586 49),Z6618,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z405 u80 80),Z4062,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1182,(R (R Z4933 u56 56) u120 120),Z1182,Z1182⟩,⟨Z1946,Z5602,Z1946,Z1946⟩,⟨(R Z2942 u125 125),Z7040,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z556,(R Z4276 u20 20),Z556,Z556⟩,⟨Z1342,Z5088,Z1342,Z1342⟩,⟨(R u44 Z2199 44),Z5994,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3320,(R (R Z7406 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3327,(R (R Z7411 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z562,(R (R (R Z4298 u20 20) u56 56) u120 120),Z562,Z562⟩,⟨(R Z1354 u92 92),(R Z5093 u102 102),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2231,Z6018,Z2231,Z2231⟩⟩,⟨⟨(R u65 Z130 65),Z3581,Z7604,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4576 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),Z5242,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2459 u16 16),(R (R Z6310 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R Z297 u102 102),Z3810,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u29 Z1051 29),(R Z4794 u20 20),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1791 u39 39),Z5431,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2591 49),Z6666,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4071,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1193,(R Z4946 u20 20),Z1193,Z1193⟩,⟨(R u103 Z2006 103),Z5611,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7069 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3385,(R (R Z7431 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R (R Z613 u80 80) u108 108),(R (R Z4355 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1383,Z5122,Z1383,Z1383⟩,⟨(R u44 Z2257 44),Z6086,(R u44 Z2257 44),(R u44 Z2257 44)⟩⟩,⟨⟨Z176,Z3632,Z7775,Z176⟩,⟨Z925,(R (R Z4679 u56 56) u120 120),Z925,Z925⟩,⟨(R u93 Z1582 93),Z5293,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),Z6378,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z331,Z3856,Z331,Z331⟩,⟨Z1112,(R (R Z4822 u56 56) u120 120),Z1112,Z1112⟩,⟨(R u44 Z1823 44),(R (R Z5460 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R (R Z6782 u16 16) u80 80) u92 92),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z486,Z4122,Z486,Z486⟩,⟨Z1228,(R Z4970 u102 102),Z1228,Z1228⟩,⟨Z2030,(R Z5675 u102 102),Z2030,Z2030⟩,⟨(R u63 Z3016 63),(R (R Z7173 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,(R (R Z7452 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z694 u16 16),Z4426,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5158 u102 102),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2322 109),Z6154,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z192,Z3677,Z192,Z192⟩,⟨Z968,Z4744,Z968,Z968⟩,⟨(R Z1654 u92 92),(R (R (R Z5336 u20 20) u56 56) u120 120),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2522,Z6454,Z2522,Z2522⟩⟩,⟨⟨Z356,Z3976,Z356,Z356⟩,⟨Z1135,(R (R Z4855 u56 56) u120 120),Z1135,Z1135⟩,⟨Z1845,Z5525,Z1845,Z1845⟩,⟨Z2734,Z6847,Z2734,Z2734⟩⟩,⟨⟨Z507,Z4164,Z507,Z507⟩,⟨(R u29 Z1255 29),(R Z5003 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),(R (R Z5734 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z7291,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3527,(R (R Z7479 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z748 u16 16),(R Z4518 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),Z5209,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6238,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z263,Z3756,Z263,Z263⟩,⟨Z1021,Z4769,Z1021,Z1021⟩,⟨Z1734,(R (R Z5383 u20 20) u102 102),Z1734,Z1734⟩,⟨(R u113 Z2554 113),Z6558,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z386,Z4027,Z386,Z386⟩,⟨Z1158,Z4910,Z1158,Z1158⟩,⟨Z1871,Z5567,Z1871,Z1871⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6940 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z541,Z4227,Z541,Z541⟩,⟨Z1318,(R (R Z5047 u56 56) u120 120),Z1318,Z1318⟩,⟨Z2182,(R (R Z5853 u56 56) u120 120),Z2182,Z2182⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7343 u92 92),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3339,(R (R Z7415 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z567,Z4318,Z567,Z567⟩,⟨Z1358,(R (R Z5098 u56 56) u120 120),Z1358,Z1358⟩,⟨(R Z2238 u108 108),Z6034,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z148,Z3591,(R Z7641 u92 92),Z148⟩,⟨Z900,(R Z4603 u102 102),Z900,Z900⟩,⟨(R u29 Z1554 29),Z5253,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6330 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z303,Z3818,Z303,Z303⟩,⟨(R u93 Z1082 93),Z4801,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,Z5436,Z1799,Z1799⟩,⟨(R u113 Z2605 113),Z6706,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z455,Z4079,Z455,Z455⟩,⟨Z1197,Z4953,Z1197,Z1197⟩,⟨(R u103 Z2010 103),(R (R Z5634 u56 56) u120 120),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u126 Z2978 126),(R (R Z7074 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,(R (R (R Z7435 u16 16) u80 80) u92 92),(R u65 Z32 65)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4378,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1406,Z5131,Z1406,Z1406⟩,⟨(R (R u44 Z2268 44) u60 60),Z6102,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩⟩,⟨⟨Z180,Z3639,Z180,Z180⟩,⟨Z930,(R (R Z4695 u56 56) u120 120),Z930,Z930⟩,⟨(R Z1604 u127 127),(R (R Z5303 u56 56) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2509 113),Z6394,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3868,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1117,Z4833,Z1117,Z1117⟩,⟨(R u44 Z1827 44),(R Z5474 u102 102),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u124 Z2663 124),(R (R Z6787 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z492,Z4132,Z492,Z492⟩,⟨Z1233,Z4981,Z1233,Z1233⟩,⟨Z2048,(R (R Z5694 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u124 Z3029 124),(R (R Z7190 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,(R (R Z7457 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z715,Z4443,Z715,Z715⟩,⟨(R u29 Z1470 29),Z5173,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,(R (R Z6174 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u1 Z200 1),Z3691,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z972,(R Z4752 u20 20),Z972,Z972⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R (R Z5348 u20 20) u56 56) u120 120),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2526 49),Z6474,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z363,Z3991,Z363,Z363⟩,⟨Z1142,Z4863,Z1142,Z1142⟩,⟨Z1851,(R Z5533 u102 102),Z1851,Z1851⟩,⟨(R Z2757 u56 56),Z6862,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z511,(R (R Z4174 u56 56) u120 120),Z511,Z511⟩,⟨(R u93 Z1281 93),(R (R Z5008 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,(R (R (R Z5757 u56 56) u102 102) u120 120),Z2136,Z2136⟩,⟨(R u126 Z3196 126),(R (R Z7297 u16 16) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3534,(R (R Z7484 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z768,Z4531,Z768,Z768⟩,⟨(R u29 Z1502 29),(R Z5213 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6258,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z269,Z3762,Z269,Z269⟩,⟨Z1028,Z4774,Z1028,Z1028⟩,⟨Z1753,(R Z5398 u20 20),Z1753,Z1753⟩,⟨(R u113 Z2558 113),Z6578,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z395,(R (R Z4034 u56 56) u120 120),Z395,Z395⟩,⟨Z1167,Z4916,Z1167,Z1167⟩,⟨Z1928,(R (R Z5577 u56 56) u120 120),Z1928,Z1928⟩,⟨(R Z2916 u61 61),(R (R Z6944 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z545,(R (R Z4240 u56 56) u120 120),Z545,Z545⟩,⟨Z1327,(R Z5064 u102 102),Z1327,Z1327⟩,⟨(R Z2186 u108 108),Z5966,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 (R u124 Z3302 124) 126),Z7376,(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3355,(R (R Z7422 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u44 Z574 44),Z4327,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1368,(R Z5106 u102 102),Z1368,Z1368⟩,⟨(R u44 Z2243 44),Z6050,(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨(R Z164 u20 20),Z3613,Z7686,(R Z164 u20 20)⟩,⟨(R Z906 u20 20),Z4651,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1564 29),Z5261,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6341 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z314,Z3825,Z314,Z314⟩,⟨Z1096,Z4806,Z1096,Z1096⟩,⟨(R u103 Z1810 103),Z5447,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2615 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z466,Z4096,Z466,Z466⟩,⟨Z1201,Z4959,Z1201,Z1201⟩,⟨(R u103 Z2021 103),Z5653,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z2986 124),(R (R Z7079 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,(R (R (R Z7442 u16 16) u80 80) u92 92),(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z4388 u102 102),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1410 u92 92),(R Z5139 u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6118,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z184,Z3645,Z184,Z184⟩,⟨Z934,(R Z4735 u20 20),Z934,Z934⟩,⟨(R Z1627 u16 16),(R (R Z5318 u20 20) u102 102),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2513 113),Z6414,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3882,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1121,(R Z4840 u102 102),Z1121,Z1121⟩,⟨Z1831,(R (R Z5490 u56 56) u120 120),Z1831,Z1831⟩,⟨(R Z2677 u120 120),(R (R Z6792 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z499,Z4142,Z499,Z499⟩,⟨Z1241,(R (R Z4987 u56 56) u120 120),Z1241,Z1241⟩,⟨(R u103 Z2063 103),Z5712,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3045,(R (R Z7194 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R (R Z7462 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z721 u80 80),(R (R Z4455 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),(R Z6190 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3726,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z983,Z4756,Z983,Z983⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6502 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z372,Z4007,Z372,Z372⟩,⟨Z1146,(R (R (R Z4872 u56 56) u102 102) u120 120),Z1146,Z1146⟩,⟨Z1860,(R (R Z5538 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u126 Z2778 126),(R Z6906 u92 92),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z522,Z4194,Z522,Z522⟩,⟨(R u93 Z1293 93),(R Z5022 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2151 44),(R Z5796 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7303 u16 16) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,(R Z7501 u92 92),(R u65 Z116 65)⟩,⟨(R Z774 u80 80),(R (R Z4538 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6290,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z281,Z3767,Z281,Z281⟩,⟨(R Z1037 u92 92),(R Z4784 u20 20),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1761 u102 102),(R (R (R Z5408 u20 20) u56 56) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2577 49),Z6606,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z402,Z4052,Z402,Z402⟩,⟨Z1178,(R Z4928 u102 102),Z1178,Z1178⟩,⟨Z1940,Z5598,Z1940,Z1940⟩,⟨(R u113 Z2933 113),(R Z6984 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z550,(R Z4262 u20 20),Z550,Z550⟩,⟨Z1332,(R Z5073 u20 20),Z1332,Z1332⟩,⟨(R u44 Z2192 44),Z5982,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3317,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,(R (R Z7426 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u44 Z581 44),(R Z4336 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1375,(R (R Z5111 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u44 Z2249 44),Z6066,(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨Z172,Z3617,Z7733,Z172⟩,⟨Z921,(R (R Z4657 u56 56) u120 120),Z921,Z921⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5273 u56 56) u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2494 49),Z6354,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3847,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1106,Z4816,Z1106,Z1106⟩,⟨Z1819,(R Z5455 u102 102),Z1819,Z1819⟩,⟨Z2628,Z6771,Z2628,Z2628⟩⟩,⟨⟨Z476,(R (R Z4105 u56 56) u120 120),Z476,Z476⟩,⟨Z1215,Z4966,Z1215,Z1215⟩,⟨(R u103 Z2026 103),Z5658,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u126 Z2990 126),Z7099,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,(R (R Z7447 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4407 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1416,(R (R Z5144 u56 56) u120 120),Z1416,Z1416⟩,⟨(R u109 Z2317 109),Z6134,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z188,Z3671,Z188,Z188⟩,⟨(R Z959 u20 20),Z4739,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1631 u16 16),(R Z5329 u20 20),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2517 113),Z6434,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3886,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1128,Z4849,Z1128,Z1128⟩,⟨(R u44 Z1835 44),Z5516,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2713 113),(R Z6831 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z503,Z4152,Z503,Z503⟩,⟨(R Z1251 u120 120),Z4996,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u45 Z2084 45),(R Z5720 u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3083 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨Z88,Z3501,(R (R Z7466 u16 16) u80 80),Z88⟩,⟨Z742,Z4488,Z742,Z742⟩,⟨(R u93 Z1489 93),(R Z5198 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6210,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z255,Z3735,Z255,Z255⟩,⟨Z988,Z4761,Z988,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5375 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z6538,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z380,(R Z4013 u102 102),Z380,Z380⟩,⟨Z1151,(R (R Z4894 u56 56) u120 120),Z1151,Z1151⟩,⟨Z1867,(R Z5553 u102 102),Z1867,Z1867⟩,⟨(R u63 Z2805 63),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z533,Z4210,Z533,Z533⟩,⟨Z1309,Z5037,Z1309,Z1309⟩,⟨Z2170,(R (R (R Z5803 u56 56) u102 102) u120 120),Z2170,Z2170⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7320,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,(R Z7567 u92 92),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4555 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5231 u56 56) u120 120),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6302 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z290,Z3795,Z290,Z290⟩,⟨(R Z1041 u92 92),(R Z4788 u20 20),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1786 u39 39),(R Z5422 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2587 49),Z6626,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z406,Z4065,Z406,Z406⟩,⟨Z1183,(R Z4938 u20 20),Z1183,Z1183⟩,⟨Z1947,Z5603,Z1947,Z1947⟩,⟨Z2946,Z7049,Z2946,Z2946⟩⟩,⟨⟨Z557,(R (R Z4278 u20 20) u102 102),Z557,Z557⟩,⟨Z1343,Z5089,Z1343,Z1343⟩,⟨Z2205,Z5998,Z2205,Z2205⟩,⟨Z3321,(R (R Z7407 u16 16) u80 80),Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41041 ok41041)
