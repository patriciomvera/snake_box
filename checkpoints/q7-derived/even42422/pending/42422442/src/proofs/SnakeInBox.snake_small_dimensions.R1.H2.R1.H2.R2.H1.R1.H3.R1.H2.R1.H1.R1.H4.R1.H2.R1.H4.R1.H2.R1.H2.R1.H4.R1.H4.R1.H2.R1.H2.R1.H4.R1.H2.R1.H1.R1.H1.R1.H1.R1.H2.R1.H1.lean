import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s29895 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457387) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 123158993305676) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162635) (lf 107762542116932) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127393965) (lf 1107976775717814310) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 22541129293831) (lf 2031683) (lf 22541129293831) (lf 22541129293831)) (node (lf 8929043885775664726162) (lf 7527091329569755938856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653250196) (lf 738667310608580620) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775538391) (lf 134148203872312) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 44531361898505) (lf 1116987275251908624) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564843) (lf 8265006131814288850990) (lf 1564843) (lf 1564843)) (node (lf 53332555800657) (lf 17181081620) (lf 53332555800657) (lf 53332555800657)) (lf 141303956250849)) (node (node (lf 10551960982613777399822) (lf 117659019165736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377215173) (lf 7896161336625625464904) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 1153012775078117412) (lf 16577798375) (lf 16577798375)) (lf 3309881))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 16644964464) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097464460) (lf 90169080578056) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722695761) (lf 13153992772) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11342585993) (lf 900815593925050414) (lf 11342585993) (lf 11342585993)) (node (lf 134702322458773) (lf 1117004869048827944) (lf 134702322458773) (lf 134702322458773)) (node (lf 135254360342726) (lf 882782498684698636) (lf 135254360342726) (lf 135254360342726)) (node (lf 141303956300021) (lf 140750642348100) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14161191059) (lf 7896026197850478526480) (lf 14161191059) (lf 14161191059)) (node (lf 12685058221) (lf 7822320306140008218676) (lf 12685058221) (lf 12685058221)) (node (lf 942187) (lf 81371243151380) (lf 942187) (lf 942187)) (lf 3211529)) (node (node (lf 1351717) (lf 138550008840236) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 85221278613512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789404841) (lf 1062939679261130788) (lf 132506789404841) (lf 132506789404841)) (lf 3227973))) (node (node (node (lf 10000343173) (lf 900799095143686160) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884133) (lf 7379562407478526738462) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750363153) (lf 17180983304) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880275) (lf 16375513168) (lf 16577880275) (lf 16577880275))) (node (node (lf 95117487743115) (lf 86871082516496) (lf 95117487743115) (lf 95117487743115)) (node (lf 100617327796375) (lf 8264925065921484406828) (lf 100617327796375) (lf 100617327796375)) (node (lf 761883) (lf 9530114062) (lf 761883) (lf 761883)) (node (lf 141304224719085) (lf 9003056051943247773766) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 30238650327059) (lf 9298077826646756917264) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564855) (lf 9298023804341949300790) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 10066788374) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359007)) (node (node (lf 6641602578041397330052) (lf 116560312827956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453641) (lf 85222217941014) (lf 44535120453641) (lf 44535120453641)) (node (lf 8855486620552901755048) (lf 9003074047650059616292) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375445))) (node (node (node (lf 2617368583) (lf 12885450816) (lf 2617368583) (lf 2617368583)) (node (lf 105015105872015) (lf 1135043456143425566) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972254741) (lf 140746615881736) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028021) (lf 2097262) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956875) (lf 6420178585559972954128) (lf 9731956875) (lf 9731956875)) (node (lf 1405158271937331240) (lf 1116998272247398444) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 6510321741) (lf 7305649324896429572116) (lf 6510321741) (lf 6510321741)) (node (lf 2097342) (lf 1153055660595642472) (lf 2097342) (lf 2097342))) (node (node (lf 118209782145171) (lf 105563719991326) (lf 118209782145171) (lf 118209782145171)) (node (lf 614467) (lf 9298077853035035983936) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 8560181045397803286550) (lf 15906676933) (lf 15906676933)) (lf 3375405)) (node (node (lf 127005875314855) (lf 112163071557696) (lf 127005875314855) (lf 127005875314855)) (node (lf 110514274869385) (lf 13154607172) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016824868412175078228012) (lf 140748628885542) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3375457)))) (node (node (node (node (lf 548871) (lf 3285391) (lf 548871) (lf 548871)) (node (lf 128104447402149) (lf 117661971955796) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162573) (lf 1044943975603830854) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368015970476) (lf 1153055656166457382) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 79791760605864921497911300) (lf 783715955963707422) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64324987412517) (lf 8855301938875533361192) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 9395699724) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130743) (lf 17180590136) (lf 16712130743) (lf 16712130743))) (node (node (lf 1225023080250851336) (lf 7084333429808762830864) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1400987) (lf 8855355985369596788782) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348688) (lf 81369766494228) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3187075)) (node (node (lf 1581215) (lf 138549740404776) (lf 1581215) (lf 1581215)) (node (lf 125907840311429) (lf 1135043458961997896) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781927) (lf 11006509092) (lf 16577781927) (lf 16577781927)) (lf 3506491))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 1116985077168144414) (lf 15772016811) (lf 15772016811)) (node (lf 1654982) (lf 747672310303211528) (lf 1654982) (lf 1654982)) (node (lf 141303419347177) (lf 134153572876356) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7379454313395251101828) (lf 954862087988478004) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1098977826827436180) (lf 8855392010868080934952) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108003719927611542) (lf 1062926485121859596) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140754200477940) (lf 1107993268392230980) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1220629) (lf 7379562399781945344016) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 8265060178308352278580) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1153055654958497812) (lf 1925349) (lf 1925349)) (lf 3326217)) (node (node (lf 55528894341157) (lf 109962840309806) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 140746616168456) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803301) (lf 7305793448880598712356) (lf 136905372803301) (lf 136905372803301)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 1134996725959720976) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763674276) (lf 1116998271307874334) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396644407632368042000) (lf 882780299661443080) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007157) (lf 15838576728) (lf 2007157) (lf 2007157))) (node (node (lf 112709673787525) (lf 98965710602256) (lf 112709673787525) (lf 112709673787525)) (node (lf 135802505322663) (lf 8264952087519248678956) (lf 135802505322663) (lf 135802505322663)) (node (lf 680011) (lf 17181032462) (lf 680011) (lf 680011)) (node (lf 141304224653501) (lf 7382696016) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10256777044239291965458) (lf 1117010364996435984) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1581121) (lf 8265060179407863906358) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 10067050518) (lf 7047258181) (lf 7047258181)) (lf 3490079)) (node (node (lf 8412526040113556504708) (lf 16644472884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 140748495478820) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925227) (lf 107763280150566) (lf 1925227) (lf 1925227)) (lf 3424599))) (node (node (node (lf 4765048839) (lf 13691805772) (lf 4765048839) (lf 4765048839)) (node (lf 104465350082702) (lf 7895981175048344272936) (lf 104465350082702) (lf 104465350082702)) (node (lf 102762089264516544363790356) (lf 78074720927756) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461493) (lf 107757508788280) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745239183) (lf 1116979578670399504) (lf 11745239183) (lf 11745239183)) (node (lf 499739) (lf 7896161321232462676012) (lf 499739) (lf 499739)) (node (lf 8389369933) (lf 7231871355800711905300) (lf 8389369933) (lf 8389369933)) (lf 17249050849)) (node (node (lf 10134659209) (lf 117658348077086) (lf 10134659209) (lf 10134659209)) (node (lf 1663171) (lf 8855401031261475225664) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 140747555340310) (lf 15369543845) (lf 15369543845)) (lf 3506477)) (node (node (lf 8486322024707362447522) (lf 131954281152576) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 110514207752328) (lf 15570526312) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104127639757) (lf 9002893904764476096550) (lf 139104127639757) (lf 139104127639757)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 127554691580068) (lf 138552693194836) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886871749) (lf 127553751547992) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856897071) (lf 720952) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9731907719) (lf 810740302842593320) (lf 9731907719) (lf 9731907719)) (node (lf 64324987297813) (lf 7896107275837910876200) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 127552744914956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880279) (lf 891820483728162884) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956873) (lf 1116988374763552784) (lf 9731956873) (lf 9731956873)) (node (lf 4362575917) (lf 9298167915131978907694) (lf 4362575917) (lf 4362575917)) (node (lf 17181712604) (lf 1153029266679037972) (lf 17181712604) (lf 17181712604)) (lf 3285391)) (node (node (lf 1843393) (lf 105564659515436) (lf 1843393) (lf 1843393)) (node (lf 8412634141899923931268) (lf 1117024662674341964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129453998121) (lf 11006754852) (lf 62129453998121) (lf 62129453998121)) (lf 3408193))) (node (node (node (lf 4630585349) (lf 9664225296) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 9297933719155262193694) (lf 24741897609229) (lf 24741897609229)) (node (lf 13557612686) (lf 107761266884616) (lf 13557612686) (lf 13557612686)) (node (lf 17181843692) (lf 127556637229126) (lf 17181843692) (lf 17181843692))) (node (node (lf 13624254603) (lf 963870386754863158) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 1117015864165269544) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332425) (lf 6051207674188580175886) (lf 53332287332425) (lf 53332287332425)) (node (lf 1024123) (lf 1153055658179723332) (lf 1024123) (lf 1024123))) (node (node (lf 14295408787) (lf 7527172381168909221904) (lf 14295408787) (lf 14295408787)) (node (lf 4228309039) (lf 1117009267900710964) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 7231862349700968775702) (lf 1925351) (lf 1925351)) (lf 3522833)) (node (node (lf 99517413531813) (lf 123156980039726) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 85221546852364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899561) (lf 1153029267752779812) (lf 136904835899561) (lf 136904835899561)) (lf 3342663))) (node (node (node (lf 13221798021) (lf 11544059948) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763625100) (lf 9298077834343338311710) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309199059) (lf 891787498916200456) (lf 16309199059) (lf 16309199059)) (node (lf 13724904574675183108148) (lf 2097240) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 918813498284261508) (lf 112159850332176) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1107989974220161174) (lf 8264961094718503436332) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810635) (lf 6051207677487115059220) (lf 1810635) (lf 1810635)) (node (lf 1153060609204256956) (lf 140753326932048) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 12282159251) (lf 9298167898639304491024) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028284) (lf 1117024661197946934) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564549) (lf 135249997512726) (lf 7852564549) (lf 7852564549)) (lf 3227941)) (node (node (lf 56628540203047) (lf 112162400469046) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166948361) (lf 882796796832153638) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 134151559610406) (lf 15906726059) (lf 15906726059)) (lf 3277145))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (node (lf 3691421747) (lf 7379481348182792060968) (lf 3691421747) (lf 3691421747)) (node (lf 134705007206597) (lf 666609716570521612) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513076) (lf 1098986069003108408) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 96217938911367) (lf 6641602564839673528336) (lf 96217938911367) (lf 96217938911367)) (node (lf 516123) (lf 8855446056262632734764) (lf 516123) (lf 516123)) (node (lf 14832804045) (lf 9932570644) (lf 14832804045) (lf 14832804045)) (lf 17249018049)) (node (node (lf 253979) (lf 138549069316126) (lf 253979) (lf 253979)) (node (lf 46734143692805) (lf 1117015865775882304) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047274567) (lf 140747555405846) (lf 7047274567) (lf 7047274567)) (lf 3391797)) (node (node (lf 1384489) (lf 116561655005256) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 16510050422) (lf 1663051) (lf 1663051)) (node (lf 132507057823949) (lf 1153030367398641702) (lf 132507057823949) (lf 132507057823949)) (lf 3260771)))) (node (node (node (node (lf 1597573) (lf 3309943) (lf 1597573) (lf 1597573)) (node (lf 127554691563656) (lf 138552827412566) (lf 127554691563656) (lf 127554691563656)) (node (lf 130305886822541) (lf 76974940848136) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 16375513144) (lf 1974385) (lf 1974385))) (node (node (lf 9731907717) (lf 954855490918711336) (lf 9731907717) (lf 9731907717)) (node (lf 134702322573477) (lf 7822338313941447966760) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164807) (lf 17181016076) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 107758045757508) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 9297969740255699828752) (lf 1543675923) (lf 1543675923)) (node (lf 8389107757) (lf 8265006135112823734324) (lf 8389107757) (lf 8389107757)) (node (lf 827427) (lf 1062930883168305172) (lf 827427) (lf 827427)) (lf 3482023)) (node (node (lf 1351843) (lf 117659287601196) (lf 1351843) (lf 1351843)) (node (lf 12027736550504451858498) (lf 9298239993616737894484) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 13282160193960348811304) (lf 882795691481956388) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3522881))) (node (node (node (lf 2483200005) (lf 774708755769425936) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856059404) (lf 8264952079822667284510) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62128917192781) (lf 127552476479496) (lf 62128917192781) (lf 62128917192781)) (node (lf 111830139851395719213236274) (lf 720976) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1155085) (lf 954875276826345507) (lf 1155085) (lf 1155085)) (node (lf 65424633159703) (lf 6715398563727063498796) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054346960968) (lf 7305649321597894688782) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 14020088513050675347516) (lf 1044943972181147718) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14295670933) (lf 9298059812248247402512) (lf 14295670933) (lf 14295670933)) (node (lf 12953575599) (lf 7527136373262611120182) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 747680006884605974) (lf 1990891) (lf 1990891)) (lf 3211543)) (node (node (lf 125906229469349) (lf 100067638165556) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259987013) (lf 747682760227078164) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789159081) (lf 1044925280483475492) (lf 132506789159081) (lf 132506789159081)) (lf 3490125))) (node (node (node (lf 1543577607) (lf 12080144436) (lf 1543577607) (lf 1543577607)) (node (lf 11142112669538808283150) (lf 1117015863494180894) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16309182611) (lf 74772696924168) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576181) (lf 17181769832) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 918828891648401540) (lf 131951059927056) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339772813353) (lf 7822284272944942678060) (lf 31339772813353) (lf 31339772813353)) (node (lf 1663131) (lf 6125057704176870785044) (lf 1663131) (lf 1663131)) (node (lf 17249001663) (lf 129749754937432) (lf 17249001663) (lf 17249001663))) (node (node (lf 14429708439) (lf 94568603549726) (lf 14429708439) (lf 14429708439)) (node (lf 17248559293) (lf 8855337980866691924032) (lf 17248559293) (lf 17248559293)) (node (lf 16443580645) (lf 1044917583901818902) (lf 16443580645) (lf 16443580645)) (lf 3162407)) (node (node (lf 88859811120685952352403462) (lf 131953610063926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 140748629696550) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930605) (lf 891803990382542886) (lf 68727060930605) (lf 68727060930605)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (node (lf 16308936883) (lf 7379508369780556333096) (lf 16308936883) (lf 16308936883)) (node (lf 990909030104334484) (lf 90169349013516) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040562678857908) (lf 1044943972181000248) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6420178585566483398790) (lf 7822194185559232315408) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548467) (lf 7822239238048180518958) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 9932832788) (lf 6510338135) (lf 6510338135)) (lf 141304224751841)) (node (node (lf 1302559) (lf 105564391079976) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 7896125307828606435400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 7305658340891777351716) (lf 7449927719) (lf 7449927719)) (lf 3178809)) (node (node (lf 31338833174537) (lf 16644636744) (lf 31338833174537) (lf 31338833174537)) (node (lf 1925323) (lf 10402529336) (lf 1925323) (lf 1925323)) (node (lf 132507057627309) (lf 1098969576328790054) (lf 132507057627309) (lf 132507057627309)) (lf 3228009))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 57727112224777) (lf 131955086458956) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 1044942876092203076) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167116) (lf 140748629147686) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 40133315338247) (lf 16912769148) (lf 40133315338247) (lf 40133315338247)) (node (lf 1482805) (lf 8264961092519480180776) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 9076536751577721241612) (lf 1761367) (lf 1761367)) (node (lf 136905775538359) (lf 17180524600) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 44531361882121) (lf 9297933711458680799248) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564827) (lf 8855301942174068244526) (lf 1564827) (lf 1564827)) (node (lf 12986944728738600517712) (lf 882786895388934164) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141303956250817)) (node (node (lf 10671546511) (lf 123156577386536) (lf 10671546511) (lf 10671546511)) (node (lf 117111478853765) (lf 8265096218100487585864) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 11006312484) (lf 15638257863) (lf 15638257863)) (lf 3326265))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 138554572243056) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 9002749773083725561864) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662171752) (lf 13154058308) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13490069641) (lf 819754099167117364) (lf 13490069641) (lf 13490069641)) (node (lf 846776247694688404) (lf 9298077839840896450600) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 118211594469526) (lf 76971720179724) (lf 118211594469526) (lf 118211594469526)) (node (lf 136905775554793) (lf 1044942872669519940) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013723795) (lf 8855256889685120040976) (lf 12013723795) (lf 12013723795)) (node (lf 16980091061) (lf 8855337974269622157364) (lf 16980091061) (lf 16980091061)) (node (lf 942147) (lf 1098959680724205588) (lf 942147) (lf 942147)) (lf 3227913)) (node (node (lf 29140078370853) (lf 98967723868206) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430052551) (lf 85221278679048) (lf 14430052551) (lf 14430052551)) (node (lf 136904835915977) (lf 1098968476816965668) (lf 136904835915977) (lf 136904835915977)) (lf 3260741))) (node (node (node (lf 11074084997) (lf 1008895936393117712) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 7527136360068471586846) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843385361) (lf 74772159856648) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880243) (lf 16509747280) (lf 16577880243) (lf 16577880243))) (node (node (lf 112709673787531) (lf 92368640737296) (lf 112709673787531) (lf 112709673787531)) (node (lf 135801968418983) (lf 7084360466799689891884) (lf 135801968418983) (lf 135801968418983)) (node (lf 778315) (lf 9530179598) (lf 778315) (lf 778315)) (node (lf 141304224719069) (lf 1153055658313941062) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 47830836371475) (lf 8855391997673941401616) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226783) (lf 7896107283534492270646) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 107762206408726) (lf 1876069) (lf 1876069)) (lf 3408159)) (node (node (lf 8412526040113757855906) (lf 117659824472116) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333745223) (lf 140747891458070) (lf 57730333745223) (lf 57730333745223)) (node (lf 9150634525732254580904) (lf 1153051257985663012) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391829))) (node (node (node (lf 4764852231) (lf 13422362691) (lf 4764852231) (lf 4764852231)) (node (lf 855780147877691534) (lf 7379472340983537303592) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610133) (lf 1153049057083326472) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641205941) (lf 17181868148) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 96216999387271) (lf 6715326490739862650896) (lf 96216999387271) (lf 96216999387271)) (node (lf 1405158271937314856) (lf 8855337969871575646252) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 8389402717) (lf 738671708655091732) (lf 8389402717) (lf 8389402717)) (node (lf 2015422) (lf 1153056760107286632) (lf 2015422) (lf 2015422))) (node (node (lf 118209782145159) (lf 109961766567966) (lf 118209782145159) (lf 118209782145159)) (node (lf 680003) (lf 8855392024062220468288) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 8707754997987748134934) (lf 15906676901) (lf 15906676901)) (lf 3391789)) (node (node (lf 100617059360903) (lf 116561118134336) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147913) (lf 13288824902) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091627) (lf 882796791798988838) (lf 139104396091627) (lf 139104396091627)) (lf 3408225)))) (node (node (node (node (lf 286739) (lf 3309935) (lf 286739) (lf 286739)) (node (lf 128104447402121) (lf 123159530176596) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 10402594896) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 13153894456) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9740205152082650513412) (lf 864780749256523806) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638464533) (lf 1116998271978962984) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 108861046964236) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775440087) (lf 140753058463800) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1225023080250834952) (lf 7527055287578597376016) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 855787295240175770) (lf 7896161322331974303790) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1585320401457315920) (lf 1044916484390191124) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195139)) (node (node (lf 1843359) (lf 95669054717996) (lf 1843359) (lf 1843359)) (node (lf 125908377182341) (lf 8855392030659290234956) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 11006574628) (lf 15503777959) (lf 15503777959)) (lf 3522875))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 15771984011) (lf 7527046288075924013086) (lf 15771984011) (lf 15771984011)) (node (lf 13557612686) (lf 9002758780282980319240) (lf 13557612686) (lf 13557612686)) (node (lf 140753663525096) (lf 17181474884) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1138699) (lf 136351522775092) (lf 1138699) (lf 1138699)) (node (lf 9002857884217955877012) (lf 1117009267095404584) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 140746884317196) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905708437736) (lf 140750642413636) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1243039678052057092) (lf 7527136352371890192400) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362592311) (lf 8855355988668131672116) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 6125057705276382412822) (lf 1990885) (lf 1990885)) (lf 3375377)) (node (node (lf 88255274378863047984037892) (lf 112161863598126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118210990497927) (lf 9395462156) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789388489) (lf 882795692824231972) (lf 132506789388489) (lf 132506789388489)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 10940039198) (lf 13221601413) (lf 13221601413)) (node (lf 1062944631225090188) (lf 9298023791147809767454) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 8560172030501967134728) (lf 1728595) (lf 1728595)) (node (lf 68727329415221) (lf 901208) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 112711552868493) (lf 100065222246416) (lf 112711552868493) (lf 112711552868493)) (node (lf 135801968320663) (lf 9297969755648862617644) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007691) (lf 882783596854050830) (lf 1007691) (lf 1007691)) (node (lf 139104664527069) (lf 17180590160) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10256777044238822162438) (lf 9298122862643030704144) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1441187619047702584) (lf 1117009268034928694) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 127553416003606) (lf 7047258149) (lf 7047258149)) (lf 3522847)) (node (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 11141341222) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 11140726822) (lf 7449976939) (lf 7449976939)) (lf 3539287))) (node (node (node (lf 9597689991) (lf 14228414548) (lf 9597689991) (lf 9597689991)) (node (lf 104465350049934) (lf 8264916056523206393896) (lf 104465350049934) (lf 104465350049934)) (node (lf 102762974726248130400632852) (lf 81373255860236) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 107758045659192) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 96217938911371) (lf 7822176171160722800656) (lf 96217938911371) (lf 96217938911371)) (node (lf 1007677) (lf 8855392013067104190508) (lf 1007677) (lf 1007677)) (node (lf 15101305045) (lf 7305658332095684329492) (lf 15101305045) (lf 15101305045)) (lf 17249050817)) (node (node (lf 1237129) (lf 123155906297886) (lf 1237129) (lf 1237129)) (node (lf 1728707) (lf 1117010368217661504) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 1044917583902081046) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522861)) (node (node (lf 8486285992611741450374) (lf 16644571200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1044945627757707400) (lf 15838961772) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639725) (lf 1153029267886997542) (lf 139104127639725) (lf 139104127639725)) (lf 3539297)))) (node (node (node (node (lf 1138821) (lf 3195253) (lf 1138821) (lf 1138821)) (node (lf 1044928033423917192) (lf 123159664394326) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 17181139032) (lf 112713566560397) (lf 112713566560397)) (node (lf 1648379043718709350) (lf 15570108472) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 11342520455) (lf 819747502097350696) (lf 11342520455) (lf 11342520455)) (node (lf 93089501971846011145191444) (lf 8855337967672552390696) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103366625961301253300994070) (lf 129751768203276) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880247) (lf 891820484265033796) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731940489) (lf 9297942718657935556624) (lf 9731940489) (lf 9731940489)) (node (lf 8389140541) (lf 7379517383576880857140) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 891794095985967124) (lf 843877) (lf 843877)) (lf 3293443)) (node (node (lf 123158188507280) (lf 109962706092076) (lf 123158188507280) (lf 123158188507280)) (node (lf 8412670170696942895236) (lf 8855401042256591503444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282160193960349040712) (lf 134151425392676) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3440961))) (node (node (node (lf 1409392645) (lf 13087408144) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 8264925058224903012382) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 108860778528776) (lf 53331750395977) (lf 53331750395977)) (node (lf 17181843688) (lf 13288456262) (lf 17181843688) (lf 17181843688))) (node (node (lf 11476787339) (lf 963877534855512118) (lf 11476787339) (lf 11476787339)) (node (lf 65424767508519) (lf 9298167911833444024360) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549291054346977364) (lf 6125057700878335901710) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1007731) (lf 108857557385286) (lf 1007731) (lf 1007731))) (node (node (lf 117110136283283) (lf 7896107262643771342864) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309023) (lf 8855446060660679245876) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 8560027923010472411158) (lf 1990887) (lf 1990887)) (lf 3195157)) (node (node (lf 95119098552453) (lf 131953073193006) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646665) (lf 747682759824424974) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 891802892078989348) (lf 128108474212521) (lf 128108474212521)) (lf 3457353))) (node (node (node (lf 7231862348606289805445) (lf 11543273516) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1433647) (lf 8265096195010743402526) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 8560181037701221892104) (lf 14295916691) (lf 14295916691)) (node (lf 139104933028083) (lf 129757942218856) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7527046280383705464964) (lf 116557896908816) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1107986125593821334) (lf 9297978762848117375020) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810587) (lf 82473304375316) (lf 1810587) (lf 1810587)) (node (lf 1153060609204125884) (lf 140753863868496) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14429642899) (lf 1117024658647810064) (lf 14429642899) (lf 14429642899)) (node (lf 175926223028280) (lf 1135043457754038326) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852564517) (lf 17181098006) (lf 7852564517) (lf 7852564517)) (lf 3260709)) (node (node (lf 88858040197222780681601030) (lf 116560447045686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259970569) (lf 891803996086911014) (lf 57729259970569) (lf 57729259970569)) (node (lf 129758144315562) (lf 135251071254566) (lf 129758144315562) (lf 129758144315562)) (lf 3293529))) (node (node (node (lf 10134610055) (lf 15033172003) (lf 10134610055) (lf 10134610055)) (node (lf 7717969971) (lf 7822203205952626606120) (lf 7717969971) (lf 7717969971)) (node (lf 121510330671253) (lf 6051207673089068548108) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618382004) (lf 1107993268392067128) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10671480967) (lf 6715389541134645952528) (lf 10671480967) (lf 10671480967)) (node (lf 417835) (lf 8264952088618760306734) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 107762072190996) (lf 16980353237) (lf 16980353237)) (lf 17248952545)) (node (node (lf 1302683) (lf 95668786282536) (lf 1302683) (lf 1302683)) (node (lf 97926090784102505085681668) (lf 9298167925027583557696) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 91270471270436) (lf 7047274535) (lf 7047274535)) (lf 3424565)) (node (node (lf 31338833174565) (lf 117661166649416) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679563) (lf 2097307) (lf 1679563) (lf 1679563)) (node (lf 132507057823917) (lf 91265371340838) (lf 132507057823917) (lf 132507057823917)) (lf 3309923)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 131956428636256) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464516) (lf 78074452492296) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946281) (lf 16509747256) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 92918464454789) (lf 1134999476013858856) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915996881045) (lf 7896125290236420390952) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 882782497342423052) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 1044942872669454404) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422740499) (lf 7379517363785671557136) (lf 3422740499) (lf 3422740499)) (node (lf 12953559221) (lf 8855301945472603127860) (lf 12953559221) (lf 12953559221)) (node (lf 942183) (lf 1098959680724140052) (lf 942183) (lf 942183)) (lf 3547567)) (node (node (lf 1368227) (lf 123156845821996) (lf 1368227) (lf 1368227)) (node (lf 12027664485213765386246) (lf 1135043459767304276) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13282160193960214593576) (lf 891802890870915108) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 810737552788455440) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 7896026205547059920926) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 129751499767816) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896691) (lf 15570108496) (lf 16577896691) (lf 16577896691))) (node (node (lf 24740152582155) (lf 963886879429279828) (lf 24740152582155) (lf 24740152582155)) (node (lf 93696104730989123407855654) (lf 7379481350381815316524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 738668410120208398) (lf 778333) (lf 778333)) (node (lf 14020088513050675216444) (lf 108859033845830) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 117110136283269) (lf 8265060158517142978576) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581247) (lf 8265006136212335362102) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 747680007421476886) (lf 1925315) (lf 1925315)) (lf 3277079)) (node (node (lf 99517413499013) (lf 105565196386356) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 10403086356) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835670185) (lf 1107975676206186532) (lf 136904835670185) (lf 136904835670185)) (lf 3539277))) (node (node (node (lf 2617319431) (lf 12215148598) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852390) (lf 9298167906335885885470) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8929188018558074372242) (lf 1044909887320621064) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134706483601589) (lf 15838593132) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1171471) (lf 16644177936) (lf 1171471) (lf 1171471)) (node (lf 35737953558569) (lf 7896071249239915102252) (lf 35737953558569) (lf 35737953558569)) (node (lf 120960373571738) (lf 90169885884436) (lf 120960373571738) (lf 120960373571738)) (node (lf 2097398) (lf 1099008059235991640) (lf 2097398) (lf 2097398))) (node (node (lf 12282159239) (lf 95668115193886) (lf 12282159239) (lf 12282159239)) (node (lf 140750441922748) (lf 1117002671636152384) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 882787996242837526) (lf 15638241477) (lf 15638241477)) (lf 3260711)) (node (node (lf 100617059377319) (lf 16644489270) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745161) (lf 458779) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722466349) (lf 91264834273318) (lf 62129722466349) (lf 62129722466349)) (lf 3490139))) (node (node (node (lf 13355901063) (lf 16107462768) (lf 13355901063) (lf 13355901063)) (node (lf 12282388627) (lf 8264952085320225423400) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 738667308461096972) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 1098987168514752568) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 7895981161854204739600) (lf 1187857) (lf 1187857)) (node (lf 1548459) (lf 7896026214343152943150) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 127553281785876) (lf 6510338079) (lf 6510338079)) (lf 141304224751809)) (node (node (lf 10551816850382935736334) (lf 109962437656616) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 117111747322053) (lf 8855355999663247949896) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798663) (lf 747687704002871332) (lf 7986798663) (lf 7986798663)) (lf 3211577)) (node (node (lf 57728185999399) (lf 138551887888456) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663115) (lf 10402594872) (lf 1663115) (lf 1663115)) (node (lf 139104127590605) (lf 140748629082150) (lf 139104127590605) (lf 139104127590605)) (lf 3260777))))) (node (node (node (node (node (lf 548869) (lf 3162479) (lf 548869) (lf 548869)) (node (lf 57728185999369) (lf 16644669516) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162629) (lf 108857020432411) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368016167084) (lf 1044926380397887526) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 40134926016521) (lf 16912449603) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339638579237) (lf 8855256902879259574312) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587159) (lf 91268860657676) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130791) (lf 127550328864824) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224988445433233416) (lf 6641611572038928285712) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1466539) (lf 7896125293534955274286) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 891794094777892884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141303419248833)) (node (node (lf 855771350710796430) (lf 131952670539816) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125908377247941) (lf 8855392028460266979400) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 107763145932836) (lf 15638257831) (lf 15638257831)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 16913465468) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097415308) (lf 1153011673687425032) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13577312605488510992464) (lf 127556503011396) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 110512261177481) (lf 864790095440904244) (lf 110512261177481) (lf 110512261177481)) (node (lf 1098981675319574692) (lf 7896161319033439420456) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135254360342678) (lf 1062926485121794060) (lf 135254360342678) (lf 135254360342678)) (node (lf 141303956300009) (lf 1062957271447437380) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14161207443) (lf 1116992772810129424) (lf 14161207443) (lf 14161207443)) (node (lf 16980091053) (lf 1117002670830846004) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 140747421188116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260681)) (node (node (lf 29139809902597) (lf 100067235512366) (lf 29139809902597) (lf 29139809902597)) (node (lf 15503794375) (lf 1044920334828765192) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915945) (lf 1107975676205924388) (lf 136904835915945) (lf 136904835915945)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 1080953530431176720) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884109) (lf 8265006123018195828766) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192721) (lf 140746615619592) (lf 62128917192721) (lf 62128917192721)) (node (lf 16309182643) (lf 2097232) (lf 16309182643) (lf 16309182643))) (node (node (lf 112711552835723) (lf 94567664025616) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968418967) (lf 7379508371979579588652) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007711) (lf 127552879132686) (lf 1007711) (lf 1007711)) (node (lf 141304224719037) (lf 127550328864848) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 47832447049751) (lf 1117009265484791824) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564847) (lf 8855337975369133785142) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 108861718052886) (lf 7315726437) (lf 7315726437)) (lf 3440927)) (node (node (lf 8412490009117514285188) (lf 123157382692916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166964745) (lf 747687708499165220) (lf 48933166964745) (lf 48933166964745)) (node (lf 9150666052579047833768) (lf 1153055656032239652) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3539285))) (node (node (node (lf 2617434119) (lf 13691543628) (lf 2617434119) (lf 2617434119)) (node (lf 104465350082726) (lf 7527046293573482151976) (lf 104465350082726) (lf 104465350082726)) (node (lf 64327135043605) (lf 1153055654153191432) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641074869) (lf 17181884534) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9731956871) (lf 7379409277394614468624) (lf 9731956871) (lf 9731956871)) (node (lf 516157) (lf 1117002670293975084) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 8707601874500905631764) (lf 6241820749) (lf 6241820749)) (node (lf 17249050873) (lf 1153055660864077932) (lf 17249050873) (lf 17249050873))) (node (node (lf 7896026205551422750854) (lf 112160789856286) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1614019) (lf 1117009268706017344) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 82469278318614) (lf 16443547845) (lf 16443547845)) (lf 3440941)) (node (node (lf 127005338427527) (lf 117660629778496) (lf 127005338427527) (lf 127005338427527)) (node (lf 128106595131529) (lf 1269840) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873101) (lf 882796792335859750) (lf 132507057873101) (lf 132507057873101)) (lf 3473761)))) (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (node (lf 128104447385737) (lf 131955623329876) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114947140) (lf 127553751547984) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007367613317292) (lf 13288128568) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9740205152083120300038) (lf 1134996726899245086) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 64325255864357) (lf 7527172394363048755240) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 9395896332) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775440055) (lf 140753326932024) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 79724190736521) (lf 7822203192758487072784) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548349) (lf 8855392014166615818286) (lf 1548349) (lf 1548349)) (node (lf 1585320401323098192) (lf 882786896194338836) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3219847)) (node (node (lf 1581201) (lf 98967589650476) (lf 1581201) (lf 1581201)) (node (lf 8412670172896167502018) (lf 9298113888429124780108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108013067185733798) (lf 127554355527716) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 8855211861385427648542) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1654926) (lf 1153012773199069192) (lf 1654926) (lf 1654926)) (node (lf 140753663525096) (lf 13288210502) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1006739467) (lf 864791194952532022) (lf 1006739467) (lf 1006739467)) (node (lf 1098981675319459988) (lf 8855401018067335692328) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 48934106603593) (lf 6051198666989325418510) (lf 48934106603593) (lf 48934106603593)) (node (lf 140754200477928) (lf 1153049061109858372) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10182981059645083369476) (lf 1116998270368350224) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362592303) (lf 8265096207105371308084) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 90170020102166) (lf 1876163) (lf 1876163)) (lf 3408145)) (node (node (lf 88255274414891845003001860) (lf 116559910174766) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503909063) (lf 10403020812) (lf 15503909063) (lf 15503909063)) (node (lf 132506789388457) (lf 8560172045895129923620) (lf 132506789388457) (lf 132506789388457)) (lf 3260743))) (node (node (node (lf 11074183301) (lf 10603749406) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674252) (lf 8855355976573503766558) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839167571) (lf 1153029265873731592) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 16375513176) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112711552835717) (lf 105562780467216) (lf 112711552835717) (lf 112711552835717)) (node (lf 855784546461073558) (lf 7084369473998944649260) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608356753915930) (lf 882783598196326414) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664527037) (lf 1108013059601662032) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10256777044239291965446) (lf 8855446040869469945872) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1441187619047702584) (lf 1117015865104793654) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 10067230742) (lf 7315693637) (lf 7315693637)) (lf 3178789)) (node (node (lf 30239724216359) (lf 105565330604086) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 11141079078) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261412394) (lf 11140792358) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3178841))) (node (node (node (lf 10134560903) (lf 14227767363) (lf 10134560903) (lf 10134560903)) (node (lf 855780147877691534) (lf 8855211866882985787432) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319301) (lf 7231790286609372577804) (lf 134704470319301) (lf 134704470319301)) (node (lf 134705544077493) (lf 1062957271447273528) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671480971) (lf 8264898028930557345808) (lf 10671480971) (lf 10671480971)) (node (lf 516147) (lf 1117009267363840044) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 747678907372978196) (lf 15101305037) (lf 15101305037)) (lf 17249018097)) (node (node (lf 1220745) (lf 131951999451166) (lf 1220745) (lf 1220745)) (node (lf 1613893) (lf 9298122889031309770816) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1062931982679998486) (lf 7449944167) (lf 7449944167)) (lf 3359023)) (node (node (lf 8486322021408760414342) (lf 138551351017536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127556839325832) (lf 1269870) (lf 127556839325832) (lf 127556839325832)) (node (lf 130307900154029) (lf 891803991590617126) (lf 130307900154029) (lf 130307900154029)) (lf 3162467)))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 1204357) (lf 1204357)) (node (lf 1044928033423917192) (lf 131955757547606) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306960629957) (lf 17180876888) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503521126143666995246) (lf 15838576696) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 13490004103) (lf 900812295390167080) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025198314593337380) (lf 1117002670025539624) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 9396142092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805995245751) (lf 8560181070686570725444) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 79724123619464) (lf 6715425569931664982032) (lf 79724123619464) (lf 79724123619464)) (node (lf 4094074925) (lf 7822239241346715402292) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 8560181044298291658772) (lf 876645) (lf 876645)) (lf 3350935)) (node (node (lf 303139) (lf 112161729380396) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 1117015867118059604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807456308923179341512744) (lf 135250937036836) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473729))) (node (node (node (lf 2483134469) (lf 734173610343907344) (lf 2483134469) (lf 2483134469)) (node (lf 11068316684945203691532) (lf 1116988375703076894) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62127843418185) (lf 9127460872) (lf 62127843418185) (lf 62127843418185)) (node (lf 140753663525096) (lf 135253218738246) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 13624270987) (lf 1135012670153392192) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508503) (lf 9298239969427482083368) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549287205854937160) (lf 90169483231246) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1007723) (lf 1044943972181082182) (lf 1007723) (lf 1007723))) (node (node (lf 12147925125) (lf 8855337954478412857360) (lf 12147925125) (lf 12147925125)) (node (lf 4228243487) (lf 1117015864970575924) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 9076536757075279380502) (lf 1892547) (lf 1892547)) (lf 3277077)) (node (node (lf 125905692598437) (lf 16644423726) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453701) (lf 10403037198) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803273) (lf 9002902910864219226148) (lf 136905372803273) (lf 136905372803273)) (lf 3391821))) (node (node (node (lf 1105927) (lf 11677491246) (lf 1105927) (lf 1105927)) (node (lf 61026049810471) (lf 1117009266424315934) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309215443) (lf 9002902895471056437256) (lf 16309215443) (lf 16309215443)) (node (lf 136905641320629) (lf 15570157672) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 918828891648401546) (lf 117657408552976) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1107989974220062870) (lf 7379562415175108132908) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728715) (lf 7231799298206673846292) (lf 1728715) (lf 1728715)) (node (lf 1153060608667254972) (lf 140753998102608) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 10671546503) (lf 9298239956233342550032) (lf 10671546503) (lf 10671546503)) (node (lf 175926223011896) (lf 7527172407557188288576) (lf 175926223011896) (lf 175926223011896)) (node (lf 6778560549) (lf 882787994900561942) (lf 6778560549) (lf 6778560549)) (lf 3309861)) (node (node (lf 88859811084653856798556166) (lf 117659958689846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333810761) (lf 91269867634726) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941613) (lf 17181229094) (lf 1941613) (lf 1941613)) (lf 3342681))) (node (node (node (lf 11208351879) (lf 15033720928) (lf 11208351879) (lf 11208351879)) (node (lf 12282405043) (lf 8264925063722461151272) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 82472767504396) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150688575524852891828) (lf 140750642249784) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 11745222791) (lf 7084324422609508073488) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558540946620442) (lf 7084369475098456277038) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 108861583835156) (lf 16980353229) (lf 16980353229)) (lf 17248952513)) (node (node (lf 1269907) (lf 98967321215016) (lf 1269907) (lf 1269907)) (node (lf 97926681079912863791333380) (lf 1135043458425126976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 747687701855387684) (lf 7986864231) (lf 7986864231)) (lf 3359031)) (node (node (lf 22542605918217) (lf 123158724870216) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 107762541953080) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091597) (lf 1044926379995037734) (lf 139104396091597) (lf 139104396091597)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 16644833376) (lf 3154485291) (lf 3154485291)) (node (lf 990904631520952460) (lf 81372987424776) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856946257) (lf 2097208) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11342520453) (lf 918828892922937388) (lf 11342520453) (lf 11342520453)) (node (lf 134702859460773) (lf 8265060171711282511912) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164759) (lf 76971183112204) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805189939383) (lf 1062957271447371844) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10134659219) (lf 7527091316375616405520) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 9298023803242437673012) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 1044916484390453268) (lf 843843) (lf 843843)) (lf 3383707)) (node (node (lf 1400995) (lf 131952938975276) (lf 1400995) (lf 1400995)) (node (lf 12027736542807803314182) (lf 1135043460572610656) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136905372803303) (lf 90165859516452) (lf 136905372803303) (lf 136905372803303)) (lf 3178821))) (node (node (node (lf 4630814725) (lf 819744752043212816) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 8264961087021922041886) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843418129) (lf 9127706632) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443662547) (lf 15838576720) (lf 16443662547) (lf 16443662547))) (node (node (lf 42334217674763) (lf 963886881576763476) (lf 42334217674763) (lf 42334217674763)) (node (lf 93696104730989123407855638) (lf 7822203208151649861676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 9076536752677232869390) (lf 761931) (lf 761931)) (node (lf 14020088513050138345532) (lf 1098987168514900038) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 954862087049461892) (lf 8855355968876922372112) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819292335) (lf 8855301946572114755638) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 8560036930209727168534) (lf 1925283) (lf 1925283)) (lf 3293463)) (node (node (lf 125906229502117) (lf 109963242962996) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852103) (lf 85222083723284) (lf 48933703852103) (lf 48933703852103)) (node (lf 9150666052579048063176) (lf 140748494929956) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3244369))) (node (node (node (lf 4764803079) (lf 12214362166) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 1117024659587334174) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1744981) (lf 140746615816200) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 134156257230956) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 25840603766799) (lf 138548129792016) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737953542185) (lf 8265006130714777223212) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810525) (lf 738671706507608084) (lf 1810525) (lf 1810525)) (node (lf 17181884606) (lf 140753326932056) (lf 17181884606) (lf 17181884606))) (node (node (lf 14429642887) (lf 98966650126366) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 8855355995265201438784) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1153029266813255702) (lf 15638241445) (lf 15638241445)) (lf 3309863)) (node (node (lf 96218610196615) (lf 138550679928886) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754527527676485877768) (lf 1269816) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68726792233005) (lf 91265371144230) (lf 68726792233005) (lf 68726792233005)) (lf 3539291))) (node (node (node (lf 13356032135) (lf 16107044931) (lf 13356032135) (lf 13356032135)) (node (lf 16308953267) (lf 1116991674909098024) (lf 16308953267) (lf 16308953267)) (node (lf 1098995421161226388) (lf 7231862344203410636812) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1684411689229664310) (lf 5906235448) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 9346855575561) (lf 8264916043329066860560) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548443) (lf 8264961095818015064110) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 129752305074196) (lf 6376054815) (lf 6376054815)) (lf 141304224686305)) (node (node (lf 10551960965571011592206) (lf 112161460944936) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125907840344261) (lf 1117004871196311624) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 8560036937906308562980) (lf 7986798631) (lf 7986798631)) (lf 3227961)) (node (node (lf 57727112241161) (lf 116561923440716) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772246155) (lf 17180876856) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 1044926379995103270) (lf 139104127590573) (lf 139104127590573)) (lf 3309929))))) (node (node (node (node (node (lf 155655) (lf 3211631) (lf 155655) (lf 155655)) (node (lf 92919941079177) (lf 138552156323916) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 108862053744710) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855504637150434525356) (lf 1153049059096592422) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9740205138888510980100) (lf 774708756708950046) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325255864371) (lf 8265006128515753967656) (lf 64325255864371) (lf 64325255864371)) (node (lf 52232775720983) (lf 747674509326467084) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130775) (lf 134148203937848) (lf 16712130775) (lf 16712130775))) (node (node (lf 1225023080250851340) (lf 6715398548333900709904) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1466523) (lf 8265060175009817395246) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348696) (lf 81369229623316) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9482761497348356702400)) (node (node (lf 1302673) (lf 16644374568) (lf 1302673) (lf 1302673)) (node (lf 117111747289221) (lf 8855401035659521736776) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 108862657576996) (lf 16577781959) (lf 16577781959)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 7379454321087469649950) (lf 11745452171) (lf 11745452171)) (node (lf 13624729743) (lf 91268592222216) (lf 13624729743) (lf 13624729743)) (node (lf 1657386792527921232) (lf 129755526299716) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 13490266249) (lf 900818892459933748) (lf 13490266249) (lf 13490266249)) (node (lf 1098981675319574676) (lf 8265096200508301541416) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135254360244374) (lf 1098955282677628940) (lf 135254360244374) (lf 135254360244374)) (node (lf 141303956283625) (lf 107759522218052) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7748434236364146507923) (lf 9297978747454954586128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1135012671898681516) (lf 9298059832039456702516) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892581) (lf 1153049057888632852) (lf 1892581) (lf 1892581)) (lf 3293449)) (node (node (lf 29140078338053) (lf 105564793733166) (lf 29140078338053) (lf 29140078338053)) (node (lf 13490512007) (lf 140747891343368) (lf 13490512007) (lf 13490512007)) (node (lf 128108608430249) (lf 140748494667812) (lf 128108608430249) (lf 128108608430249)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 136350381768720) (lf 10000375941) (lf 10000375941)) (node (lf 846771849111306380) (lf 8855301933377975222302) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396716473473078755400) (lf 882780299124572168) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1108019665060905138) (lf 15570108504) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 95117487743109) (lf 95667175669776) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015642742935) (lf 7822230229749414133804) (lf 105015642742935) (lf 105015642742935)) (node (lf 778267) (lf 129751902421006) (lf 778267) (lf 778267)) (node (lf 141304224653533) (lf 129749620555856) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10256632915856606773254) (lf 9298113855443775946768) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564831) (lf 1117002670965063734) (lf 1564831) (lf 1564831)) (node (lf 7852597349) (lf 10066984982) (lf 7852597349) (lf 7852597349)) (lf 3473695)) (node (node (lf 8412526037914533249156) (lf 131953475846196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259986953) (lf 11007123492) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052578913616040) (lf 11140530214) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359063))) (node (node (node (lf 4764917767) (lf 13690830915) (lf 4764917767) (lf 4764917767)) (node (lf 96218677297294) (lf 7822194198753371848744) (lf 96218677297294) (lf 96218677297294)) (node (lf 102762974726248130400632900) (lf 6051171644292049518604) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461525) (lf 891820483057057848) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671497359) (lf 7526983229984559317008) (lf 10671497359) (lf 10671497359)) (node (lf 499763) (lf 8855355984270085161004) (lf 499763) (lf 499763)) (node (lf 8389369941) (lf 91269397528596) (lf 8389369941) (lf 8389369941)) (node (lf 17249050865) (lf 140753998102638) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237141) (lf 116558836432926) (lf 1237141) (lf 1237141)) (node (lf 1630403) (lf 9298113881832055013440) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1044917583902015510) (lf 16443547813) (lf 16443547813)) (lf 3457325)) (node (node (lf 6715398561535624495238) (lf 123158187999296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127556839325892) (lf 1269848) (lf 127556839325892) (lf 127556839325892)) (node (lf 132507057873069) (lf 8560172046994641551398) (lf 132507057873069) (lf 132507057873069)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919873962120) (lf 16644735060) (lf 92919873962120) (lf 92919873962120)) (node (lf 100344827939109294114947084) (lf 17181139024) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856929839) (lf 655416) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9740205152083120300036) (lf 774711505823563816) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64325255864341) (lf 7822320299542938452008) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 9395961868) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775308983) (lf 140753863868472) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9731956877) (lf 8855220860888101011472) (lf 9731956877) (lf 9731956877)) (node (lf 4362575925) (lf 8855401021365870575662) (lf 4362575925) (lf 4362575925)) (node (lf 17248821469) (lf 882786896731209748) (lf 17248821469) (lf 17248821469)) (lf 3260675)) (node (node (lf 1843345) (lf 100067101294636) (lf 1843345) (lf 1843345)) (node (lf 7822338331541218279556) (lf 8855401037858544992332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 129753378816036) (lf 1908841) (lf 1908841)) (lf 3375425))) (node (node (node (lf 2483101701) (lf 10939924496) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 1116987276191432734) (lf 1417261) (lf 1417261)) (node (lf 1622158) (lf 9127264264) (lf 1622158) (lf 1622158)) (node (lf 16175169768) (lf 13288276038) (lf 16175169768) (lf 16175169768))) (node (node (lf 9597722763) (lf 900819991971561526) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 8855446054063609479208) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 81373390077966) (lf 53332287348809) (lf 53332287348809)) (node (lf 140754200461544) (lf 1153051260133146692) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 12147925139) (lf 9298023783451228373008) (lf 12147925139) (lf 12147925139)) (node (lf 4362592287) (lf 8855392017465150701620) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 738672806019235862) (lf 1876131) (lf 1876131)) (lf 3457297)) (node (node (lf 88255274414894044026257412) (lf 117659421818926) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430036103) (lf 9396248588) (lf 14430036103) (lf 14430036103)) (node (lf 136904835899593) (lf 882795694300626980) (lf 136904835899593) (lf 136904835899593)) (lf 3293511))) (node (node (node (lf 13221666949) (lf 11275624488) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 1117004868377739294) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 891787498379329544) (lf 14430150867) (lf 14430150867)) (node (lf 13724936101522781798484) (lf 16509747288) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 774698310208405636) (lf 109960827043856) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1107989974220161190) (lf 7822239236948668891180) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810643) (lf 78072708268046) (lf 1810643) (lf 1810643)) (node (lf 1153060609204256988) (lf 1099008059235991632) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10671546515) (lf 1117015862554656784) (lf 10671546515) (lf 10671546515)) (node (lf 1441187619047702584) (lf 9298167919530025418806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 134150485868566) (lf 7315693605) (lf 7315693605)) (lf 3195173)) (node (node (lf 30239724199943) (lf 109963377180726) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333745221) (lf 91269867438118) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 127554489745446) (lf 15906726091) (lf 15906726091)) (lf 3211609))) (node (node (node (lf 11208302727) (lf 14362632278) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 9297933724652820332584) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 666609716033650700) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618513108) (lf 107759522054200) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11745222795) (lf 6420241635954756255760) (lf 11745222795) (lf 11745222795)) (node (lf 516139) (lf 9298113870836938735660) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 747678907909849108) (lf 16980386013) (lf 16980386013)) (lf 17249018081)) (node (node (lf 10067542152) (lf 16644292638) (lf 10067542152) (lf 10067542152)) (node (lf 46734412161093) (lf 8855446067257749012544) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 82470754779158) (lf 7986815079) (lf 7986815079)) (lf 3408175)) (node (node (lf 8486322024707295297670) (lf 112163608428616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127556839309448) (lf 16375832692) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104396091621) (lf 8560181054193896308774) (lf 139104396091621) (lf 139104396091621)) (lf 3195235)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 127554691580040) (lf 16644751446) (lf 127554691580040) (lf 127554691580040)) (node (lf 121509793800333) (lf 140753864188020) (lf 121509793800333) (lf 121509793800333)) (node (lf 1648378493627318318) (lf 901176) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 110512261111943) (lf 918826693899681832) (lf 110512261111943) (lf 110512261111943)) (node (lf 99517816152213) (lf 9298059825442386935848) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038389123694614) (lf 134149814779916) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 1153030369411907652) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 7527082309176361648144) (lf 1204243) (lf 1204243)) (node (lf 8389107765) (lf 8264961099116549947444) (lf 8389107765) (lf 8389107765)) (node (lf 827459) (lf 9002902902068126203924) (lf 827459) (lf 827459)) (lf 3449251)) (node (node (lf 319523) (lf 116559775957036) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1117024663211212884) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 17181212708) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 756694357259911184) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865973856059428) (lf 7084360459103108497438) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535388905489) (lf 9127526408) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986913395) (lf 17181491270) (lf 7986913395) (lf 7986913395))) (node (node (lf 7453250302387237781643) (lf 136352864952392) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30239992635415) (lf 1135043456814514216) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549291054346977352) (lf 7231862345302922264590) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2072701) (lf 140750776565830) (lf 2072701) (lf 2072701))) (node (node (lf 14295408773) (lf 1117002668414926864) (lf 14295408773) (lf 14295408773)) (node (lf 12953575607) (lf 9298167918430513791028) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 91269531746326) (lf 1892515) (lf 1892515)) (lf 3162391)) (node (node (lf 99517145063557) (lf 138550143057966) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166964805) (lf 85221681070094) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803241) (lf 1153030367264423972) (lf 136905372803241) (lf 136905372803241)) (lf 3457357))) (node (node (node (lf 1006706695) (lf 12080930868) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 1117010365935960094) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 1153030365385375752) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576213) (lf 134155988795496) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 918828891447050372) (lf 123154966773776) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737953558581) (lf 7527136367765052981292) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 675621313334919188) (lf 1728667) (lf 1728667)) (node (lf 1139544861982818492) (lf 140753058463832) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12282224791) (lf 92369580261406) (lf 12282224791) (lf 12282224791)) (node (lf 17248559295) (lf 7896107289032050409536) (lf 17248559295) (lf 17248559295)) (node (lf 15906709733) (lf 82469278122006) (lf 15906709733) (lf 15906709733)) (lf 3326245)) (node (node (lf 88859811120682653817520134) (lf 123157516910646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852041) (lf 91269867700262) (lf 48933703852041) (lf 48933703852041)) (node (lf 68727060930637) (lf 882796790993584166) (lf 68727060930637) (lf 68727060930637)) (lf 3359067))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (node (lf 12148170899) (lf 1116988376374165544) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364932) (lf 6125057699778824273932) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298262528114529304756) (lf 108857557303352) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11745353871) (lf 7527046280379342618640) (lf 11745353871) (lf 11745353871)) (node (lf 1564861) (lf 7379517380278345973806) (lf 1564861) (lf 1564861)) (node (lf 1135030266232471756) (lf 9932767252) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 141304224751857)) (node (node (lf 1269899) (lf 100066832859176) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 7822338331533634011208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 7231871364596804927524) (lf 7449927751) (lf 7449927751)) (lf 3424567)) (node (node (lf 57727112241189) (lf 131954818023496) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 108862053597240) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091565) (lf 1062940778772955174) (lf 139104396091565) (lf 139104396091565)) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 7181033515) (lf 138553498501216) (lf 7181033515) (lf 7181033515)) (node (lf 1062962225558880396) (lf 1153003977105915912) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913489) (lf 108864805060676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13490004101) (lf 918841537910636588) (lf 13490004101) (lf 13490004101)) (node (lf 134702859460757) (lf 8855355982071061905448) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 1062926485121597452) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 1098986069003206724) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 7822239221555506102288) (lf 12013707411) (lf 12013707411)) (node (lf 16980123837) (lf 7527172400960118521908) (lf 16980123837) (lf 16980123837)) (node (lf 843811) (lf 1062930883168370708) (lf 843811) (lf 843811)) (lf 3178761)) (node (node (lf 1466531) (lf 16644407340) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 10402988040) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 1044925280483213348) (lf 132506789404873) (lf 132506789404873)) (lf 3195205))) (node (node (node (lf 9463472261) (lf 900809545336029200) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125901) (lf 1116992773749653534) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192777) (lf 134149546344456) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662515) (lf 901200) (lf 16443662515) (lf 16443662515))) (node (node (lf 42334217707533) (lf 136353670258772) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730988573316399126) (lf 7895990184446622285868) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1007709) (lf 747675608838094862) (lf 1007709) (lf 1007709)) (node (lf 114852565098911132447113276) (lf 140750776631366) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1237015) (lf 1117004867438215184) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 1116998272918487094) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 8707610882799672016918) (lf 1990819) (lf 1990819)) (lf 3326231)) (node (node (lf 125906229436549) (lf 112162266251316) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874311) (lf 10403102742) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150666052579048063144) (lf 9076843009546522525732) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293521))) (node (node (node (lf 1543626759) (lf 12886237248) (lf 1543626759) (lf 1543626759)) (node (lf 96218744414351) (lf 9298239963929923944478) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610181) (lf 1044909887320686600) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028053) (lf 17181802604) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 96216999387275) (lf 6198817656675055681552) (lf 96216999387275) (lf 96216999387275)) (node (lf 1405154423445291048) (lf 8855301941074556616748) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 6510321749) (lf 7231862348601457147924) (lf 6510321749) (lf 6510321749)) (node (lf 17181884606) (lf 140753863868504) (lf 17181884606) (lf 17181884606))) (node (node (lf 14429905047) (lf 100066161770526) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 1117004870659440704) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 891795195497594902) (lf 16443613413) (lf 16443613413)) (lf 3326247)) (node (node (lf 127005338443943) (lf 109964048269376) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595147973) (lf 1007672) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016382146554406048989228) (lf 1044926379994841126) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3318163))) (node (node (node (lf 1122313) (lf 2031779) (lf 1122313) (lf 1122313)) (node (lf 16308920467) (lf 7379517376979811090472) (lf 16308920467) (lf 16308920467)) (node (lf 9003002017000365523092) (lf 7305649320498383061004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130803) (lf 129749620490296) (lf 16712130803) (lf 16712130803))) (node (node (lf 44531361898509) (lf 8855211853688846254096) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564851) (lf 8855256906177794457646) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 134150351650836) (lf 1843297) (lf 1843297)) (lf 141304224686273)) (node (node (lf 10551960982613777399830) (lf 116559507521576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 112713432342661) (lf 9298077857433082495048) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 9076545771971115532324) (lf 6912794663) (lf 6912794663)) (lf 3277113)) (node (node (lf 31338833158153) (lf 117661435084876) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 891820488761327684) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 1062940778773020710) (lf 130307497500845) (lf 130307497500845)) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p29895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d407c476b8f361daa7ebc56903913f5623784da9fa702bc0674fd18c7619c27e7c33d05993f3605f8a008357065401a823303553f2e05780f89c7f02bc069461b9c7a38fc30d8e3a9f93066c0f7c58903dd3f1e19c8f3e9f8b0d9427584ed07291e2e17a879b0f151dde40d87769f870924128822301a13f0605780d09f7f05dc0684fbd88a2191a409c81f10253eee0ce8223004d3eae02e8faa9f730acc0eb4fb78afe0e761af839c902b202440a4fb584ea0c2a7d9c7990e3d3ec60358f8e9f5f207c3904fad8f321fd23dfc7df0f7d3eae1af839d01121ea63d4881d0e3d3ea602283929f4f150432084da9f4b06543d281ae9f470cb41a64fa186261ae21bac35d06e931b601a803d18d90e661af83989f3f20743d44f9d89a6136420e4f9b832a06aa35cc6b10d713e6635883170d713e5e1ae854907960dd27cac63d09b53e4e145854b007206b27c8c549079e165a3acc2df0eb220743bc4f8f844202cc07c4f8d8cd61b4a7c5c159030903661a386e081ab035400980d89f133df42834f8789e20dec20e4f858b6a18d2333c6f10dbd12d619684b48caf199c32b85409f070c642ee86bc9f030c4c27184f91eff14247bec3511ef71f9c3f487969ef3137c25885029eef0cec3704f75892a3dce38b87449ee313d436a4f6f87f21b8418085d29edb1b4c36a863b0abe15027b5c04f071d1c36390870b801e1c343854f69868a1b8a7b1c55b07193d862ae82090b813d4e2a581aa9bb70d0436e40818102040c6ed4081820601740408e2c9e6f11b423884da9e6713fc0c94f2b8166097c07c4df984fa0c2a5eac4f108411c4633286aa810302047b444b586260d42041c74f0ef5020604082cb058e1b8a040c10317aa388402b8cc10b16066c1b387110102020c07d807f00aa3ce40f6825f04c2059c67b8e0f1c7237e41ef820907623624241828b168e12d42318e450d4e39026fcce3f04a6060c5f283671ec238ea5eac1030b16066c3888081010601fc02a8bd51e7207ac707836d0b160d9c02a816702be33dc71c83b107de37e47a94bd58206015c660818317ca162c0cd87110102020c07d807f04be098479981db0582383c185836d06ce01540b3815f19ee38e41d8846107de37e46c4855d17aa0a0c0e18241063a064c71e84ff08163caa5eac00700022f5416f4df98aaa0024000846105160ddc79b82de9bc7281405f899e8eff20243bf471182061c446edc0591a8d1c46081805d0e2238b265fc365033201440134bd5825a1ccc3bd47118e220abc0818081010603ec02d805700fe01541b38f631e72378c5ea8cbf030603e42138167002600846768ddb1be60594241849f09360e8c26d8df9072615942ad85690d56085454a4f639ec63da6081805b1b953d9e2b08415072937e622e8471096a0a3c6fc4f6589e2136a7b1c7110206020404180fb00ae01fc0b38cc1055e01540cd858b03da0d9c05c825f1c4233dc7078e3917ca3d8c71d83df0ab608241d88d89084e120c24d828b09b612d422e8463071a390420a8e3d0ba6092c119854115ca195456244b5800e000425a4733903e1cca7b1ce3f17ca098412f8183055e01540cd858b03da094c1b3858f1ec315b410c8051084e03bc0138123024a0c2c26d8f611c7a151430d85cb0b2e18543fa8805903a20127b0c0510ad210541208395039213ac7afc31b03253c6e2b48051072112d60968f1b09693d763e7874f903e1d3a3abc11f06151c5638a8756816f05dc05b4f5b81f6064a799c1030102020c0b3805b00ba01540048007000238b46e58cf71c1e38e40cd858b08c238fc0f68f5b1c7608246c4855505163ccc1bb4f5b801200042a4856d0b2e3c641bb4f598ff61f4640487d09eaf0a3c5984f5589da3d161f9841c8e8300840b247359e8a1d02388c2af0206020c02c805b00ba01540048007000238b46a38dcb02ce066c2c58cf71c7207b4230812b0e6a1c443d183770a92155471d8f538412362238ec7410e3a1f842844f5189c627ea7a7c1ef0b121b8a7a6c58903d93d2e0cd81ee9e93062c4b04f4781ee09a27a2c82d0fc13d0e0988137004d3d0629c86709e7f08841344f3d89e211e279dc7c90a113ce60cd858b03dd3cde3cf881f0ef53cd6276841c9e6704b4798c7a310121cd2401c81710053cbe31d866e9e373c6c3994f2d8c5238ea795c009000212e478e83729e53207c3cf4f278b1607b23e3c82d0f8d1d8e41287628f93208c3f147178e2e1f223d2c7a50fbe1d52792c4f508453c8e18e8f0e9e4316ec1f74f1f896a3c763cf8f1b903e1f3a78cc79f103e1fda78bc22104c93c562c085bc8b8f08842ff81b5049117162e285270b8d203609d838709011c6638c880c9e270c141364f11833a067c1854f0f84420932786c3f709b53c2e19286010dad3be61958ef89e131c6439781069e0f3bec1a64f0583620c841234771904a1dc2781c36906d6136a780c2751df93bfe18989fa9dfb0884190830a9df7208c3c84af7865a0cac57b4ef984e20af23f6c56507251e6640e87588e371c6c3cc47098e121fb4292476d905a1db277bc11d004d3bd6227847a9de706dc10a4823904a208a778c171065e0d440c08eef8f1e3bb641687408e931fa43a44eeb85f20b3a1aac32104910d4e1aa82e506a514360b884fb065e05fa285c50d0976142a774c3f90851) (ReplayFast.packedGroup 6 0x5b4169808d00be166c6d58db91b7635ec65e8d9c8b37017c2cd881d01fe31f463d8c83197a31da2cdcdbf1afa0ae42cd481d99b2366466e8da51aea0d742a482b9103933666958d7719b235fc1ae8549056a2076246881c9a570ac40fd902914fd02366998d2f1a6234d4695854900c2023265ec549011932ce77c8071104a36b46d583cb1b712d0e658807105aa20b465e8cb3057212341698b428b3712345a145998b36144c2cc5061a0c210ba834cd2d1b16419e245839b0f5a1cec80d8cdaa0cb1584827506388ea1fb2830c071008a0ec4293881f0721417e0388824a0af0fdc05b5053880e0dd2823c0ff18f1409678c8fdca00b36642038c7a9b5b0f541e48dac9ff73bb40bf4ff187f610b27eec5490b293e4e7c98ffb1fad3bae775835a9f07101c7cb4f538ac20e427a7c4d508553d266c681fb1ae53be677c8db3076a36aa77cc3c9077a36a2416c58b076120962c183b09037134421548179e06411a408c3e120ad02362b9808c8eb3016c3ac480f80d24092406c3191fb920060cd8f4e8a33019428c47ff86ca3fc23f9c1951ea51fc63588f828fd306447a447e789e220320bdc17102f506060b881808d7f1ac435f41af832a06ba0d6c19503590dce1ae837286f30d741bc47df85ae3be20bfc17102fd05f60b8817c83b3065c0ec41d3832e074a1cfc35f073d07560cb81d48d771ac435d43a186be0e8235ec6b10d791f761e790528f371a84802474b8f361d2a398c79b0e611e263f487888f731fa43f3478d8fd21ee23c1c78d0f051ca63c687288e271f7c38947d38fbe1f4a3d7c7df0f5d1cf63ef873c8b9b203c2e647b7901e1eda3d9c80f0f651cbe407872e8ee7206c3b947db904a1f6a3c3c8250f0d1c3e412870e8f6b20943da4639905a18e23ebc82d0fad1dd641687748f7b205c3de4639902218e22e6c8010b991f6e3ff85cc8a4b1fcc29247d98fe21492266c7dd09991f5e3eb84cc8f131f6c26647878fb2133217ac78905e91c3e3c382f4801f1c3c00747138e26003a7ffc5390c093f5e0348ffe85ab0d9c16a4fb783323f5a0d5c54f03553e4e0348fb698db00e46364f8b82e63e2a7b5c2011f253d9e1b28f6a9ec70d947b34f6186ca3d8a795c5851ec1116e03a8f2a824f05d4093422d833a08b20f5c19b03d507a60cd81e8839306640e441c78332071a0e1c199038507160cc81c483cf066c0f3438f86ca0e3a1cac36507290ec61b383b08503067c140436b86d6116a0e0c199038106160b9818487230d941c8438d86ca0e327a6c0791e9940de2c390369e7301f479c4f1b86ca3c6a785c4f51e1541761828301059d416e22784a09f5b053c0134251879e3eb2125c24b05f6094282cc4d10859415e02283670aca3ea41c8847108da40c282acff71e3a12e27f7c3cf1fdd414e01d8feea02715848094f01867a3c023afc78d0ebd407e0fd901ea0a30fdc210504f87e610827d6c03b1f223c647f7480983f62022046c1fb011a3eb42cb4f4d83360b2c7a6504d8e161eaa39fc73f0295412e1f98428a0931f8c3e1c8250f853fbe1ae85491fdd40f61af903ca08f3e5426d812508b54116010813c9fab048426d447388e63f521bbc35d06ed075e0cb81d6a03f065c2b9901ea0870c8c18541ef80f2066c16581eea00b157c8025041805a022a81fc0ef004d40f6245839ea07702c426d50398b9e136a81bc36700f6127c1d8475b80ca1d6a81ac4f108f540ce239816ea0630fcc26d475983f20acc3ac808c8f0b20b43c282f4a05f118401d812ca04b122c812502d851e1194096502586be4092815c323054540960fc857f204a0ac47ff457d80ca15f43ad4f2783363c9a814c0a11235120634782d288fb11f426784808e7f1cfc3c687d4a04f1a3c253439386ca0e4a812cffb073d408e26a84a0a04315642e1481d8076118408c837702961e7439bc81d0e6d146628c8513203f0ac40eb501386ca012c809481f87e610b2046c19701191e7e3cf8461103e1f3c25c501d8ab616fa80dc1190295406629a90178a6e009a7fdcffb0f5d40561b3855700960f7c809c4190721404620b841309b5403e24c84daa01b011c068480b8cfe1502393c2c305920c2a309c7271016184a805c5131f5540261ef85c08fdf207c3f7852483db066c0f650078b060f7c2ad85c290171f7c4054fb98006052a047c19700b602362be8fb880030234000808e9ff33fe430150058c761b04337500384520c2a7d7cfaf0f3d40060188ff69fff065c2bf81d68af70d7c2bd8489073d3ff6027816e90130ac4147875910113fee3ef875c9ff314e43374ff786ba154422f83769feb1ca43c687b107390e6e1af839a9f530d9c1f08fa89fe7113c2524ff18c7615942a04fef88c20dda7f5cfeb02951fb61b287ec9fdb011c7e04feb8e761eb27f4c7df0e4d0b562c3807107610b4e16982ff05a93e4e0ca8f929013065c2b9806503ad1d6e0cb81190562075c0a5875b0e77202439d42ad836e04ec154c2ad05f20aa27f3c3a309413c9e03e8f269fcb05642524b1d868a1b82561cacb163a0c645614acb86260c3c1888aca9bb71a246ed4fe3833201240e04fe1865e13ec7c44fdf87e610aa33ccc91191a187c64a46738c9a283a306c6790a5619ca304c60d0a5218227eec6b109d202fc7c185dd04723f6e4138767901e1d9a7ecc42f0852)) (q (ReplayFast.packedGroup 6 0x227c2108bc7046622742048be4913f2eb45f584d902ea134c0bb8199197e009c2118be1081621a244ec17502ee227444f8026a2cf0f841ef82129f1b13cc1918f8ca2cb162c03e9096a2c7076c10b5161827205ba8afc4b1126d45762f285f10a81456e2b0855f08ed1e4e27190e48eef1ddc3c95159833a066c131515786fe0fba8aac44f08f1454e1509138a2a3089c134514f8bde178c2a0514d8cb219a42a0514b8a66149c33a51498a16041c398c7310fd5451e26a84a4a28b06048a1c7350a0d45061f98422a27f076c133513d81ca0ebc217510181424402869c2fb05ee0774869513b8a7219da89cc567039144de34385b70d5909ae34386de84cf09ac1808266a26b054c252513381d209a2898c6ed225f1a1c36d512d8d0e3da2895c077076144a60ed82d2a2331bcc58e4b478d364462592cb2505ae2d1a893c60d1cc541760ed905d04c9133638d84cca24b1bbc58e51238eda0962890c58903d1447e10e880ca23b115c093511b80ea079a88cc15f05a1445e1fd80b6a22b13a435e5113843a4262888c1210c820daa887c7850ec208da886cd971cbe158c0e14503881e130c281510b85e60a52884d037085d441e10e82388fe313a43f851058dda376a881c0e9085944062db8218a1ff1be487ec6610da543ee1fd80e1016d1c4e0f18fce8a4b1c4c29250f98d261a6487bc5f30bce150287ac2dd1f4543ce18b864d0d7543b606390eca1e3088407490ef868a09a2876c0c1004d43ae0d8820ea1d309d415350e78ac20e4a872c34d21c73bec35e50ada15a1032870c13908f5437e0e582baa1bb1ddc3a250db8aca0e4286ccf39085d435e2298126a1ab07d46e750d381c6098a868c1b1219a433e3608248a19b06c415250cb889e128a864c3ad0a81431e0e682baa18b04a415450c380ea009a860c5f70da942fe41487b90a0542f62fc80cb049942ee7ed8236a1730c1412450b7889e11da85ac301049142ce261840ea1630ce413450af84e21e12856c78d1051209e2b381c28f6f209c3db840ea15708943014f5388f611dc0278f52a153157c33890a78a72180a852c1db04c5428e2ae81c2a143070c0e08527002207aa84fc72f0e8d1ea602d83c50afe022c3d4839e9e3f118401d8f1f06ed42762ae909b8086071282fc3e320bd40262ad9008a087420414680829def01cc77b4fef8cea19bc13a9042823f047c14040818102022a7d7c02d20823ebc7f750998f0a1d8411c503d805a0f4481e508b8ad2422a31fc30b0c7e0a0284bc56900a2407a84ac04d0ace0a840e350938ad201441ca50918f220d3a847c02b1f554236116830a8a5314e4294867481030204000508b80a20e4a831c55506ea3e6c1ff822f1c7d409602790628413082481250898ab641da843c42709b542061469080a10b156435385bca10715541ba50818aa606b2829c55520a541fe2bb802b02063eaa83ec139054d41ee1fa85d2a0f309d4168408381060b7a7d9c57900b6040412b80891f66075283bc3df072141d62c581eaa0e715dc02e802b02060e743d48086a0e3019415881d6a0df159c0e3506d84ea0cf41684f0f86423c3a835c0cb083d41a609c8ef4a0cf054c0935061841a010c0379024a09b15740e25047889e136a38ac03d0aaa40f414587a70e2a06b281ec46106ed0b8e04182e2a053122c1de839ea04b16142ae901f83da07ac0e38f01038940162b481c69f270c041264f838ad20712019c119015a00cc1af904d01193d2602181c09e3301c41f180a89df31d340d6442580b607f4820441f883e13442124cdd807633724a7c58b01d207aa4a4c949129e12ac4a24dbf8bf218ba6bad025006d094622c8643024d0236033903c80c7194c2a04061996a01846ba820b00de16140f682af011a0ecc0b6816b04a2018c8344dbb8a0e1e1c3f14d759aea36e61cb842e9b5b09d41514da58b1207aa6bacd871b1602341f08d751b1935fe11485409aeb05b404683b31aea36226bec269060a089c01381271af713542164d759b0a336c2a487dd1e521fdc65985930ada364269ac4d9085534ce23a83949a5f14c43014d2b9e32164a030c061196931ce3528d9680c302340b58d8900c20f8c217425187c6361a030c3b30b3601846968c731ae501866b9859b00c20ecc6c58d8707c209446c64cdd88c20dca66cc5590b021a8c2df4cd187e6106a65ec341061532b63e887ac8af715ec2448cac997713bc3674cad8f5a1f4425b4b5780ca407a3cfc79f0fb909462b98cad0fea1e640b6857316ae407c698825119a132e627584789967187c6c84cb182861c2a656c5970b32152430f8dae96af367c2b98b56990704cc0934037806e3e0a639cc731b0531fe6c5848d1b2931de022855b07210236046842e98e70ac47c9408d80e220b4412808d007e044c10880a898cf10b45bcc3f316ef02c40684b579b3233746cf82511b392d0e105806f0151207613d81268b373d246c1408da0c205ac6c48cb3011a319c65b8cb11976101c5a18cb909162de40b68cad08c22e04278847909aa1072046c16d011a417c6c49061196605ac40d8f4f08f23d146c5816d20be207402f859b09162de48028b57208e24ca5abc48b02da02840c68a9116ae0b6c833459b9b5231fc2cd8ce0903b31cc6988cd10b37101c2308b76811b10bc6c49061196605ac03882d5105a) (ReplayFast.packedGroup 6 0x16c013819917891fce51d8bcf0eaa2f4c046836720ea01fc45d81a104262f4404480570fe52f4e5f5817701f6033c5de87a517811fce3f9808897a32fac5d9c7211e522f023f9c17502ee015402d80271766043c41b4755811a0d9c83a8bcf147622ec0bb80d71f7e08bc07d8bd10fe61d547f4808900b6015c0878bb297a32fac0bb80d704862f1a5e7ca3b17622faa5e0c3ff08322f947cb8be0977b22ec5f5822f04861fcc5e34bb182ee2ec25dcc22f01ad2ec60148031005e2f845e384190486035a51dca3b17c6006402a880f11762fa41e38571211e15c41e38ff520322ec25c0cbe907a62f820eac57903aa095c5da4a3b803201dc03e88bb17962ed45f48bad17ca00ac1ec8fb317d9248679d86bc917b1f2435e48bb97d600ce01981f109b222ec4588019173e3fdc5e581f917b922c602488b0917700cc5cf9177178d22ce5e58bc703ea2e7a458c56304860712019c16b02da45f48bf81f109ae00cc49083e507c6128c4588be3177e135c269847917ce05dc0ba806f0336009c24588bd177611845f048b189ae128c1818307059a2efc45d82b117ce2f8c245809502ea05dc45888b3004d22ee26b84d308f205d40bb8bb917ae2f4c45d8bd0924307c48bf8033176e2d0c054806b00e22f2c5df84d709460c1c18182cd06120ac41318be717c62ed42458a3b124100ce5c08033168601bc089801880672f3c0198bb78226024400c4b8197f62ef45e0817509a6135c0bb83e507c611e45fa84a317ee22ee230848b117a22ec04a802680672f04032819717f62ef426b80a900d601c45db84a317ee122c2bf8b8120262fe45d883bd00652e065fd8bbd09a6135c23c8bf508c20edc5c0517da2fa45fe008803f003145f65f481f122fa2f2c0fd8bdca2fb05d40bb819b00de0d94013801906ce044c1f380a8a2f7043400c4bf182ea05dc5f8453b82ea05dc29d91738a7a009a604c4d900d630228b6c30905fa05dc06880d5009209228a9c03f015141d60ba8177033601f4013505384921364269817701aa033c025841a9fef01d47fb5019840a00026bac5790c3e0f2c0fb8d749fef01f42154f918766021a7a0ceef069d3c7e03e90748ecf1d9c3ca4cdd82e6064a604c0710855300e1a481929803155c2e04bff8afe0e82407c01906120c0c26b8bad101e2ed407e8b9f00da01bc0388bbf04c62f8c5f384a3091628ee5e58bbf06060c1c0b98bdd059a0ac451d80dd15f5203e26b806b00ee01d40398b9f17c62f2c5df880f17ce128c1e2848b13e5203e5f383b3101e2f725f7cbff17de0ee41e78c0697ff2ffc60183c318012fbe5f78c0897e314b4297802697df0edc6084a9986ce10a21b2c17502ee0d94022802691731b94369489d81d20452434c51106b6064a3d4d03702dd1e9e0af816e8c6f3d04302454b809a454a046c4d908510206015808080332eb400c8be917ce2f7431b8b9f005608141ed80810e423fa43a787fd011a0d941b38be117c615c47c8408d811a2f847c8856d17d902360ba8177197e02345e380270a96066c2cb8573179518de00c8be90c6e06640cd8bcb04221e9a31bc01917d22f9c5ee86370f5205d40bb802706ca0d9c5f08be30a9205b40b58bbb177e122c78f47a9808a010c0208be1178e2eec10087148f4f066442781f7178d18de1ea8be48aeb06ec123408d80a2013c5e38f6b1775006626c817509a605dc00c808d004e0d945f2841d175a0d945f0840710d102365f38bad03322f1c01a82fd0612091c29e819b0032026c44e85570aea07c431b83b30b72181c5f28f9d22ce0f945f18b9f00ba0234081871f011118de0cd8bcb03322f1c17e8309048e14f42ab830309a60c1c8b686070c0a16f47ce83930cbe2fbc36986a517ba0b3c1528bf1051a0acc451457583322f1c0cd8bcb109e07cc5ee408d83362f2c034857f03322f1c0ba81730f323e7c046839f177e120c0b282af17ba07cc7eb409b82ea05dc80c40198f522f843d38b9f17ce0f4404d81f10052005c00c889d175a2f947ce840715322f9c5f0835d0aae134c18384d717da45b42df8bf30d4e1a945f784770c8e2fc42a8845f1fee18dc2a0857511721e742e48708953313642c184288f4f1ea43d38be6922f14c430547a797c201045dd8bad09a6135c230847917ca3e7420389fc81372f9c3d48be100522eb404d8b9f07a22f94203891717761e9c66e491787a200a40268bc720a61e9e3d387290101026e3d48be117ce01045dd846109ae134c23c8043175a2f947ce840715322f1c5dd830905fa0c0c183817702e6026c105826517ba0a8c07c828b176a03fc48b47a9913a2eb40288045178e2e7c8bb8045173e00a45f3917b22e616142c1858117962f8c5f884890f5145ee0228b9f07660f7c5f28be320e62fb28b9c045173e01445e38be700522f9408183d700021c843a78bf30c5242145f7908117b945b63148bf2913b22745f58bad22e62f840228b9f17ce45b48bcc3d717c945b60228b9f00a22f1c014916d22ef07fc5ee516da2da06aa8b9cbad17d6227426c84d309ae0db4205842322e608cc5e3804d17762f9c23c917588c227f28b9c4d309b20db42118bad17d6102c17e8309049a26528b8cfa506e945be1d98000a2db1d547f48080a2d713ec8a251698b0a07aa44fc3670861227617e8309049a13642698beb175a))) (q (q (ReplayFast.packedGroup 6 0x286c04b8aa7014e47bc10b4aa786262bf41a88791104643cc0f48b0721c22a9c56085d9238e1af2560cac123c62b4204bd1e70db21a9404b51efa3d6064a8f6c0ed004d47ae0f7880123d301d45da4097a3ce1a2404b8b498d121a140f48b48812f06c41088219012e20028f3cbed032547961a086e29693275c4d891e313052c1e5a48b0723c62a722b5c5ff0ad5478e0e691e185b6371a8eecc09138a3da48ee8192a3bf0c1417d83091afd477658e86a1068a03dc44f51db860a0bec15251d981d6009a8ebc1b9014e08628eac52f0a5a0c1417d8227054e0a9402691d3825e009a8e8c0f1113f47440c2436986d2227a8e8c269060a0bec0b382a6a39f46c418282fb2395473613c8646a3970a94153804d0389472632486650d76471e2738a0aa38b1af48bdd17b1055470e1a280f71e7d47061fc85d2a37f09dc01351bd82aa06128ddc167030946e6278837b221611da15bc259056e05ea8dbc0d90325462e34c918aa36b190434f51b389aa10a28d8c265234a09a28d7c5870d3d46b6113826ca3570d1434c86931afd46a602583ee9aff3c446bf830a947b0cbc1958a3ca34f01247e94afd865a2bf28d2c07503d943e61a090f90dc5468e2748a0095fb0cac57e51a1868a3cfa8cfc2790615467629585270d3d1d464018750a3370c2c78882250a812a661b48a98a33301e44005197837a092a8cac04b0729464e0358bb4a3230dec20d422d816608b28c7c1bb04952a9e5538a6b231b139c2ec86bca3171a4c2a0517789e245da8c4c0a707dd425e2ee9096a30f1bb458e5185844a41ea8c1c6891ed146061958f06a2ff13f40c0517d865e0602406c3130fe2203441582ef22f71c6c1a85179844a174a847c5b9211d45de1bd8cd0a22b051427e817ea217135420d50f38bae4452870c37b219b04e423e50c38cf61aaa852cf83038a010c1f7456b86fa15aa84fc37b08f942761d3842e849f0c14127468d8d061a342a05097817e08e2847c0a7210706c410c507f8746129a45dc20711751e4e18987928f3f0f3c3cf4f9787e63e5a499d06312652d1e1a08b46a0e7115c89a502986424332212c3db08492de61e09072929f011c5bc46b580ce40a2359c07d129d18e635986388b9b1ad42e647db8d6a1f6a5e9c32317a541de276904ea0eb00f4841506589ce43ca804c583201140061e890009f333c1c7cc4bb38ac62eca5cfc565173d418e1b390749f0701447c15019841a427263bc3e518ed20b603e882c9f6f01447db4d33868a34ca80ac4e108721422805d10b04693fe64158ff78e3612d27fac13f1ff53fb619181390cd60a9a7e7c1db1f9d3f76188834a9f5f0d0c07b81849f5710a426d8f9b8b0e12641d84f97a0ca10727bac27717a134ce0ef8f16996344b4604c70716392fee37680d897f313b42884bf79eea05fa5f7c2db06a52fb61a386e297d7060484f810897d310b4268851097cb0fcc27a860108412f8e19e90a497c30d1c36f4bdd8cca43825ebc157067e0b325e9c6610da12f461328269015e430a5e7c32121720a925e5c321036242e48664bc58d0a1b6a5e0c6870d512efe03a8fc897732ee42164bbd8c023dc25ddc71d03012ee67e5807708512ede1a286dc90171a144054bb5868e06125d9c049048607225d8c411082a136a5d6c10f1fd92e7e0278d32970316240f64a3ba0be0f8c2ad8fa911ca31da499c55b07be41dc03e8393104a239627883f3208d22ee0378589212d02360ba8177011921a62af8ff88fe70dec1f747558cbe1b4a044c07302c9015602a8089173d0756035917a81132edc8bf8beb03aa0ecc3aa80191f7e1fcc20c80888eab02540eac1d5181200620ead17f03aa302404d41d597d645fc80987f303aa3024054875506ce41d4108475597d61fcc5f7808889a715543aa41d597d645fc0ea8fbf02ee033c2ff85bd09a61bc40b984d30dde064a269c2fd0606134c0b98868908305ac25247f382ee090c0674755807a1fca044cbc717c200f4044439d807a15547cd41d582ee033c2fc80d080ab01545f6408991762fac0bb80d1019e0ffc1178243178e15543f9405597d621040448be50eaa01545f181d500ba22ec0bb857720fe3eac1ce8bad01f604043d59013019e2ed4794874f17c2090c8318bc6908300ac5d88bac8fe70dd43d28f9a81132f9402a8be303aa01fc45d83e901122eb483f8bec81132fac3aa805517c6075402e88bb02ee2ec420c80d71f7e08bc12180fb178e0224390874f20163e6a0eac3c117c9015602a917917cd015602a8077176a0d9c3aa907500f62efc5e5805b032e01fc45d817303aa203c5d68001005602b43908115075e0e9c49988e5108232c20eac05506ce1d5483a80771796016c5f588bb1762022c38f879903aa2fb202ac3670eaa41d45e5805b00aa22ec5f5817502ee00640138bb1202a06645f08bc70aaa1fcc04587211e521d3c8418f9b07fe2ee23aac0110032012c5f087550fe70f445f34755802200640238bbb00922f1c0258be111762f7438a8be680ab2fac51d80550766404c5c0405580aa2fa2046c1990092009a02acbe514762f3c02a804b008e22ec5f08bbb011a2ed402b8faf17cd023608788bb17d62fb42b6861f1fba1fdc794874f17822ef406a4055979e02341b38a3b11762fac83a875517a61fcc02a8bb3011101560ba817700aa) (ReplayFast.packedGroup 6 0x4c3e3758b1ca61b13d482751d1836e4742985c33906b54c26191866b09e61b5a983c16d235b4bb402182a2a0eb0ecc83a45358a6a46b4013530583f630b2981c32b0695431632490c4a60315742ac82a8a5ff406415452fd8746079a97dc5390a621a7a97cc37b1e794bde0df82a8a5eb162434f52f3844e445a978c19d03360992953d03f254d3f6e7ed86b8a5df38546c182331911080e1018c2ea5db0a8c96f81c4a5d7158c30252e983be099a7e9cc1b1fa54b9e22784f106f611da953c26722a2078c0134c1b808e012415448b98646198445c40fda54e306c07e810119193eae7d58beca5cb115c26d52e386220d42970cf950cdd4326216842f07f2432296fc2a30ace0a9a96ec74905e94a76152856323954936108821900de3d2a292c33b06b5025e2928096a4430d4493992208a4b4a747bb41d1826a49320e7c1d1039e149296dc133054d4b6610e8234a5af012c7e952d58d120b42969c21d0d62275c1988784a5a316d435752cf9f9600447e952cd89e2106a965c6eb1eed1c36386808aa5930cec37a835aa58f16dc31a52c58402373a95fc33b257d08b6116830aa11b02d41fc908ca57f1bd43704bf7889a13f45fb50d59f9600447e047138e26363486a8c388e274afc0fe82031ae5056e0ad8712a5870c1414c8248a16b42d41ad52c1988237540fa8d96a57f30840fb8c26a57b0e54849804b048d4a4619081bb25214aee2c285be9703129c0378b80a5730e94217465588aa1a0432a91cca56f43dc95ad1c10a814ace1f9929aa5633da42c491b0a55f1bc41ad52ad84ea0b328c9c06d23254aae7c7830aa55347b40c24c69a1961a7a60dcc1b18d2040c66052a79836306407f8c34a54b19bc15252a38b421502950c5810dc54a7e7c78fcb04994a763788a1ca5370e8c214529985464a5e1828246a52b01ac054801301f14a4e1b584da852f0a5c1854d819bc230b40ff8d80812f025c4f35291807e091a947c0731f1d4a3606d8268a51701bc6d2528980de07b215fd0dd057d165e1d98596812f0d2404b52878d122f82942c45f1ce94a0e1a18efca5030c141515273868249ca93fc3410dc1079e7a784a280f3448479c81e700f2129a93ec6ed0dc149ee1a3825c823b09dc08e82a296232c445a75279848e49de18282aaa4eb0c4c35d52738d361b8a83fc13f20fd49c60b38faea4df161c2a0526d8cca49ae09c82a8849f0c8412782a2a4d31b9458e52678b6a0fb2932c6e51bb5494637291b6812f025c50e86e524a1498e2fc824aa4c30e941f4525f8452470292ed1b30945496e03f816ea4b30e8c1f452579fba1e3c92aceed01ba494e15b84c50301494607d91b6a49f13f47784097812e287a7b6cf031ed949360db82a8a37b0d14132858917d93eb68de8bb51e063eb28f5c67b1ed109768f58bec843f087c307825ca4731b04154520d8cf61b6a902d007083d47563738b1ca3a304d415151cf8bea3dc2588cab3039a2c4243cc67b17d914b60258478812f025c29680fb23e90e162dd86ae812f473c07d86b70506025c91c920d0a5a0c4c4cd880d13ae0cac1a887911046286c1a28cb1163a3da42ec887910ea2804383867f0d421a1435e83f309ba139c5058139055a11ec23e8453070a40fc8ef8431105a09b28e7c52d01f648e490686b7240a2c747b486a103260d145f691d10d0a473c8ea91b0a497036c924c3a3085d3dd617f83051ee9491e8a88026a48b03dc40f524382d62ed40c95241833e46fa91fc221068a2edc8d885891e2d48f60ac8faea477102c734523981f6064c8e1852ca46f0bfc1515235844a0c2a919c321037a198c15242b782e23bb43b682b70f0948c618991f0a45305547d651fd87460fb28e4c06b015114b629691fd1eb60d1c4d8887524620c4c57e920d06a21e44411852d143a472415481a114361d8c4cd8b498bb2087411b452d969214b413a8b47245114b635b852c96933d6c9068b48a46304bc09a91bb10f247b25a4c3470d6e2fb406c91eb0e0e1a94350923101b22fb435b8b490e0d481638392051c3948c60d88215245f05b4154522d8caa0a9a915c1bd0cc60aa28fec275168e47f4914ca3306260d444d892218f1e3bb491051fd84ea2f5c0ab81cb176a036c8fe452d86420d0413a817317da055c78886890d321a4c5da91e9036240a4151812f026a04e48f6852d0cdd3c267848746a41b03ec9065227829e435a8f6c0f323d948961a58eef02fd431e3ba876d039a0b6c863522383620842910c96b22fe284a90fd21f136120464088478a43f03744b5521d897606044b54fab903e0fcc0798faaa437460c6045219866a060290bc8230d7940fe07a903ea42b05d413b8efca42709e431d9028a3b303c48ec5211837604d4154517f81ba0cd48bf51e997ae055c8f481eaa41f446c86c4097812e48360c9920b81b248263768a1ca40f036c5da520595620b6c5a650c7a18e0bcc12c5203a1ee47742a052019c2e2f6c6e382550f0947fe03c81eaa3fb266c4d89123865a12d410e91230f1d47ee33782a6a3f31a2435651f7860a09928fac19323e7055c7d7519189e246428f8ceef06a147be1bd841ea3bb16ac31751c785522c1e7c1847c812f025c38391b695a304fc0b74a33865a0cbc5194ac182b2064a553c321060a0a5c1234097a3ba27148db91e70db21a8435286850d12)) (q (ReplayFast.packedGroup 6 0x3dc371869904ea47a4053888d8b724e1c10c488b911645ec4464b6189c613845b051af8dc6467c8d751bfa37e0c2a7d9ccc3271233e47258c371b9a38e40168fb2a2bf0d147b4938b04d125168af8944929313fc4a453918a66149c33752a58332067c952538f89a210a25a9cbef16a545ee189917b24e94e36039806b02dd4e2e182937294af4e2c8b54a5594ae12ac52a47599c8630d46e587591c1d4e2e8a2833506662bd2952c53f0a5e4a929c4ce39186e0f347115387a1260fba527c78f0f223bb44118a4f09f60602527ca4f145e1fc453053859c92323c1198d8aa703027c9c0538396ca12c45ad4a3f85b628fa9c0d37b084e0fb29bfc33522d54df627d817c94630cb425a92e314614dee94d91af08514de63f5871b06a52e3627184e109be2e329bbc4ab16c94dd61888237046a102c2048e20a28b13ec1979144a6e70a9c31d91faa6e3060c8f6827721ad47ee96f91faa6df1ee4285536d86220c4c4814b7d888210ec5be536b89f2124200ec01d002204f29b4c3f301962f5284cc2f70dc1087e279821e80c72f1403185e91edd018e031909926cf0bdc36f53658bb2443a9b1c18d26c302ec46b513b8abe44ec301535f86761b7a9aec39108f94d6e22d8726a6b33edc0e4856308354c6e1878ef081133e9c0444a83a6362a0c53d82d7150d0b163108e4482470b1409140bb81f602ec8db5337863a149205dc33b266e02ea7d3c021003a03e2781cf031f4d4d5e140830aa6ab17f432ec65d0da14d4e146828b19fd048e091931ea6a306dc04e820ea63f190c14052d384e2437619990dca25305c44b5510d899e3f9a822c55f0ced3f8e0a892d29f9b199483e4beb85ba3872578c0dd17d51e2e822900c81774c7c05d8a1c83872abc0d18af0817744a404b80bb0f16266c0d18d971fc6070c3338fcc8f1702ec04b8a1b1336068c88685d9143d08c618a8231051a0a143c5534f863e1d52894c1f12251095e12b8dd4a69b15cc2bc8622a6970c3c1a8534986261af29a3c40516f54cd622a84daa607161c7d3470f843a0c5438746bf862e1afa926c5270ac649327d5c68b177b0eb425342898ec61c3c14482368eef0c945de40bba66a03ec05d8192857709c419593030eee0aea05dc0bb23863eaa957c1b3255d4d1619286530da54d0e16b8f40a4133bbc9814fab93064cd407d8193225202ec99a8fab24031b9450e4fab93ce26c404b89c5061e0cb41a887911046287c7d58a0121e6482450d4fab812e27144f389b1061e0cb41a887911046287c8328a0b09e2480438385f902e618bc2dc8faaa4030c3c4d8832d06a21e3c996927b13ae09c416b9200a2534cd407d912903254a1e0da8210a253025c4e289e7250e44a2900cbdf24014d062b28feea67f17ac2fe918aa67b46148c5533b8d0e3fca943d28714394ce63759337863a0d6a857c331215d4cd605d831d240e2872999d18b0dc54cc634d8ff2a55f0334123520786764aba5b8c64508ae0a025a6cb71240e2d3292bc27d059d49560ed833d1e2d488622c8646a43f310464c81031c89487622c8126a42f09fc18547f380420054068414d8b761fca0a4c14d000e0522905c1b3013a0862775c199033608423aac4f30ea909be0d980cd0495073e01f80d0835309ec16840bb81f609bc0c9826f13ce025c4e281a90176073c1a9878f0eea3bac4eb8faf1ed204fc33d87dea40f0b5c59a5123814e05ba84cc80b0ccf13d43334f71808e00fc0b74eeba3e606a23a4c157176906a60d480fb04de064a333c5fb0cba1b3a031c4f51ee21b4c2f485fb00c50bd619b835a84df4b2c05d41a98352266a10fc65f0d9d06a60c480bb012e27144d889e70352073e16b8a1d0282275a0d4c9e7065a087404b89c5062a2f6c5ef8fdd0f1e1e443b6878504e2275c0ab920704dd050637292868177287c89180bb257e05049048b1c828325ac4f3832f1336025c4e28317136208740a089d705ae495a0a0c96b065e025c4e28317244102ee04b89c5062e448c4b58983017605044eb83330352279c1a8878f143a44b47769115142506a689180bb265e28720d3c5bb042d050690d81db1dd6287205dc99b1436176404b89c5062e25ac0b8887710e61ac44d8921f043a0cd490589e70cce275c138925505ea1c3c887909910421d243b781a9034e02ec90e817b043e096435f8141039d482e25a8ef10f2212ec90b4667943a0d0434486669f9f05f409f91f71f9d3bae19b86f10d123baa891ca1f2416448a137c21d065a096438781cb04de2f5a98ec6ed250d4b4e13d8fcea24728744c1818913ce266c50d880d1402176498f83172246275c13882d726061e3c3c888230d7a13049699245136144a698e89d6a247279c4cd868902ae2ed489482d301b626c40e591228c970bcc1428234839f192c0e750df8cf6437a997c6f116391e2e3c5882b0d7118de2af8636a65b1a245f653278ac64c9a0f1c1e304c54cae2ae81c6a65305b40934fe399323f8c6cb53278086071a992c6f516394c8e347815f09023c7c25352f9a5f213547c3532186720884990511586664452990d2b11e2d40160289004a1bb051427e82bd21ba05fa98fc097138919c62ac8670a63b0b5c70e531ba6362c5c16e8b3aa6370b6416d8b18a633012402382a2a62f1b9c06c5315862208da989c31104714c46153804d0549) (ReplayFast.packedGroup 6 0x2a6437a86ed10021754314805514c23ba4826811104312006088862f0b5a168407280e909fe13dc54c91db1002483c77492130d2215040cc820ea42710a426c80e901ca200407080e715321a7c10786412426036c5bc938314aa0cbc527520f821e49da8edc5ad1e5e168454c827523121a4c81484291dd24e5426c908d23160a6c8dfc19b041d223612e81eb014a22321e3ceb31d8a0f1c62c51b5a41e36948f2504d8332158c5c6860a94c346242c646418a7e012406b8027064208ec90b458da10e161c24c91b483d709740f5862f0c824af42ea805501c203940748a990dce1bb40878111209a3ba4530860b06424e94907858c94c314bc2b1855f2606009c09782a88b1b097437686e701ce03a407280e103d619040878111209a10a426a8ee90c5e175402a80db1532182c19093a514c214cc29b858d0cde1b645c691db048d2e36190823d037646fa530c3210baa01543738b8d0dea1bb49d3830106521b64123819921ee473432493a9275a4e0a3c9ca61147e1e4a9d6cdcf275745ec55b53a994ae28fc70853a786421b8c7888f2f21ee467c11e91daa74b0d0478890f8a09b13fc31792bd0baa015427b8a99210e49dc37182ff05ee0c0482652bd8ac20e32826d3a50762115c95e852f0ac6413295ed2bd033214f4123860aa74b14cc1d6836b27130484092816ea57b0ec422a90f70cde4a72320c25d03d613fc32051958ac24652320c0e90dce13dc08883ed0c5e175402a86e7084e3c7c1d190870c821b8c17b830107de15841ca92bd002a182c29c836a83d7097437386ed0c5207ac9c453a38082474a9d0cc1b179e035a9c4cf6101c2039454c810f02224e24297855d2606009c0979300a713170c29992a10cde0bfc17b8301049a472a826d303004d07ae12e859f0b5641340f54a3f949228fc51441eb81d2039407381110852135477481eb15320fa41ca80170a82495c9c486911fcd4e261f48395002a05949c4525786821a4c92b504d87c60e8c3769007084e097407480e50b3e07ac2d583b30c52039c06d84ff0dce13dc54c80fb0dea18640878019210e413412586410dc60ca43098a4fa6ee450c52746418dda1b64320937b06d605449565303826a014a826d00709fe13dc0cc93030c2641349bb530386420934180822526061b8a826d04d228600541b586410dc60ca4527ca4f06a1184e7258e491b9a388c61b85cb0af200c402d8613010d3eb67d68f26a73f073c806816ea2870c4418989a09f6705147a3494980e2010c05447358e6a05fa12ec25d09fe1b9c40f84f70dea1bb44a481929f5b49cc4164f4789f6450c0bf4949885a0fec26c842f068e2fb48dd8bb50b0e05ac0ab849f0d3e14fc13c863b1f5a4dcc60d82a900a2074417d8f471e3e03f44a48c371c2237340fc8fb2a73b02fc4b2539b8086472265ec27519794e668ce8f2ea72f060c0b75393826a04bc8f651e992562504485832d22f5097637a825d1e654626939834107621a643714bcb860a0bec155425da3d20fcc21486e70dda2fb42c3918907461a4412e8dbf0bf23f4c3378bcb0b853f4e0de8559179d09761a391e907e610a45f6918901ee49cc12e86910746161c0768a991fa64d44067933d0c5e3bac8ae533d8c5216b41c9841e9fa70d1c8f483f308522fb48c480f724e60974348858715323f4c317879b22ba06649178713109d3f4e8f483f308522fb48c483a30b0e1bb431485c3200e15647e9841ea31347a41f9842917da161c1a3817300ee2a6437683b123ba462419085f91e224e0499e80cd0d3e46bc8f682790c7608ec09782aaa31347a41f9842900ee2fb42c383b123ba05cc54c86e70dda4e4c34f86410c764e5c3148bb12312161c34f863b00ee4e641d84dcfa736371c6e78205184d4e6e9cd8c3903f630ba9cdc1fd03f2384a9ccc3ef214a48ba9cbcfd327014dde9bb8b6aa72747745f685870d264e4a8eec5f123b94e4e13a866f1fa64e048ae819b17ad4e06317841f0b72401a8f4c6f523d23cca93bc0770b0e006424c83b0a40704bc09a903ea3d313fc37384f7153205cc1a38bed27020c8478891e90d2e1a4424c90f71dd218bc2a0855d0ab23f0c1258249008e49da8f4c34702e64e041908f11240647a407980ed17da13fc37384f715321bb497d919d272610a426a834702e60c847888bed0dda060c909862f0f36484401392ff84ee4bfa909d19d25421a7c90985c2a703480c8f480f717da03cc076817309fe1b9c27b8a990dda4e040ac849924b94e562a0866f03320aa224cc499210d4e061a3825d17da4bec8ce860b0c5e4a842e1869f0a7e09e43209351004e48a497fc12f024d480e5f6834702e647a454c84ff25fe0c84788938107461a5c3488ee924054e061a3817306423c445f686e709ee2a6437692fb233a4e4c19086e70dda2fb48ce834703064e5434f92a127020e541f3539584f24e240b69372a727109c98152ffa5fe4e2e1d1929b09aa056425152ffa3d22fb40b984ff0dce13dc37692fb233a182c317859f0d3e190484386ed17da4bec373919d0c1618bc2cf869f0c76060c9c4816d25fd4e261f4816f026a0e525bcce2f1c9638e46478b79186d47a637a91e91e654e1e0398075255947a607b83410dc61a6413a92731532060c8f492ad03364e1c4168ee9231616b40dc862f04321e6c91753878682)))) (q (q (q (ReplayFast.packedGroup 6 0xaac371865b24dd11c60f5825d0dea04e437686e7004a039c072862f153203842ea8055084e05f454a80e914ae06645c68f1b065211f4324859e884f13c44728f45210e0ec41c38453202d05f62ea8055084e03a452b80e101ca2a640be83b1208e044423848898a5e14f430545e58ac6426a238c17d0762113c54a81390bca221c154866d08e2182c0299172910f09dc83345e582723e0c0b7847d206e192437183290b3f373c9d58a8a82fb149c48b40e7804a097407080e5153207ac37680e70852135426883f30b1a170c95082ff05ee0a8409c82a281cf160c80385c30a5e19b423e813b1251009612e802501ce028c1f640e78b3e07ac12e80250852163431486e707e62a5426c84d109aa3ba40748a5701ce036c54c86f50dda043c09c847b0c92196c2a08199033e092c2f292731fce128c36c813f211a0c3444384fb02fa1d0c77688230f1e1aec44d8b531169221e0cc824b147e4bbc44345e587e6179434f86e306522a5444584fb16f206022f2c19f06820b3409f8a9516fe2224524402584ba044401241c5833228bc32d90f6804b0e94213825d01c2039454c81eb004a0fbc1c083830c5e175402a84730bca043c60d81c50551306e1909279145f175402a8199171a43dc17f86d91f79179623881bf88da421a012c1eb04ba18a437686e70dea16ac80383a50746109c07480e101ca039c06d8a99021e179409c847d0cb605bc0df869f02ca1b8c0128301256906fe09f813908fa196c3248a95003209d41a081510be22dfc52481bf2606009c444c88b065a22220dfc1a1037e28bc10d85d296ff4df45bcceed0f1e27ac8268a35865e0d42517ca95149228bc8268b790f220d441968a3496f31d8c411937524ea294212ec6f509fe09740c94af79e9a099a150cf1b05412046408847a954319b41524a9589c613845034a618cb63ef252bc075236924e67c182a188f20a8423b41bf83323e0c2a0866d037e11f4494c133004d1c561f7837b0702182a2c6c4d109aa19b42ad84768a03004c00880f884bb2fb41a381eb0dda0974216842f23762ed426a84d1053f161c24f815708f6196c34f425d95320d1c0f5858d04ba47240228501053e10a2280c1eb0b1a09749cd91c902760aa432d866d0c92011401f80170dda1bd452b80f301ee46d454c8bed02e61b9c2c3918914c2150426e84f10e2a0bec28047158552192437386f505460c14280d1c11252140438a8e21079e3cb238ac433088247a2280c5011b12383c7108cf71b9607cc38a49299c8e323c6c58dcd1c72392c6ba8e22853f134426a817308f211dc09d8133053e3c448f6425d84ba07aa280c50112722a54494843b16a92a5657b917a927324e421d8b7e94af0d1c95085c30cda156c866458d8b1a07aa527c13908f122de15482a7064207123c9c3212749184e32d92da8be30c848cd458d81e603dc8da8a9917da0d1c37681830272097404f9371255a14fc29b937b084e31a212ec139272d07ae12e81eb103e03941f9910308521634446810f022217c49a8933d042d17c612e81eb103e044408780e507e610a42c6918922062234373875901ce036c54c86f50dda17942ea86290bf217c43099383116e450c52783b122ba115434886e3094a0ca409f879323e205ea527c5330b0e19bc37182ff05ee4a72309ca57147e373c6178e131c1e0f6451345e5a40a18ba2c6c25d03d60fcc21483a50dce207c07080e522062a64376810f022247749c086290bca163410c82171dd606dc79c80270a8209d409781512439163640f83f30852043c9c085e50bf2039400c91dd02220e9454c86b30c260fbc85291571ec6163437182ff05ee4b84152475989c6137c508461384ea0d041678693255a059c9ca41eb84ba1b9c37681eb0c261d6421683fb085e2a6405081151002066c03e8a4f111a0d1489982fb22bd22fe91d8e7e916f22dc25888be8eb3097430981eb085a0fec1fc84d909aa10bc54c86e70dda1d640388aa10c5e026454a832100e21b9c376816b02da474c95286e3004e0bfc0934a958c1614bc2b1855f15292a8603885830b8614bc2ae8559152b4e8c154475983d6184c12e842f1f5a10b41fd83f909b22a6437386ed022a2de431788b11836474c14187130eb22a542198aa0a3a717cc37386ed0db2161c9d34c1b8c5e182c06b855f18352de631485830b8615742ac93a08c8327e42198a048c2709740f58613014a16e432081148c27097405181eb022a184c320c62f232a0fba309c25d014607ac32086e306820ca421783a71ed246d45f683a307661b9c07d86f50dda18a4803861326ee2de4826c31314492de65bc83508c2718643094b798f1e3bb452a850d142e05142558b4a8c831b6412e80a303d61b9c3768115085e0e8c1d392b9085a0fec1fc84d915322de434f853f0c76190452782a896f32de40b38a4f03364ab25bcc2750d264dcc9ca83210b5646a406b4a4f808e474a446d1891e7120069a890eb01ad07ae12e811110021b8c1a08329111a09740f580e101ca03a407380db15321b9c37a86ed09fe41342148ee909aa12845278629249a08640d8860a949f18bc2d08f4b21d6083c0db80d7149e2de2826c30301ca03a427b90871e7241343148216a09b0c0417b862f238216842d6882508aa4a942a048018db2223412e81eb01c2039427f86e709ee) (ReplayFast.packedGroup 6 0x1a8c0b6847c95d329a45748eaf032205b423e936319ca2c8c59784b11c91339676d81a31b4237041478ce49db72b8c57584b10c9a3b6a7d2cc1b22a53abe18d8a6106b52ba66208e1503fe363a49dc113083d23ee35285571cbe1a942d786a30a8615742d485570ab616c41718a671276063453488fa91fb05b463248fb8bb206444c985d911fa0ffc25784b111f63abc7d2868715d13e96278847d026e450460d80a891f723e48dd88fa91fb02ec47e4ed189e211da757c5d9010a31346128c4518ca00f422f828d1b852a766d881ff1ce924ee533855b0b5215742d785430d461a9454e85d90bae06440c6893b126236247508ed3155e00f422f8dc39f4a0de2498c43f088a24c2557cd891da60a34741493b817624ea54ec6a50b5e155c2d4818d03224d847688445087e233a54dc82d15231a3c7934a6b88be4152476ce8911da36f2533c6a51ca123b60ff8c6085c716c42ad85570b5215742d786a30d4a46fc54d8bf90d4a1a8c2d7855d0b52155c2ad85b1237e2a6c1a48543153a0b8c6e185d911da299c22e86871521299e1a48dc30bb223b45338a69863a42d2533ca6314ce12bc27890b714d123b605d8a6b11da1e96065824a85c70ffc7558edf0f4a3aac3268e891b7a0d2401e82e303592a7635286a30b5e15742d485570ab616c48df8a9b0692150c5498aaf1d5e3aac8408aa906e236f476f8e890c9a2a72840ca93155e3abc75583ff08ba1e966de8edf1d1200f484087a506f13abe25884af155246ec5564a9b83223abc5498aaf153612bc3438aac95373abc5498a9b155e10cc7654eaf9536175c1a48dc39dca3a346e18eaf051a00f454ec2e321012a6e5468a9d23b612bc3438a9aa3b72a7c5468a9d087e3b2a76ecedd08be3aba8e9c4b11d5529be2ed8a6ea37f16c435185570d4a46d44c451bb89e242da6dbcdb7076e36c28dac31f0da13e6618785d91f3146c62758ef4a1c71c0c9685039a2b640e4301507d84ea41f2524c3130bb2438c97145f58bea468a031c6e500c524de18f86ff239d20ce46d8a49105e20cc49b80630dca29228d7c6fb269d468e37b821ea33717a483d5195864a4d528b9c131244d459e27191a2a2bf03bc979515984fe48828abc30900aa175417e824c805f00bc6c44d7da2b235f25e8d2f117a1402e18a900aa1a30c84868492189c62482899c38302fa009a88dc9ff095627f2852c175242d312662483cb18bd423615290250545419e18c86baa04f057c8134b0782721994583926ca02f0bdc1684fbd8fe226427d6c1bb05453d9e0dd93029ec7006c00880d69e5b2d4c2144887825e221a090c12102dd3bbe61a81f51b9520062c088009b4b30c46e481f91c1535d62b28394990703749bf4c6981ba486260dc01b0022033a5c6c7350a112dfe19792e2954b10648ca48999e9a1282115c22b0ba5225644a84b111312a465528a8f09562a42552c4b1095e2a925bcc541044a4ada5b3c52707612d4e26a84d108f52a2e19186d694c30bfc17b82a4949f4de428549178332245a408c0751021292627188dc947f0c1413a91b0945f005413b813325d905f6229817c926f1384468492984f229821e9c3d31d31245e0ce8248916b422c20f489b8baa0152443c457110d223619692e291171fc44db4811a236369483c4801a36612a23c9c441087627ba1c6cf1b071a3d9c2b282a88e2b4af4317460b9c1e30d40fc8dca8b3f16847a544278ab21574152425d84ba24da1b4c55b07250a7e27184df16cd08fe77792e284270c444cf41eb865645ea0e2c4e109be27f20dbc3212585029613b8279252500960f58025014a0714050842d07f60fe42178369103e045411f81b710021634109423f885a0fe421783690dce16e431783ef0e2a43c42cf421382720da403e882d111a113c4438345248d075609f8f46838b02940f586f50dda13fc216842f09aa13440c9834717da46ec14f8bb4814b00940f581c501d203940708a99047e0fcc21480a5042604340ea842684270fcc21480a5111a2a6409c93510b1a182c3c98026814b0fcc21484f1153202942dc83a50c5e175402a84db08a245740cc819b042506de2c681b703a20864336865b2545182e4468825042d0a8617f82aa847f071407080e501d2044437381eb004a182c54c8139102210a477484d509a20a8423d8479043219b432d85a1047d20462c68139111a4d4410b8027104a1e4e22988868c172a6405285b907de0fb431783830b3e22240139161042e054479c459f8baa01540d887931e72459a2c6c199237d071601281eb0dea1bb40e2425d886624fa11fc391002e15020e2ca9909fe064c0c1813922c2027443f9370804b0974012842d09b2134426a842f03d61bb40e2823f0c5e04e440884792026045211fc5830b1a170a0e2c6ed0dce07ac12e8025085a0fec1fc84d109aa10bc40f8a9925720e9c2cf862f22b6182c0e2842d09b210bc26a84d10746167c31783f9103e456c3058a990f260c840518139022a08fc91b91ae8b3f401c52740c98192009a238c341059905f613b8c8281cf138c4c440258dce09740be842907e607ac01284d509a23ba4073862f22b6182c1508321021e091c09c928082fb0974087825d02220974073862f0dda1bd437381eb004a039454c80e10baa0154213817d0be6179c190813908e2091c1828301033a)) (q (ReplayFast.packedGroup 6 0x146c35186a506ce417c78c86810d1e04440b6818f031a11f4864819905522a0c42d83b30c9e254416c84b11151193e449889512a114860d283b30d460e4c1c884f10a42193c82f816d1de9193e3528e368bc338dc5f98a3a8a8707cc6ea45218d4a394435283bd1c89146e3528e1c89a711dc1e483bd1d2d11de75083b71d6d0dc673a8eb11b6235746f582b1051a0b7a171c6510a3641c20d2c1a50ab61a947158e51079239120e1ce1908be382a0d2c2e30b5e277c1b881c30b62156c2ab85af0d461a940d28a97043e46543338a8f14c6134c54641a58d4a1a8c2d7855d0aae156c0e1837108ee0b746d386a50d46150c2d7855d0aae156c0e1837108ee148416e8e89034a156c35186a51d1e29ac73a452185ba3a247478e751d1a369c4a3803d03460ddc3d087a31006205432785210bc210e4557447788ee2c9c10f91950cce2c845628b1f09a7176c6d0447797a627ea1b8c1c305c616c42ad85570aba16bc2a186a30d4a0dc44ef868909a629e423b82db1625134e34486a50b5e15742ab855b0b620b8c0e189df11da29fc16b8e751d1a369c2eb85d909a523b635285af05c62fac4ef46cf89ce19348bd437186e2277a23bce751d1a369c2eb85d9007a45c21b8d26d06e225ec4f882db128e3a221b8c3710bb2264c4e7827524650dc66d089f0838716a42d789f70d4a1a8c2ae85a90ab616c42d781c308ee0dc49178eab153a1b3c55684ad12951b3e3478a85189a0f1474b90371e4e35741588dea86e311dc2ae86a303860aa435285af0ab616c4367837111da0edc1e8845f02da31546118ecf03e61a3c7938c2a91db0dc423b81c30d4a1a8c2d7855d0b621604476868f04ea0a9447d8ebf11fb0ed476548ed9b7a23b40f992891c050dc6367837108ee1a8c2ae81c305521a942d785a90b6223f44a68c61077624ec54289519d7e40dc7938d710562380a49dc2af1276410c6de494d8d46157491781c291fb0f4422f88fc929749b455446cf8aba16a40e1926d141911de36786a50d46156c2d785a91d1211dc5c28947a50a3a3a367c6a50ab63a244a58e7488ef157493681c38b52271c2d785a913ee1a9435185af0aba16a42ad82e3038611dc4a689470d4a15742ad8a6712a21a942d482e305b20a3459e868f0d9d299e73a828d1b61251e23e894705b22cf43478a6914ce05b454e4a6988fa05b44764a6788fa0f440b68ece929b1a9435185570b5e15742d4855b08ee0b747448e9d1cea3a345c98aae8d9f156c2ae8dbd1b6236dc1e8905f184911de2d885a91309070e35286a30b5e15742d485570ab616c417181c308ee1b3c5448aa90c9a24ec54282d7129924ee3478a6915591b3e36786a50d4616bc2ae85a90aae156c2d882e3038611dc49d8b630c9a299c16c8b3d0d1e2da4534c4ad1dbd299e74484b117f22dba49dc6a50d4616a42ab855b05c616bc2ae85b1038611dc49d82dd12a3252c744494d8d4a1a8c747493b92762d8c16e8e748d9f1a9435185af0aba16a42ab855b0b620b8c0e184770d9e2d8c55482dd1d1239d4352894b87923a0a4a3ce871ce20f2474046cf8c9a2534367493b8c9a3aac73884ad05ba0b645b4868f16791b3e3268a89153e0dbc7558e71095a0b5c556868f1509070e5e9821f232a199c36784ef03862dbc5ae8b1b15be2d645448b6306de068c2588daa838727dc4c281c305ba2ccc597894723a5070e4a589511276070c2588b2e92a3368c6cc845f1419252e7358d9d128e068c575836f15cd251e597836f1655070e0e18b329277068c0e184b115d523ee17b82f9206e20b416644778b52288a171c4770b521a8c2ab86a505c646d451142e385c624ec35286a30b5e155c23b88fb031a46d40c88951087e3a0a171c93b0d4a1a8c2d7855d0aae0b8c23b88fb031a46d45338947032225424a3c4b1095e251c4a5926d0d1e246416c892694cf24ec35286a30aba155c1718477031a46d46de81ff18c248bc76f828d123124ee35286a30b5e155c23b88fb08863a0c35286a30b5e15742ab847711f6110c6c486a50d4616bc2ae855b0b62155c23b82e311f6021422181f314ce2abc49d4a6786360a949178275153a31846c083b71e4e315a49dc6a50d46155c8da8477139523ee8da89fa88ef063449d86a50b5223ec23b8a6709623aba4a6cedf1b8a3a3c75884ad03e60dbc1db8b8f1c122a44761493b8d4a1a8c2d7855d0b52155c2ad82e311f62ba423b8c2912762534917864d164524ee5348ae30bba24ec5bd494d8d4a1a8c2d7855d0b52156c17188fb08ee30a49178b230322253453384ab170e3a3c34782d9168930a64768a9d08be31946e281ff1d1d11de47d82e30b62156c2d4855d0b5e1a8c3528ce5031a11da5c9d2cd07924d1a54eca9d189911de4768b9313ee06444a68477010a236223bcc431d9e3094347844f08ee13c425189351e4e30a2621d0371e9a36a47678c25089e11dc2788935185330a40f98c429b530f441e28e6703fe36a2767cecf184a07cc6224ecf9b02313441683b718ad2e4e5c28943010a31845c28191129a12bc3438b929d5f06444a64e9d89aa134423b4b8b95d617745c54ce591f616a46728a0c95d323ec171855b0aae16a42ae85af0d461a945744dc19d8e3b3c22f8e9c926b370449a843312793706220843b16f5368676e8ee4929b02ec4a64ce58ab6) (ReplayFast.packedGroup 6 0x1cc419c8221242a17440668bd08ba32a9c39882430552157c38283390c0617440878b270322025a593c19111ad1c16398833906360d6c38280971f8e043c46b473186723bf4110831b048e06ec5938d2901de09a2084c1090e621422593cfc700ea25ea553c22106360ce45938aa722ae0c2a593c339242a08840238bd084072c9c752820104053a966108e97840a360a747c01b00220342746c3a31fbd3a265568f1b24d93a1e35884e70f0d33d619791f118d1334e67c8cd3091633d2741c22923353a0625784410a1539c6270832f1cc717746f84e4f8ab23cba71ec7310211367627c8d9c9c6f1a5c34885409c131294701c4cf0a2137ee27d8c689be30c4c8e24deb82722a226e9c3a309451416255844d0a0a41242354dc58b761c42206c36f0819370e1ef86aa847b08f4120830a9b7b160432185409b6f0ad41588dd2856735441598d369b63027c04a80269b533d3c7f34a99815e011c54c45e59f06179420f4da3864a4d148ca86d50bd615026d0d3670ea9367626f85069b031c046bfc5b70c651cd627d87350a0935f631d86a10d3d35c61fc842c997b32f434f4a9995323bda6aeca991ee9134e54c84d29a572a6489945f1953217c25bcca9916f134a654c924099cb2a649c94ca99532480a031ca9900c5328e54c933e98cb2a649144c5795324cca62aca99254d310e54c90c8985b2a649544c2b953240fa614ca9923d9309654c91d898472a646bf4c1f9532477a60bca992315304e54c91aa981f2a6487c4bd195322f42405ca9910152fce54c90f68d1b2a643464beb95323d0a5ecca99229d2f2654c915c97872a648a64ba7953243b25c9ca991af92e4654c8fba8caf2a6432b454195321502013ca99004d2e3e022807107c20ec47d488e50721299e0218a66971b01141c7475b8ae61d6a338c6a70ce115ee02e83c50af52e1e3878790970b11147bf4b7b811a09220f1ca99067a088413a8f01242a05dc8ab9319004e4e1c0f14b6f860a0bec15140c99532030c064408d9532023400c4b6396c62dbc651840519412dbe204840b1d312d8e7638ca9080e3a92527c445149d2d66222850a806f152401b4b4586761b8a12bccc904ae3982593cd8d187207fc709459b8b362c9c0f992c4966742fc49d4b2f846638f2595ceef1b112c9e6e381f71c252c8e06d916a9643068c63c4b1f821e006258dc32d06a12c5619190fc96270c4c8794af185ae0c3c904911495d7138c189864e926b138c1898fe0926324d421c893095d33dec1a74ae7804a1b82571c6e724fd2b167769114955f0cd45784aad8cca4332554c32521812a7e18d90e8953b13d445c4a9786460a9a548c27506824b52547c3171e0e4192546c33705992a260d882a8950b1bc47bb4a7f8fc6208c8324a7985ba0d4a535c43b0a1129a609f850c94cf08340e34a63831603e252ec4ef0dd21442247c48f1c5d25ee19c8f1692a313bc28842e3a6de20a201ec03d05c5253627d83331719252e18e92068a430cd4290494786361c0a1bcc46506f1250601f91a8891f393c2478d48806f00dc1e58d2a8ba31744134493d8cd641f249dc3190bb2138c35e49338d42157c3608fd08b23164451448fd88f2436c23d48fb840238322c8c59114b923b62c387fe915301448319164912b10ec5c84893874a0fb2409c16b024d023e0fc808e90072c945ad47a98b06085a3d0c56523611c0e381930a8ef710e42eb89208ef31de44aa85dd12791de62ed85d91281177e30e85cb0466177a290c44501ba1482327c32f09f63dfa2f0c3190bb22482290c4fb09c62eea28cc4fb1241134e19e933286e30c8c27790fe86cf0fcc7b242e38aaa370a105c51b0d461a941b3851906e20b8c269820b1bf5134e35285190f410b8e35286a30a360d9c28c83711d421a9428c83b305c640dc26942e38d4a1a8c28d83670a320dc476583d10a420b8c1068c408a431a943518e6285c71a94351851b06ce14641b88ecb08be07c4639828d05c6354a1b8c1f107661e84269820d0416417c81b84830a4239441e48eb11b620dc46ae87790562019439b8fb9208514866f583c91c0514661b386a50a32394472283b3077a148481b85e08a4314841058df08bc317841058bd9147517861eb8c2d1ffa24ca28cc36703e20ecc28d81a50d461a9428c8521008a08341c985e1155e3b4c22e82e302d635a22f0c6a51ca21a9428c8521077a178228cc3670d461a943d4877b0a32303c6098bc907ae08345d345198d4a3944352851907ae391228cca3b0c9d0b8e15882df0ef20b8c3cc85188f533b7c7698c1707ae28ec632477b8a361a941d9903710060ac41b381f1034a0a342a987a90726117416f82e38ef61de4409879905c5200e6b48d7117860f5c51d8c1e8f5300a48214477809e01140b743678d4a0d9c23b804f008a0ecc3d485219006224c2908ebe91270f141eb8eb69007318462e83bd18ad11de1b3851b0d461a943d080410086134c82f868f055211f423b8e451c560ecc1e48edf1a4a36f44a8828d08ca2c523d1c28b051a34a2269c4d31ca11e863d08c4d18c20f2462e47a18f420f5c1e88ea08f433aac1e68eca86cf1a9472883670c9e0f5c3528e448c9f1a94620452187823b2a1b3c6a50a420d9c23bc47711fa3aaa23bc397077a11da1b3c5210d4a0d9c74b8ebf079211da1b3c521034a))) (q (q (ReplayFast.packedGroup 6 0x1b5a6ded1210db536de03780430ace407a6d4c2c705820c2a6d3c2831765368636088689b2f09ec88e4a6794ce40642ae819920be160c1f185c10b8619545bc420980fa082269ac8e510591d4602883df104a4224472908a8d071a0c13e82d08bbf11441b3420b8d52082c357454f82320ad40a541ab8812153c0d587510bbd2a9e19792e3154e2922680c97120ca259a642c24b18d7401420f4c578d0e1b945db47798dca1de46d04b2f965e323215dc30f05752a3619e8a8c86630cc48634c5582e64a0a1bcc03b06f1307e0af9330983316cc8eb47058dce1c125a4c19f1b792cae27590b6927b0c8c49e4b278602307a574c6ef1bb5299e2ae8a66952717b48c24289862a0a22118c23304610ade19882b68a6b162429a42bb85ae0aea546d2f118a924861a292b0814b0c1c05249178682315a325c55724990b9e173864a915b0c6484b48a786322d22309c2790c2522962ab8fd291371e3c44bceed11230604447c0db103d22264728d3502ee05d41d780c9004e0e1c7ce48839ed23a0c71b487b84fa191a43ac441088a2a4a437c44f1ba51d56372875490d71b9c8e74865a35e064a135c33b0de209aa42dc45308f1215e574850690a3032c931484b868a0c2a00fc89b003d20fe0a284ab17ed008e19793432229005e00b802303eb0cec99c4023802e0c9429f884a802f03ec00b8023019e07d2364c025012d07d61ac883f01f6297466e88511e221b2498681f490a30d1c41f884b94ba3d6a424c8ad114a0b6c45141f58a3607d40b6884910962c9c0cd819918f232140f98c88909706644478897112202fc63c8c6b05163222424c19f033240aa0fac51b164e07d44274845874636a21acc51b06b2213a421c37110c920fe0ce8199063e091c00f483d9bf60374784483b85b60d3a41cc68717d911c61978a48857b1bcc06c41eb910611c442d887f03d60af443584e70656067c0cc917b1be219243268857054a29841908eaf24fa21ea15ec67b06560c4c0cc926d10ca215c43a82d704e2138c1a6878f0eea0af4343886f09f2051442581871efe20bc5fd844510f507ae43f847110b6220c0cc81eb24da20e40cc926d10ae0b5c0cd81991b060acc148816719e120e6432887509c6215c16b831323021aea0f5c88310d6139c43f847110b60cac0cf819903d619243268857054a0c8442886a90dda292443d41eb910621ac273847110b607ac441447188e221bc0cf8b4688e3066c0cf847117ae212a41bc6f317f111c627e8883062611c409f832f0f4747c40bf458d8dde2fe229fc1730a7d15f627185068a87138c8bd453f868e3c4228dc87f1dd6146c352858d033605ac16982b310b5146e77585bb0b1a07c40b6816b0336146c3518e1d1aa639446ea8e651a0212342be451b83320aa435481990a36082c45387a31b2d14f618c877a856714f429f82b31a8114fe15c8db71b8d14f670d8db71aa10d660cd81991b2e150c70e42d98632176421f8920803f0cec0ce819f003e0c7c29e401f90a214fc16c819d003e067c185883700310b661ac853f05b220dc64c81990466365a41bc0170046044c067453f85b214fc2c6819b033220dc960888e906f163400b8023109e20dc0fa818d019d20de0cd8199046620da0fac19b0332321460c81f518f114fe0ce819f06b214f6185818d122d0b6602a8f110a7a0b6228cc6a5059d0b6618d851906b214fc41d818d033220e40b581a3151a20f416c8da690770c6c28c853f0332066c0c68839034620de61088359b0607e46b946779b0630bc0fa8dc68a7f063441d45198cee14fc18d830d0a32028442345198a32028442445199dd616ec2db8865014206244218845107e20d421f85188cef066c0cc820f0a7f063441b453d80aa3c4475f8017004603ec067819b033214f42c6853f18f2321464481f3109d14fe2c6819b0332213c5958103185e30840f98c268a7b222429e852f0c0a3b0c07d8017003e02a401180cf063614bc29f816d25f219dc871887e9d8714f429786051dd616dc43f4ebf86b2397a48bc017003e008c0678018913706740cf831d122e226c1854eaf910617644284ea58a6e14bc0cd81990b36360c6e385c103ea028c61748658df2220c0c888570dde217c75288651d5d3ac616b835290cb0c3c197934b0f22208c43d8bf921e62192752c8571d4a3abe0c5884a9d4b0c5c19787011bb6216c16b834b0f1e3bb488a913110dd2a360cd819f15193576380851097a313ac2884b2790a202fc43248ad85b20b7445646f98df22542240c15f090111c60cd819f08e1020e14580831ed52a9e3c784bb1ff528fe35285be92071a6c7b448ff85ee0b323bcc6850cfe2f648d1473185ae4b4a382c5e30dc20bdc18086d509a2174a2e8c6970db514c604e81b3041d0d6e335906886ab1de447b88ff0bae240a0dbc1b722ae0ce490a822106360c1c98c8bd0836f0ce4110831b1e223bf43988b27036e0ce418d835b004a0ce418d835b154e1cc412182a90d8208842af8efd242a2f44066929106aa3c0430185310b9e28fc84190851ed24a6c97d43558abe0ce418d835b0d821c0c3538603210614c451f41b78e622a9c19c831b06b617440db8243247106de19c85d10e623bf41108355036e0124785818d0e09174639883391dfa0c6c78882210ba22c9e1aa80491ab91c167e082688ba3) (ReplayFast.packedGroup 6 0x5c45fd884c800b22043768017106222042da82f11c6e21c425587cb06ba0fbc43684f907661864004800506c60d84006808717521e1c0c38743109a44548fc885c801b0034002851d0a2e1c847f487330ffa04ac2c98d2708ea1aba00bce3710e2220417884ab0f960d7433e886709f221b400b8a6a86bb16d41d9861906ba0034002851d0a2e0f843768ead0b261fdc0b68733025634423e5c2f11c6e21c4255886d09f222042da835f24ce0f9c051837b1062219c21d8c05002e14220b4c4a302a605740b4929b09a20fec8aa8383003d05a622784a302ba05a428c925902ee0fec239467d85e212ac440886d06f62e7200bc7e306c60d843c386b1002e22122fac2f1225a21c4255886d09e646bc37288b910c203645db8ddb10b2213433d873110b9148e8a3842c87030ebc25142f198c621dc1b183610bea21340b884fb05e221842918381110a1bac60a8dba87030bc4430852318c621dc2fa884d09f63b72178c2f110e20e0471b887c870317d4426832f18c621dc27d83810a161f843f58eed0e3606045bf80db10a619f44188c692342215233ec5f5109a318c43b832f09f60bc4438835105d63abc27084df10ce222443643818bea2134178887118c621dc21c843f10ce218c74680db228a137426f838110d917d61a382f110e21b8c343888089270d1c7c542f185e2218424981891099124e0b882f110c2124c631887709f20d8c1af83610a0e36ec3f086b10f8e22149b586eb0cf60bc49af886085e3318c43b84f905e2124c76e88851d5e22043728c1485e321342498c6310ee0bc444284f906c60d7c28387e10f8e4dac33d8be10dca2202249c4931062318c43b836306be20649b587cb0e3619f42fa8eef10c12066631887709c6221426f886d0cf6220432f86e50d5119f60c3884c8beb124c0c688308927124c430852398c621dc27192cb1109124e631887706be0d8c2fa87c726d613e42498ef510fa2d643f5871b1dde148c00680090a3a293c15a81470e7a206433e4ef58cf6318c43b84e3110a1384433886b0dce4d9a2facc6310ee138c44284df10da138443387e116b221f42fa88809ddf318c43b84df10da138443384e3110a0cbc440865f1e164b8c42942f189f20bc276ec6b11d5d0bc618984e30d620d8c1b08dbb05e23e22757c36306c205c46dd4ea586ce114c3ff4ca387ca3ae25b3c07116ce3ea2631cca318c53a2e1f99047089e05dc0ba8dc702ba0ebc8654dc78a32007c1c38478995319ac7854b1f91ca22240728b1e9947328c440870117f232a44334ca390fa22042c68ca29953371c43e8ca91c6f44c44404e0787222caa654cca91b971bcc36d8be90a224e3c2c3912a9b8f0ffc651cca314ba2212651cca3062632a41ae836110c6219c87985d7086a42b2654c18b195221325a3c275168d36c61d1925c9b47192435e85d5237132a652e8ca89a03175c6f84ca9910a063c6548d010d6205c41b183611b461e1c3a1883118d22c7442a4da389ba1442654c4fd195134ae3438fe69a031bbc4404ce58d36129a654c88110e21bbc343910d0a21301e051816e87030d741af88711952113c6038e930942136c1c083f911d932a61d18870994713a44334c658dde1442631c19110c1310e18d8fb4985b161c5c74c2b836a16b410c451b84ea4b7c28d90789853196c013468d8d1a0612612c17d105d305e7458c6303f2381a607cd0112b92a5e13a8a9697e70d841b18786973b16d41f74b9580ee209259acb35172a19345ce4beb83e6372a5ecc33d20b910c61f88430979317dc3184bc385fe3c4a5d3c6ef0db52de62eb8eee8ef3160435285bc802f005c3bc4883802e220a444c01711112a6600b8a98922f005c6d848ed802e38da459c0171b45078e00b81e28193005c06448af802e23b2269c01709a522ae00b8d2a9147005c5bc48a1802e3c0a43fc01719c9217e00b8ca880c7005c031484f802e328a424c01718c9211e00b89168a6b005c29a4843802e310a417c0171859202e00b8c2a8fff005c614468d802e309232bc017182d150600b8f6c8a7f005c6074537802e202a297c01717e5146e00b868c86cb005c1b24519802e2faa1acc01717b107ae00b8bc8833f005c5e1419d802e2e9a0cdc0170ffd066600b8656804f005c2a0401f804e005e00f853f002e146419181ea802f005c29f82fd05ee0d640cd851b0332166c0f885370a5e06740cf8eaf1b8e028c2e18e0f04ca1a9470882cf105e0f241de8e0b171e3832417c51b1142073445745198a7e0bdc00f83490336146c0cc859b06b2067c16e88490a3222aa00bc017105d14fe00f88471086213c1a4853f0325211e4238017802e217a423c847109f0d640cd851b0332166c0cf884f054a1a9c43f484f803e066c28d81990b3607c429b852f109e170c0518ef51d5d213e42783590dee217e0f5801e909f0d6400f819b0a3606642cd81f10a6e14bc0cf85bf0b823a9435380a305ba0b6c15288b31dba228a00fc35910be0d5c00f451b8a36213a77bc02501b1210e42181ea86070c0c3704ef585ba22aa777c4e91be13bae18c87f10bba42ea772c4fb0bc13b761a08f109db710ec7c04ecf89f633d22f0c4450bc13b0e27190bf20c93afe2718df09d5f066c0cc8676809b3e0c026847c97e311cc1c58bf09d07077407a826691333c9c44c4e1d89ea)) (q (ReplayFast.packedGroup 6 0x11ea294c32509e6113c0b984db07f22fb434886970bfa066436b4423810a021c79940859dea236c27f8193010a03621c4c3ad0711106e3ff8e3e87133ab4066841f15260e24013414985ee3e4a042c08507e613fc0a48eef0e0e180478584f50a52200c20d863d094e1b64417819288370fcc1d184230fda106a401c17525c9108e0668423115e479a31ecf0b0a52452c30080cd1e4a0e240cd86750c7a12823d9c4d525350f7621d84451405021604283a324ba052627f8ac0810b13fc042869b23cd021627f8ef51262120c0c98179247a056493d925d072e2c942858d651d9237cc3f285790f66200c5dd8e7d02921cf43ae907116ae02141ee4803900639f2592cb251dfb12c45074b25a7062c947074ef589fe3bbe41c81929c7f38fc062801e977737cc1588e7c9237246c1b7891c90970884425402f89f62eea002cd89032a015c0178004912b111444a45e78bce17cc4768bec9dbb10e43274ecf861e3f82763c4cf09493abe2e9802687d7149c2c0839507d53ab62ff85ed004d38fe71f801e9283250460b4e3d9c7a142a752c5a30b5e009a346c3430d193a2e22a84a49c7f2e4482b4e378746499a6edc15f20d9368e1d784a69a67374c4a9c15d12a5349e83284451e753446110824697bb113c2788bdc99bb10cc7bc495382a6007a49fc93f0872254a631c2470496155c8554c558a564b2c3b54c1583121daa602c52b0dd61daa5f9cb6f219e0aa237ec6fd12a11dae3b58a5d0a55197637086db178a1c1417b867f0a6e0d6432e4bd7a32a14da408ca93004d0cfe13a8c550e92055c19f881117ad22ce1a3817317ca0d9c06680c508a621244174853901609a23b5c76b142d1eee06d87488ed7494429545f5868e1e1a007c73b001d103e37285f484730c4422284e1017e176c42990150986103c3dd871b0ed608e2429c3110fc61fac3b1871b047308e417792e2847302fc2ed82388ec313844ff45fd8bfa17ac013462d9a660d142db86ed0c5a1b7433f852e8e4f1c9c32192f48e1b16dc3768bc50db619fc297862c8a572864152c76103220a9215ec52b1ffd0ade1c3847c854b1d841529125142d0a964f2870d0ec2285c18988d5135e20dc4ff8ae913aa1bcc35882bd054a25a44cc80dd056d1c363b089e5142e1bbc5fc86ef0e191d8642983490ec1214e429819291131bb496840098b5a00248b1485393ca214c46a88b3248a2222459d1c310a7284c4598853032522ce3b088b317e60cb44d74bf386260d443c88823142a24ec4cc48b3832622cc5f0c70701b122ce45987609753005c23e48b399ba26bc50a8347065a150c75f8b790c9217544ff83f31166270c3268a0909e20d9c2298017084611f40668b9c91670d1c28d927b13aa2ea44c088b323c12ea690881b120520aa413b8b9d82ce20ba554c5ff0cdd1d863b089e5265e285a535c34515cd293e27185090f921fc228dc32102e609d40ab833f0e9248d443f851a9283081498248b3935e27540e68980915b06c410a86a7055122163528bec902b055c54847618ec24afc4f2471d89f61c746fd4761942a23544f28189142626bc2908968856f21f410e82b70ec11f6627393488ca3194440a87d88e1b27fc4428a14800b0014386400f800a003a3f7c0050fdd1f6600287d88e130014384470b800a1c2a444c9ff101a2662442c4e90bae37c419486e0910341dc8738f5490e341dc4388f5490fb0874456487786324632438c50121cd21b61a086f30dc1219e6bd84531015034e4a080d31c7e3fc2431cec7257a3a62395c0dd020e1cac3968eed0f6a42cc63448618bf247ba42ec8230d624d2442e8fa086970c4c196834b0f221ac452485d9043a3e6442ec4c105112166110834302e62fec7b491bd06163c5c32187270d3d215632b8bec90a72fec50b484da33e32f2418c3170ef51aee6d186ba904b1bb4152481986263b3a3e5c1db227e036c7e747878dca1b82390c32d1efd1b561d2904a8cfb16d441245f5978a22ca152c6db0cfe2f1429788a30b5218aa0e0c1bd054901360e088270099178e4a381928a3b1b9c5544517855e49ec15944cd8362440223acbd30bde178c1b1c5370db50d86556926d0cca15a435492d10d5e14dc74485b715263e0a1afc0b90baa413a1aec3f31f0d0bc61a086930dc50616370830305ee150426d812b8b9e1b52043c1592675005e1c38ea5103d00362788e8a800b318c0028876801302747f18093003d001600284e3110a2204270806310cd001600b887109f200344268881000a21f400484450a121f843f587c70e3613e40958855163a3da407b86a10d4a021a095c0d90de21b9443084b51109021e1a3836306be061409f90c3092d005e006884d10722202006c881000a21f4004844506c60d840b884fb0a121f8477687d71bf61ac442a85f5110900264408831031a21840c3884d09f605c4002887d001a21c40048bf30d620bac442864f00c610e4433400d906206344308187109a13ec0b8836306c200347b48855002e21746ed86e5110a1ac426684b4802f20c40c68861000a21f40c3884d05e212bc43184ab10da05144a68af108722164433866521c100361b1835f0cf61a2442e8145222a3dcc24b4009865e13ec002887d0e861f8c0c090150a12036c433843f1d1a218a002c2f11102001443184af226221c2002c881000a) (q (ReplayFast.packedGroup 6 0x20021d5cfa71ee63f2c7c785331e0a4d5a0f0c251010a13fc0f0818921aa203c93983aa87d716e41f643ab831243542808357063a0eac039928f253e3c1478086c709ed0eae1d18dd3094e2efc1f5821709b2083a0f0c251010a0d5c789831d03124354407880118560eac0af859f1eea085c7c7929f03c21ea21d5c08509fe0c74789835704a2062486a880f10021bfc36484f70a020eac780c953251e02d479d4801a4e615761668f0100ea01cc7ba88010ab93c061668fd88f5337e4297459f8c5216843d4824c893f2dbc78243ab98563e9c364826f1e0e2dc42d08f751f1d09be2528381263e4aaa128c3ab04de094404e80931c7e05d447243ab8756307c12843ab810a1bd40428f13075609ba020c045008211e2036c06d00e2432a1d5cf9306ae0c7421783a3093d09be1288c1f1e26094413783ab0b3e113c07e80c512a63a3e0b783810a310eae1d5880f11c90eae06680c512a605bc28c90cb07560b32137c251183e09ba3c5c4a3094a0eb434a88a284df4924137859f01fa1e2c068459f802206cc10c859f041d09be0428f1304de03f25e7c01103663dcc10c8585041d253e950855c915f057c04e894e8f530c1411282d10d2a009a3abc357063a4bf40ae81530b4e06c40d9808d17220c2c5b881231fcd169e10c820f0b4e3d2a26cc5b303623c1a166cf390f5109be7478f730a6609bc2c08b4484df0d5c18e920b0432420c7df80d1047600849ab4251810a0d5c789831d09b21bfc12885f904de0b3406289530eae22bc4a7c093129d22be27f80850bf209bc16680c512a61bfc7898c2b02de1b24457860d027a1a548ac47578bf209bc06289530eae024c0b68e3f1e224474780827f115d1d5e13780c512a605bc3ab801d0362420c8758bcf1e72393c25342cd81fa092c20f80a72115094604284d904a20b347c98f8b0c52090c10c42cd84a20b347c9c1cf0f1702c421642cd810a094426c8357059a3a3c788816f0a6243ac3c542cd810a1bfc18e84ff02a63a3c36482cd1f7e2e445b88248859b43642984251810a13641ab831d01fa05ac0b6825103ce0eb41668207049614bc34a8522859b3c04166827d1145094607e809d0126203c7888f0103ce0eb47c988a30c52148c911821104a24c7c11e4d978746206a3abc0cd1c7e3c44107823b0ead05860b08d969f27092c12681b1036a0c145c88f07024d3dce7a5855c8f531ea42ae44d9885e0e8c40f84d8929f05b46cb8e3e8f4f41cc71f44d98f4e02141ab8f13063a10b41fd81cf24e6127e6bd83af075a3ce424f842d07f6136432585bd108608447b9823d04fe007a24fc3af075a253c125824d093e06cc18293291721253e407824b049a06c40d981b517223c1c89a47a78f4e211497e925903de424c10747a781fa3c4c217842d075a253c2ae87a71e71157610b855d041d3e2e18e815f02de011c8068fc3004206c409e4f23849617fc2a0c54116893a7e22b8b9116e1092627b80d11f7e40ea024cf230092092260ec0a7034d070e6d28d1b08be118460e9095038630fc0fc8dd09a3730dc70881f91b99307660e8cf103f2339a345ce111c8e07ec6e645c18b82117c230816d1a35170674f816d08c634320d2c68b034a17026f0c4cf209d31161d691b2982f135c78349419d5a46420fecc17128231140fe8de09f0f3c7c6e74f798d7a0c5c4e34f7580ea01ac10b4f73836608427b6d0a5004d3d960c480849a5f149c6974f4380862524054815d03cd3c2619c8221063a3c8c4078d111e12180c185853924aa25ec140811f040e054c0b7475782ea1d5a79dcb7109b53c6629c828106ae48d2789c26b01093c4679c8fc9094d368e7e580731b453c261268563048d2dc65b8830a9e0f11545b89235004d2c26222843b16113c062d692869deb0c5c4f64eef87b60f3c6234945928a277a346c1590d19251625889e286b713cc1ad491b899e442a0b1c16302c238fa457c8a30a530eb4825424f86560cb448341bb8bfa2f4a042c4ff0326021412788af1dde06ea127c24f09fe064c0428ef703263c0406c85290e0d21fe2c3858107d9093e12784ff10fe064a127c4ff032648f427f819327163bd427f819302b2093c0428945126235945a3927b11a60e345dd891b1d313c0e22784a100f63fca457c8af0325093e27f8193010a3bdc12748af9526113c09c81591fca3cf481a88af2195093e27f8193049e14a427f8be109fe064c12780851e0305cc2278139155a05647f2922b219630b40b74aa99d5a465a43fcef701091e4e2c184a6849f13fc0c987931dea02140ddc49301da03cc190888710fe007c0dd80cd24220a8c12782790c022aa23c9c4ff03264e2c3c94e3d81b638f403f818310fe05ba3c9cef51dfa1e4c04288870926036c43f87ff0376452471e80b900fe0e34029456b837a198c2d7856a9dfb3bf44fc4541952623b2095c12b0a81332634d82d2990b138c4f64b2589be278a36bc387019a107a31ec69b17d915762ae85bc810b13fc04281928bcf3914664810118810216042863d13d502160428bed0d2e1a44451867b24e6470c2f3863d13922c944da89db0dae261a592c5ad0c5d01260248fc0958310ec38e46d9866a00ba36bc1cd057518f68988084884703341378c84810b0214211863d09fe46da31ec4ff0e0e14a40c943f989e60fe41fd81990a32) (ReplayFast.packedGroup 6 0x480493f4b71a20e1d9c0b14b678d1247925aacb9508590cc6198878f10770cb441d4b09a57a3d8431a4ac3865a0b5c1388b8702c528b62748a2c94ef038c84e4a719d363b141e88c5a94cf38ac64c84071c89297e070801e949f12b45fb4a2d865a398a514c687174d289e584890a929f138c9a44941844e007a45ec3111db9222e445898a8c5b1bb43169105247d1f2e19d87ca90ab2e2c5cc41bd86420d0413a8173246a06f442a42f58de20bd2407c227101d1c3e18282fb054d0b9e173870e85a3175445e42cf8d5a0b4416785b70b3a47fa49fc43f16a922be37d8b14912b0c4418788f090eb3da486f826690df10ec5274857a4be009a407c33d1f691ede21c850a8f4f038c00f478d931e1fc44ee478b96fe26323bcc31112b11da6074913e8a07176c21c85030ed2441a281c4e10f721e34281475789623b0a382c4390876243a171c44505c624ea0dbc4e1036d1bfe05f89588da7297c3f88a2c8be717cc8cb413b8cda04ec97b46538ca6009a363c19f239905a622783a302d11976501843f13dd18fe1f989408bdf225449f45a7807640b21fec4f907f906960d285c4852f0a6c14b45a58dca2f5a00bc173002d0ade09b82b68b3f0f84651455d895636722a8c70125a10d863768360866f0cdc62145418dce2f22103c2071b6d14961878ef48a0b1b9c32e42a58d6e0a92280c01d18a9130e1f08b6688eb1b9423a44a98d46393a104d06304110de62a8837888b7083453342318d6208c21fec4df0a090eae19792248107080404143598402410a0f1c32103c50d5e1888fe0859b138c166426f8dce1c1413742cd8626215a137c32304de067c26786d10bde0d6447691cc85030c4c503426f8646067c369425189c226aa0dac32d036909262eb8ebe848f04fc548422b96821fc456642118dca44ba0dbca4f0fe2177426187b6836b177475f41b39f7a27b20b1c3111f45047e1f8842c81df1954331802681cf0ff41154049a2863bd4561401d803a240c024408582ce21ba024c085003a18fc042801d036e088418e91a11ed24c84024897b0d22175402a884b0502047c09187f3048e081c0b740d180aa169c8ab409b8b061282037d0830362488c0b682a304ea01ba00ec085257e02147bb801d0b223c4c0428357003a026c128816b1b61026e0428f13003a03442e288c31b9e166c2cf8f4280e701141ca406b9a3a07ec677401d810a0c74292806b25660072035d27301ce01cc0358085063a0d5c0b581891f4e3e3c7e591571e0a09ba039c0e7010a0c741ab8f13059a2f3c0398075177e3dcc04d85850756420c0c18e9f095101ce1ab807281cf0074746927301ce007479c8fde81cf007407388af041e085c0da81b30ef2058c16940e7810a007418e835701ce03bc0da854081df0844077831d04d63c8c2de80cd0bfe42e43c540e781ce03be1d68fde81cf085c10781b50ef206c40d98c17094a128403d87a680e7085c135894e803b49cc7b28085063a09247d3801d00ea116c94f8fcb01ce3d2c0468f050a660a041ab823c803b007404282491eca3ec40358fcb1e0a0c7494f864b1fb203e405a8085063a039c046929f1f4e0eb40398f190c0500761078217036200740774073a53e02342fe86c7266900767b2824907463f64039938d10de0072077c1b1036a3d941248501010a0c743bc855d0df6368c8ab80ef094e12841ab80731d3d03be7d3831d00ee4a7c1ab80ee849309242d2806f80de05ac78845a58492029c217808506ae09241d6816b013a0c741358d710b4a08342de864b1f8516961089223036a305c47684a4849302143ab808509fe43641ab831d041e085c0da81b303623c6c3bc86ff0df61a9c2d2842f182e0ebc252816708fa41cc4a98b910492445a077c0ef047920066618101186d1d6e0fd875a8f1705ac0b680930f151ea60ae83808f17447471f46ff859a10ba01ec40b00791b262d6802681cf3e3c7e5824681a3021499b808501ce034431fcfc706720c744bd8a930442171c93989208b8f08842e392af03be3db440540d181ce240c04280e701a21b22077d0a70501034631f831d10961bac37a81b726423da4077931f002a034478446c9810a3f1c073404984420c74024463f80aa203c2d3c5d522d9164678f807902be339226ccdcf1e3e0fb20f0c305024e2e42073c08501ce07841d1924900d606247ec41e1810a0d5c07381e11e261bd4128c3a307da4964950901c81cf02140f084d90b3e1bac0f084d914ae3c4c04286f50b8a039c6e7887481cf078426c8a571e26021437a85c50312182c073859104a238ea26cc1e109b202140b58f1303ce3c7c4a486f50b8a166c4c344d989b21bd404244d983c23c4c2e284d9126221d47c38fde89b3078478985c51c76383c26c82051869136604281e11e261bac0738f6509b1167e0c492948b2329c438e8a2689b329dc38e8a2884a3164438e8a7683c3021418e835704a20784035818902d63e9c7d88fcb101e3c14939826f96e209ba0f0c251010a0d5c789831d09fe0784227818909b230ac36485a70b3e057c3c545a78b7247f22cfcfa70a02113c00690d50722203c1378167251e18fc23e44d9983e0624280844f06ae0c742ae8dd31fce01cc4a9928f253e3f2c2d381771e0a048c11e41e184a20214789831d03c2062426c85f9253e01dc82544d9a566)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x205409c86a5064206f2352c4ff24f604e41a389eb0cca48445448c2512f205ac3528dce902b27ac419876b102a12ac4f14815919a036427f89e9088a38f440a927b176a490c0b388ad1a3625e245ac189116923e6383927e916b029477b89eb10660d1c40a927b116a1e1c36148b582e604e4332926d155a2ea478d8c1d1f051b0e36189e890a31b9c7c6483383121f2641c89ea8d8727b44c889e313ca24ec3e4855c8cb306e4550463f931e0b8c4ec46358bbe18fa2f9cb6b095e2d6a2cecbbb1ac9146e2558a0e845708ac59c44f791b2237449d88c4814b061c05243f1938612ac4e0433f819617e445a8850826705f40998125206906f60de8dac85d313dc3cb423b86224b620ddc0cb0bf23e142f981bb0c6a107c2ce82bd072508565548026814b029410a89b48427138c4e540a5814a08544e440a5814a085446d412990663e2418888c4814b084c28d8215262e007411d832d0cb2071428084f90bde3dfc28482eb05d21fac507871b095611346dd83f1014a0cfc4c38bef13b502961a381b1025209dc05288f90d86036247cd211173a0aa232cc93d0cd6140427c85ef11de14243f589db0e362fbc6f5898684770c8c0b984f50c023c2c3bb83f317ca4c2432c834709b602941b5830b025e08ec5f94213842a084c502899f04723bdc51048ef89c22812109c2150a36084c58d87970f720cb41a488ef110a23c45108b8516b213e43b592b31df923de57684b115c923c61918025239d23be0b9866b1629221626f8a0e8a37085428d47d7940a283c8bb89f88a370d2427f8ef717c1145e3508bec842b17d410a44f78f72157220dc3dd1efd08564a182150836140446489a3088a0cb47c089ca8837250c10a841b11e22464482893b1df6223220dc943042a268c2228349065a272c7c088390ed5085628b851b042a106c12783130a0213e43bd84e302e6150c7c486490956234c58a88d088370c4c271850109f211145c287210656269210ac5170a02007446e851b24f626dc0b9895509f20cb406c851b13ba111427f8b850a120bac17487e10fd61c6c5f78989036249b4508844d02521f5c13b83f1110a029410a84f72326027420d451791ee26dc27188150a2e23bc1278a488a2f205447b89b7088a145c29584f91f0217841958ab88a2f2d1c0ac86870a2e269247bd14302e60cb41a887970f722bf42718a490492150c32488390a5613e42ae8b8511f223dc58ac13917512bf646e8afd107213e42954afd888a05cc8a1872112ab2a543ac81390cca2ea24a1c94317f626ca4a1c94317f623624a1c9430a0213e41968bfb1446138c1898f8122f63afc7c4844107ba19242ea84ab13ee46e45064943962a232458a936d065a2fec4aa83511d7e1e5c1aa87b9107214ac2ae8afd12852c5658a8bfb138d2c565fd914316361e443cb87630f722674511887d140620e4295855d141a2bf600b8aac87fb450c3ac8f88825306c419082a3205204a432483fc95c71bdc27a8b149517032c2fc8c6b10a1298667e828b051e363c89c8e5c84630c5419a82308a97152c3574a4f89e2371a47fd0a11b9d0af69b485df1d590a1e15e836a850b0d0434481a982a206a2118c21d0bb21ac414382850462444a143c6b1221e0a1c7ed82368cd321ac334407580ea10ba441c01500220592352c0d917da1a9438343638dda35c41b1486b90d63bbc538486b87920f541eb8c4a8d97316c1e383c3189d19a66248c588bef3c7c52b842e8377031c8c7412b825606ec2fb8669031a1b2c4f346dd81424c9a334c0cb2619058e0658be4825704ac19181bb10d606344f3818d02c504ae095899a8a5b3d8c06b85190a59199e06f91508bd30be447f427b84f604c486b412b831a27140c386670bd206ec4f38a3d0255199e0dd91d5136117a657181ba857f051415f9114837706340dd4387870e10721afd31506be08d210fc6e50cce1d5410f82f70bd214dc36e45fb8cd217ec441466989ea2a2c33488828377293c0dd42a1864613d41f9881f1006038407280c9003e413c20e8f97009e17a402888ed0db61b8c36082a0949f018c50e48a581d2207a42ec23f02fd1b7e10e888d0ece4c52206c43508191b461888b708d9706ec2a08162881f0c141344163837647540dd89b113362b8c57e8162830b1b9c36d8d7b20b210bc2c3818482c7058c4e284751439058e0c3812b92d6087418886e713ae2bc416b8a1302c61e3c20780db0dc21b6c2e8842d0606416417b812a84df1b9c2e8826e8d8f0c4c16b885d212106ee0dd8a008caf039400f43858dca0e120e0c275064a1a6432b819f0381089611291c08ca72cd489346478122007a1fcc3f9085917ae84c87548b4b04bc09a801e881f3bb492942118dca2f4c33085eb0b4a1aa20ddc9e7030e06ec4b58a1b143e0cbc8b38d0080df084487883250142103c03790eb114a4a848cc8db10b79127e0d8849e8447088c87d45fda3a2007a0ddc1bb04222872207c30105fe43420ddd201170e279c0c381ba870b46541928bc50f0e103c17f83851ede194c3684385899e17ac2fe86cb0b4a191a0ddca3d12d6284c4eb8b1d13622bc44e28f8d141628745e28661162a2f4c26785d5070a266c0dd85eb0cfe1b1a1c2caf1138a287488a8eed0f1e1d0c3b181450622087441d9315130606841c28a6113ea1b7c33d8a4e970f) (ReplayFast.packedGroup 6 0x25b2037c2cf014a01bc137876b0a86279403b89690a5e133423a8a1913022bac21982cd13e514be23a852f1331150e1378a168a5f28b450c407784de01dc4ff426f80de44c4137429f853e25c2137c9eb059e01bc297826f0712267c5168a248a5f01dc5024389804a1b6c2e886310d2214ba14fc1b512b106ee196838880ef01bc1678543053e15ac4f2876b07e606ec33287e7026610a440f807714bd06ee33e87610196455c01281ba8ec32b8c48284e3141226642588ff920ce27cc324802525a10ff637683fc8cfb2b8c50c43fd87e6207c36d8bc501ca10a433f867d07f915ae2a1806f059e15ac3bc876115cd1de619a84fb0ef222422b5c29f13c90ff60f5862a853f01bc898854300de0b3c14f88f1110e00342b5833509f60ff43bc818101b63a3477e43fd866a13ec1fe47799dda1e3c446899e853f0b3c2a1806f066a0a7a181c0af003d0a7e1378025103e4acc06d830311ca0a7c9c1916a8ec30c0417b90bd0a01150e03780a50a8625a2330c4e312e115ae28088c7067d150e01286db0ba21a440f5863087131de47c440ef89be259a037c0ef142a03bc03782cf014a0e244b483350a86279450c824913fd150e4f282110ec227fc45e8998871303bc3b5806f059e02944b4833513ca2a741c480cb09f6286457585431d7e48c421f86490baa06044f98225083e036c2b58fdf0a6e370a1c4c28109c62862140c99914922862077c06f059e029407789e9071225b43308a9509f60cb4140878f0f2e3bb43dc81810a1a141c06d813f25fa3a24419ca0d096227da1c6c099003d0e2605282cf00de03bc4f4896d115a0fcc27d832d05021e3c776818101b610b2140c4b5144503be03782cf014a03bc1c488330cc22a543438b4713463a241c6889b06263bfc1408a1113ba10fc1b784b1129a39ac15a8ea891372a5432784390cb920ce330832d10650e2647a88ad11360e24280489b89f60cb48a1889b06a123d64568f33071228c43c888230a7922b627f8a27032514f64ac893b12e103be03782cf014a25844a2866116c214f4443833509f61a1c4d188ad0a121f84776817f027e3eac25383af01de067411185a5003e02640b740ef8c121a1c32a86e305fe0bdc18091c101de009c21386aa8a7b13ec00e866116c226a447a892b0a7a24ba330c661127d251605282cf00de25144b04a27910e198427a881f01ca03842d280c9003e0aa40288f44928b0cd454e8bdd053e268c4a28a268713195444380cb04460fcc89e84290712007a513c88f22d526a6222871c93471ecc695493f8dca2f02482c935143101be50b82cf0c2e255403789eb1442241419a893f140a0924512493fa5662c7c77e4905926a2892463c3a301463a341f480e501c22b92457c44f0746028c1f4924907060384699406f8c2e25544f5806f14410a8626f8a0c80df0b3c150806f06b6071419a8efd140a10e4925802e80df0d6c0e2833509f645147f08f470a0e036c188813f0fd61c6c1a992fd071a283c502899f13f22d1c1b789db05b6261c0378e2a915b10e449f483392ca09244b84807a6d2259a30bc0a512dd0ea60518e3685d31fbc4038616859f268c0eac1d5136a252c0ea89b5014a0cec0c6826b059e0a9457384f915410b3e95f82cf136e46bc4d642cf831a256c13582cf136e49944d242cf89be26dc46389af10660f7448242cd814616d426c41d5814a26d4174895b134e07541b086ed225e0b3c4d682cd112e2bea166c32f09c60ea20eac0a5136a0ba44ad89a7135226944da82e9014a07544ad89a7059a22bc5138a73115a2c3a544c1b124d929ce197831309f61dec918850d0302445409f80db16162c140be81390cca1f9c544816e944f26d417480a503aa256c4d382cd065e48c4286813f267626b2166c9a9059a26924d4c32f152204fc918850c859b0cbc27182cd075326bc2558fb2859b22bc34389b3059a12c432a832f062613ec3bd92310a1a04fc4d489ab01960ea24a7c0a121d50b36157832f09f6138c7a382cd027e0ad415884a71e723802457c8250a020cbc18984fb09c62d9c4568aff170a241a456c32f084348c488a43a9a28e3b1c253842107523ab20eac2e9136a02940ea48978626138c4564705826a05ba0eac95b09f6269c19781d524da2ab41b08f830e0a02848b0813f246205fa382c32f062613ec57583510e0a1e3c44b8a2683ab256c4d3831309f60754376912f059e22bc5858af9222a05143a183ab10460b6c4a78a730baa4b1a167c6ed04ea1a241a082ce915f0c4c27189af115b12ac7f041d5934e0cbc2718abb115e2af445684ab03aa2a4255ecb0f14922afa457c9a70d0e22ba55dcabd14922c32457c9b3065e138c52488af246212c4286907f15750ba64da82e9042226da572c37f003d2ae61978f7c85d326d417489b715530c8c3aa42e9814a26d44ad89b7134e19843728bc105d226ba456c4ab0aba3d1c3f5814511592a864c589b30bc2231a544c0911c7d22be27d84e30a0e1f8c411893b13150ba645782e9135925560528f32928710e448248ad8e3622b248ccf7b16fd1a7634e82d30b16129a456c8ad15e924160a2894c916b0c4426f8fe0915f2dfc4c548ad96fe2ae2419c4f5115d20560c489ba814b062405241bd813a3c82052c1bd014a26ea0dec187031222d40528ef7037a1a962fa89ea837b)) (q (ReplayFast.packedGroup 6 0x49ac1538b53037209e4757465b8cda196c42b46598cb2196c387463f84ee214a318c4af13f117ee3698a4c8bc72b7c5668ad712862b6a136cad909562b6a078c0f124d2267c13680f101d611c6934896e84db09b48ea80f086af3a94355426d81e249a41368a0f0622137c1ab8705144217ec76e8a0484db03c407584ff08e203ec136819288e303c4934847109ef06344f54471919a09b6375867c81e303ac13680f112b10a064cc83a9132503c613680f102b2265c4c8832f133e1bb48969105176e26644c7867b107d03c614084fb04da03c4462899d031a26448a1877b114a2652140c9a104db03c43ac80eb04da23040c6834515ce09be4b0897109fe25b4524832b2436257a136c26d01e21d6427d85070fc6208c137828106321af4238818d09ee1754376863089ef27ac18c8fe088e309b43ac80f104de0a0418c88db128e3f84466428191ba06341ab89ec84df09b43ac84fb0a0e1fac38d87e3104603c413784f7031a2dfc4f6426f84da1d6427d85070fc6208c0788319127613dc0c68fe113d109b6075826d12de259c255912d12d109b61a2826d15ce1d6499785e304de27b4508832f095644b4140426f8bc61d64238826e8bc7283489684ab142909be89686c284db03c413688da82b30c6c0ac426d831a067a078c0eb09fe03ec078826d0bc609bc3ac80f101f609b427d85070fc23bb407d80eb0ef214ac88a91830c7d1de627f81ed84d6064a078c34515ce03ec0f6851b0a563bf40788c191ed223b4959860924bd07b60f68997095644b44cc41ed84de13ec07d8a6b0ef209ac0f647798a5612ac171ca0d0bc22842137c0fb0dfe09bc07582e28bfb1a3c6ed42e392ce12ac896852a84df1bfc075897112b2461c137426d8276067c136899f09f61d6428387e11dda19f419c831b0dea1f2c171863f120a0ccc443916b01b63a0c8589151060a17f2382c51b142d04ee09d82a181d64c3c79941d18a16141c22282a08277236c07881390276267c37f84fb03a20c6c3828a2f238e192440d852b144a138c437906710521ee42848441001a1de44f7481b927e28948338821101f2b144ed476189c62682078c0f102761d845cd84ab096214ac4078b888ec304ec07886ff03a21d8427d85e11036221c3bc8efc903714ac25592bf172d1d863b0852b11ee203e4438779813e245c1d1880b22be3f7c06a476189562bb2382c31b0ec204ea37fc0eb12dd03c646d80f10dfe04ec4f5826d144a13ec09c84e30a0e1f8c41187050a6b14d4833470589c604e418d91ad04ea0c1419c898f06664a348b5426d81d625c407586ff13d60c6c13692c904dd09b6075895881e3289438284fb0eb2141c3f08eed0dfe04ec4f580f1222a09b429542e385c62882136c0f106364c1c18282af0eb20ccc8b580db067223c4944826c81e30c6c27d87590a0e1f8c411877920ce19244ed80f1153d1de64c7827501e246b2382c0eb12e21bfc075870512c11d8613a93068e0b2564171932512d91bfe1a481d08d1b12bc28d893f144a27e435d8a048a6b19248e343438dfe4e7451541b7887606da0f6c34509fe2b9c65841e5828a0eaa0efcf2703da16141f641d189fe03ac0c940f184ea056c07885a4827703ac27f813b261e064a09dc13b09fe03ac7af8345033e0744097813502ce2c747b4885f21622184133830503ca3c9c0f3919d1afa472a0e8c19f027613fc0758f5f068a05bc7b48f4d04ca0c1418492df25da22b4441419f94d6191a0acc6f5261504ee27f80eb04ea056c7af80f10b4a4b7c6d68f69011a304a078c177101d03ae0c380eb01ee226c1a1889e81d703ac0c484ff01ee490a075c0f10d1a0564075813b17da2ed40b38323233a4bec382853503a2077c0cf453582aa053c1a18173109214d4113884c8e0b0c8c1a192a116921de209dc761176903c67b4868d02b203ac5da816701e24ba406c90ef1afa1c3a078c0eb176a059c0ac8f690d1a4bec1a18269060a0bec5b792ed26e604ec2c3881a81d703ac07885a5272d1a3613a815702b62ed49cb80eb0b4905660ac87050d19206e7a7881b12710de61bc8f310b4d1a36443868c927f138c512492f813e05ba3c6cd531ca2123473245758f1a2742207c345242a0c84065840f22ae212a207c0cb016e15d4207801e8187276c4818a16816f089c06f83f7018602da207c0e3081d241650c911513b923d67938b8091e31a5c5a248ad86360d148fb900311da2d1244dc51701b122467658d6909163ada1e0c3c11d7120064008e388c7f18fc4ee4861928209a232cc3050cb22c9a09dd311027630a23bcc34302e6400c0cf82a68ec32bdc5f641df83be3bca33ec31b261515d611083210ae9191e27f8c08870f13c41f980e501c203241c3801e842b1a6434982148ba31bac7c6456b8b7608622a1c0cb10c101be03782cd2596063429542cd80de4afc16782cd09c2150c56084fb00de4b2c0c6801d0ad61f8c80a88d88ad7208c27b454380de0b3416780a5031a007496588c112b2447c4b8438d81ca03841c642cd859a4afc03742cd80de0634166806f0a860b3c9658a9511a20f7438e454380de0b34167826b259600343ac88db13522882297c8dd1352288a166c06f014a09ac16644cd8132191a166c18d257e259416692b3001a3bf2166d2cb003a25c44ac826f92da0b8c46040778a7a) (ReplayFast.packedGroup 6 0x20543b5855d0fc6208c83289ed036f49a44f54141830e0d243b5855d0fd61c6c3f18823036e0294832830f1d622c6c4d289b7028226d20dbc18706921dac2ae87eb0e361f8c41181b720ca3ac41a991f3163a2774372819e836f061c1a4876b0aba1fac38d80b7131a4b8c19591f3137106d60c489e2833f0b5c4ed4129888a2cca08fca23088a237206bc8831ec61d0406b40ef82ea114c81840b7850602dc05280ef023e04a426e88b90cc104a608f8283016e01bc052819f0956259c14180b700de067c25781b503ba0754094821d023e03bc27c80a5027219949368b5306c206840db832d062222347bf86df01e21e442ea80b90812208c5ea85fb149229420dbca4b14823bac84f8a42836b0a0c05b806f033e12ac0ee8129023e03bc05281d512ce49b498481a10baa1b7c4b0419f85060774094811f016e01bc27c80a5033d056625589668253047c14181b4823f06ec14180b703aa0cd4077806f09f2047c3ac8761152a04e43328b07213e3d44257820b0de232148a1888d19ea04a43c78ff502b5047e0dd8283016e075419a80ef00de13e408f81dd02b212bc25581b704562c1c1b0815b027e05fc3a18eed10461e3c446826393da24ec4f4422b93c627c45088a4922f628343248888836f0a0c05b81dd12a905660ee811f03760a0c05b81d5066a03bc03784f909063d1c283813f028a1f8c3f58a9110461c6c0db888d02b20ff4115411f83760a0c05b81d5066a03bc03784f90906047c5488689027e3d1c0bf84af1dda1e3c131826d22860d42136c26d15aa3714583426386360bd208fc1bb050602dc0ea80ef00de098c1b0811f0956265a08fc33502e213e48b58f4701b605145698acf0d62113408f8dba84c706ec14180b703aa0cd4077806f09f2120c05284ff03ba098c25782750272199458382772286064c0ad813f0f4509de2f1909f15a909d6255848304da2bbc2108ace84c70cd427c8f470a0e05143f58ad31fee2b320eec0ef0636481a0ddc0ef0376137445c41bb81de11d40779265050602dc03781d501de4b2c0dd81dd09562aa454e89d3141a250c4fe41dd866a13e47a38507028a1fac38d888d24ca27320ddc283016e01bc0dd84ab01de2aa44cb41bb850602dc03781d5066a3d1c0a280ef24ca263a077c0ef050602dc30b41b5816e02944ac40ef850602dc03781dd037603bc0ea899f144a0c644f5888d036a1e4411dc8230d1907760ee84e301de28920eec283016e01bc27c85070fd61c6c3f1882303aa0cd48b580db037603bc0ee888d0366207c4f041dd934212d44c841bb831a03bc14180b703aa289446d8521257e2882099cf770dea288a077c283016e0754077806f127a04cc4cf89eb111a203c3c741b7866a13e464185071e8e1fac0a2871b139a223447941338ba203be14180b7014a25bc0998283016e03bc0378a0f144a225c4f54133831a0a0c0778759016e01bc28d8283016e075464188da81df0a0c05b806f09f2120c05281d50266295496580ef037625820cfc1d50a0e04ee3f5871b111a2582099c885050602dc03784830e0a4b2c0ea833509f23d1c8b58507027e051406d87e10fd61f1c38d8133111a27344f1844d068241e433d8db9092104ce14180b700de120c38284f90a0e1f843e381d5066a45ac06d8f47028a04fc9658171131e265c4c8844d068241e47f0867b05d612446dd8397086103c64468767047503ae0a288ca816f03c409c813b0cca2d4c88180f102760d8407580f1027613fc432912d0a5613e405b8132827702dc37f413392b2038e4b8896d0bc2230206fc971118225941a181b6816f03c4075813b016e199458382ad02b605ac06f80e3225a0594010813301ae2272071c1390cca1c3c07181dd21a6098c17f8fcc816f03c409d818d016e21440cf415b8142458205bc0f1016e24f449f80f1016e04e413a815b065e24f44cf92e30f22208c29a8a24816f09d419782a1016e267c971878f0f223bb441189050aea138c5249115142902de150815b01e204ec09c84f3064619ac984834508fa11ec7c1856109ae2f2c15586e325f61c9c3038bc3016e1f9c0718d2884eb13dc09d415b81e204ec0c6813901420a8413b80df06b60cbc0ad816f027e08fc286415b865e0ce4568850c81bf09d40ed8fe302b64d4400f80df044e2f8a1adcc8509f62b840ac85070be605bc09f8b7506b62084776817f06662cfa1adc3190fe224ec35d8b5c82b31f843f181591dda208c1ad893b167a44545b4435b96da05145a04277827219ac7f682ad0e1e0bfc13b82690cce1e9a19cd23113410a8609d818d01e20d6c323415989f61f84776850d02fe0ccc4e6413b89fe03ac078813b160e064c09c86650e1e0ab418d83390c7e3f3209dc0eb09fe064c0ac813b054224fc27d850911b606e62228a20827703ac27f8c030fc23bb409d84fb01d613fc0dc87cb032506e632c87e11dda1f8c09d82a101e203ac27f865b222a14ac0c9800d0371196e411857593ba24ec4ec41b98fc6208c3f08eed054203c430481b90a5644542ba46598fc23bb409d82a109f619643e5819e8cb3196c150813b01e2067c3f08eed0cda1964295466d8272113c0dc8f3d0baa01545d8465b8fc23bb409d84fb13221f2c15089910cfa18243f08eed027603c40dc8c050cb344544c741b982720c6c47886590cb6))) (q (q (ReplayFast.packedGroup 6 0x142421989f7115e28545108f69163a1b9490d867b0e622762084c0c3114a13ec05b8109132a26340439014821313ec5bf87910f2e208c3dc893b202a281c4df810913fe44b4502410995e2048a061c005002e030c4b68109016e005c4ae830f01ee25644b2895b08721c8426284c709f22b0c4b48c1f12bd042600b895912b622343c8882300ee087c4b740c3914a005c07b895908e209ba017c81f0212030c0b880b7005e12fc2708a9504a226fc4ca8ac3024727449328a048213207c00280b7018604242708a95137e021c285865d14ee35ec95c83f8821300bc06140f789c22592061c0b7002e03dc4ae4087861e2ae2017c4fb0a0e1fac38d8ecf0245001604389e3005e021c00280bd09f62c9428387e31046207c4f08185036502f600b8960800b021c4f18005005f12ac258808713be49244f24005903e030c0438b25002e02dc4b0817109f6141c3f18763137626444f489e1134e0c542ed84390a06087419a82370e6a00bc05e813b0342068c09f89df25fa028c4f28c5902860012061c087002e229406189e3095602dc4dd896113d227ac4f089e509f620c462b89ec8187021c592801712c213ec28387e3104626440db8262810f021c084881f038a030c4cb813d096212ac140899e827b02dc767898c8187207c06189fd027a26b45168185142104f68c38a0e81e70b5c0f240c3827a207c061888d0f22208c8328311038a3f84327814101e6053c07881a10346055488081851449055693f897681e303c420486de829f446c93989d081e705c40798ac282831bb43738a2481e70b5c5fe40c3865e08fc09e881f038a13ec286813f01861e3c3f0882114f23ac4283855d096205044d5888b12e603cc4da41418282053c97e89f8829f4bf4291868f139d05064c0876913a9030e286813f027a207c06189ab028215744d79131136905063f187eb10461c6c4458a7912e626d405091010b6e1bdc2a5816e81871dd4197813d12321574061827105ae21d2061d187018504f640f832f09f604f409f885c827b02dc4e089bf09f6246466e855d137a4bf44e14109810e207c0e28109061e04f44ca8edd133904f60e281091d9e24640a08a0d106612ac50a813d144105060e284fb0a122dfc80a878f223619747768a6925f9042605b89c7137e22f44c64087810e005c4b3810912de12ac25889690752258a084c81f002e25944b380b7010e0424285855d086625a49248962810f021c00b896712de12ac258896912c604f63438844810f207c00b808701ef005c4b6896501ee1eda09dc5db0f861ed4206836f0992132c144846682470cbc05b92e3131904264ac87e30276208c4ad91d5181d03de00b87e30fd6208c38d853d1d62257c932896e81e71bdc6bf4087816e27044c688b512b9014e0508114808304f40ba8fd4802f0624043931717f6005c0c38141016e035419381090306048c0208db116fa0972020cbfb068e1b8c0c180f301da146498b8041125e1ffc8b9827b04fe467434f8fd1074a3cb2020cbfb068e1b8c07b818301e603b428c931702e6053c13d91890ffe4e3c214805309aa01020a7d19d03ba3f4400a935c824702dc0a08187010e04245fd83470dc64c5c07b80a501e603b428c80170dc2093c60a8691024624cc338862e824702dc06a847d1f6e36240ab8c6f0522329a029c6e3002a07748c486990d264e3c2148ee9004e13541c5847f0ace014a084c3470dc64c5c5fd874909262ed48ce81671fa22d4c2164087802e021c0c385ef002e061c06a8141010e24c427f80b7024602941a3814f01e603b428c87870c12055408483dd06a905561c1809f037a06620a7c0d502461d249218bb501fa49ec0b381a70332212488b82fb0eaa18241aa810994c23852043c187002e021c06a822c810f4cb40a08187002e13fc05b8123029e2a540438c1509f203540aa823901b603cc07681830212146492d4199870611f4413805282ab0744466414f8dca17aa091d23d1ed22c7407b927123e63ebc06a812302aa053c8af801f04da4bec383910909e60e0c23e847903320e947a7426d868e05cc372889b0cfe1a14193847d0716308a127c4f9152a14243f18823140a09b40d94239a48603f2116cc8d02af378c46d4017831205040b988e5028213c41a38173016e13fc92280172062177c2298157064e08ac3718be1103e0774668869903d508ae1a3822b0a2e1b82115c17309e240c4229834717520adc5ce4157828202dc06c817309e240c422983f3002e0d1c5f68157176a20bc09b847d12663c9401f939682af2fb406c806302e613c48188453248a0d1c0ab8155103e077407686c50a322ea20eed2fb263e08b20e8c0b7112a093c7bf41b989e2136c1fb8a4e836b351c71c848b1c5905060a081b50282283c41c81b90282061c60a899709f2234c052830f135a0cb444687970f722fec50681d104722e1488d80630eb106e691e8141030e305427c8a0f0282061c4698bfb132e28342f085f5142105060a081890f9205040ee80a5107208ac0dc899e845749cc0cf83530f22208c8328a24837307740528187028208ac41c826d262e06e4510850b04723bf49598a0484db0c3c3f5871b163626d2115c83911b5077691e8140837729fc4d04141831206ec0528141030e1dac2ae87e31046419435289ec837705040c38189016e) (ReplayFast.packedGroup 6 0x2412094c0bd01ee030c00283250252058c0024129838a1d5447740c3865e13ec18780050252055406181570e420d4421c843f0cba1e3c5038eed1d7e45ec0bf8a050baa192409f89a3044a27fc0ac83410d121a0c1ab4157936e20c44d540c382520cbc27d830f000a0ffc0658141087e03041a88fe10f1e1e44776882302fe060409f80db1fbe030c75f90650baa1f5c8359369209e27c46cb83a706fe28240ac8285003d030e4fd835d25fa030a0a0c30f0c9d04a627d830f000a43c41c28163136a1c8421c8a0481ef04a407b81870cc103de0948005030e058c07b4129817a05540028129030e256c4b8832d04923afc8bd89650baa19344034129800a061c1c2896e817b02f409489c70282288c271831302aa2884037832f09f600145b389d9028a3d1c1d584ab05b6283454489848283271c5108211000904a605e84fb09fe04a40b984e1087240543f087e31dda208c58989cb02aa0504482815711f105ce09480bd065e13ec0028173139626fc2718313246205fc0c0813f01b643c416787211d7e24d421f85d5137a4da497e83f082e704a405e84ff02aa01bc0a081730e0e24fc002927f144a056421f8aea82e701bc0028b6702e61d6454a80ef070e207a0b9c157087e0566197815924623afc49a91150baa12ac4e8936913a5056650389fb13ba032c1ae814501863d1a0abc32f09f62bac28487e11dda05fc1238904825300140948385139104a605e84fb02ae40540aa87e11dda001403791150422276c09491e482af00140b189bf04222812094c84f044a070205ec18712da25740aa806f0252050427c832d02ae19844b883130ef645ec3908f8912ca192421f80bd21c2258a0abc005042225ba0aad0f10009054621f8756829b113c99d815302ba048e0918a4e82870cb412d40ef89e203ba0a0c483059904f61678af280df0a0c037412985060752060c0c1044503c602283e10fda11b403883650aca0d9c1c840e383e2070a06fc1f109b1005e1828726800b00140a1899e800b050406f84fb029a03c4002813d000a03c40a680df09f602dc77280e311910016002812906f603c40a686b70286005c05b83f306ba45dc31b909f1da22ee409b8866827b23644378a0281c720c44684005828203c406f84fb029a04f40a684e301c600120a7cb2f1b1105360028143259628920a1ca85000904f64fb85e1119d038e07880df09f60b6446c844102864cbc51040df800a4afc0a680f10252005c4b880e301be13e400682a4825304f40948996827b04a40a780f102aa267c0028151095604f20a8c15109f6137c0dd850682ab04a44cf8129029e03c40aa8005126e0c7c38188c509be2654560898a82ab0554094899e82ab053c094815502a203c427d84df118a267469389a082ab00140c6812909be053c37d831f118a26744d4930b1315054605b898c829f005c4ac8129800a4afc00b812912ce053c27d814d05c5053e09480f111a504a60a0814d025213ec0a78151144a17845104151829e03c446d414f829a03c4002826b0de214ac2558e508253005c4b7814d09be03c40028017118209ac29584f9095625c4094896c829b4b2c00241438e3a26ca0a0d2bf000904f6135852a82770b3c464895d158226fa084cde51d462d5c6ad40f1831a0012061ca110956286205ec15912d101de5b2836f16b5018e41487b90af9012653f855c805f038407283870a320dec2298f3c800b001400b8f32800b005c0248961000a036c017806313d6278427d86ed0a0a06cc4108eed0dc20ca40c04063809200bc4f089e90872005c4b084e1000a036c07486d9134d00be0248063005e27aa031c0170092258427d8991000a036c07489a7066a06043a1882304c6018c4f5405382a209ea024c01709fe064c029801712de01dc024801712ca0014074895b0a0a0a7a03bc01712b20c44024896501ee02dc4ae800512da10e4074895b053e1c844b79265098a131c561895e8093005c799804900a713ec00280db065e0604776878f016e4d2c3c540498092005c017896e8093005c4ac800501d2256c4468791104601dc031896e805f44c41fe4005802e13fc0c98005005e012402989ea810f09c496e911480a741646bd86ed06c616a48ad862a809302f4043881f005e001405b80c3030a01246bd9059085a0fec0848053131a267c898910513322bc44c7405389c202dc516864f139603c40d1852d00a62622084c98b1ce226da061c171016e26544d589bf030a281c3588ac3140a44144e840bd810e207c017801712ca256c0c2829e810f207c002834521de454413382291af6416404380a30a5a0452043c34522a210bc03e851920b235ec7b49037105a2e4c476838b08f100be01789e9000a00bc043881f09f602dc4dd899113c2176c21c901510621f944f687190c4e163c4f5865f0dca1aba043c0bd005f001401780c30212021c05b89b3133a271c10e888d06221e443b1813b14061384738864f144610cc4fb88af142a2bc4510926513b104ee18884f106be2c7c0d18a15130a12bc0508a21029a27da043c0c3010e0012091c1770371021e27d80b7024626340439015103e2652091c4fb16fe1e3c3c887971dda208c3dc850d1276405409f881f140e048c4ff933b1409048e88a81228213229408480c309f6001405b84ff133a271c501891909c2)) (q (ReplayFast.packedGroup 6 0x144eb8bd1031605cc4af89dd065e2de400689d082f306444eb4173800a1ba44eb410d815e04340e7416980360fec5f84163964e09a20acc469218a119a044c6ef01121b8419d8159031e23320acc16302b216ec2da86ef0a221b8419484dd14ba022457485a3224a07a42c6818f23c6249c48e8d011245058e0c780890b76230a0acc5b50dde1b8419d834714ba02248928ae90b1a063c4858913121e241c470890909d2175c1998df082af07340a28d368113055c04491250dde1b8419d89a682af055c0448ae90b4616ec89281e90dde1b8419d8dd5039a25e20abc08915d21bbc370833b139902261a486ef18ca134404485e707c610aa044cc65099e03ec2d7912515d21bbc2c686e11a560d1c3b5808921aa1e3490f853707c63ba20aac0051361054678d8d35211504ce00289e7004700140c7812b143e00140c789c50266063c0c380050626284c4b5802313ad04ce5b38132829b00144fa4141800a2802099c005026504ee0b882308267063c50e4129800a271208fc34510164542079c0e711d90346334886b01a229c41e68ea281a30f641e940b7985e383c0818c8880eb3ce403a8f4a814b00143294009868a076c5ec925704ca1a641138009164d025e002809680930ecc0454025865a3d048bf401d89fa33d200bc76305cd001600b8049000a02dc1908025003a050442c80a4800b0124002812901490016012801700920014068862d1391034602482cf000a034408f88c901e62572068c01700921b9c28e877723aa137409d4017802e034405b91c30281005e02489c7004a001406880170092053200bc50109f201240998213023e034400b84ff065e272c1899231170a445490d8914826703449348132829b470c4ae41338092272208fc049002e047c51b80d10253470c002411f804a005c0bc8f3281e720644e540d1804a01240528128809305040688bfb028204cc01280050a02047c024814d23860c3c27c80d101e623644d98a0d065a08ac20d40f3804a0014280811f009205348e180d1070a0c3c27c883101e608ac0ab88d107ba1c82079c8d301e626b208fc14d000a470c0688385061e009428084f9023e1c844db414d800a03441c2875904562a52099c141002e009400285010266012427c80d113d2278c418822b13c104ce00b800501a20e144f640f3865a2e12068c025000a04a40a880d111660544002801713d60c3c079876b11de0344279851d02661fac38d8eb1163605320a8c01713d6054400280d109ea1474510850111b613e41878885170a1114196832b0a121fac38d814c82a3005c4f58129000a03440a893171441054600b80f30ed613e418788850c3217bc09987210fd61c6c758814d86a60b744da89db24aa261a0a0c0250253005c79940f3803a0012068c0f3144a005c0128005003a1dac27c84e301a204a446d8a05087614243f5871b1d62276c92a8a79130d04a60798a25002e0094002801d0ed6012427f8a0f044203bc58e87070bf243bc36b880a81e703445128017004a001400e876b11b626d41968edb09f20c5c271832d096a1e4411d8f8881a327ac00bc025000a03cc8e180f3000a007418e932f1ed204a44bd80d1002e212a099c4f90bde1422094c221063a0cec7e38f6901ea25ec54985c71242134c9ad85ff16f503ce00281f5031203cc54289b481e703cc002812912964afc4b78521144104a60128a8511b503ce4db8025000a007429592bf026603cc22289710a5e37ec41e8a950eb23bb405c835d0fc23a044fd40f3804a237206cc58505a502f612a80bc810f05c404340bd84e20ccc15f40a382220182037c2f9202d018e06c8b670e0d00564638015017900960028063031a009441289ea804b001403180c1104a43c403789b501460c84573908f004a0e2417f83410bee1b6c31982570b021a7c072863b0b4a0a9a051c063000a43c403780a301e616e4317853f042e3ce41f640f3800a018c2a090f1104a061c037896f136a0cbc27d817102822a2c0a686b1062627244c38a05025203cc16e893522f63afc3cb83ab0ce610043c48169090a285a0a6c063000a20942a08a2480df018c002854121e2209407b814d00de054457380250712253c1a086db105a2efc217406f936a0cbc54a85f702a2009403782570c622c8a0a8ca2513921904094414d800a018c412818712dd05063ac8543152903de2fc9369067d03ce18790f480c7063403140c38182195a05ec4571a65018e002806313d2061c4b084fb018603cc64289ed0a4a20c44f080bd13ca27ac0a689a313c605444ef40bd8196012405e89e30a0e0b449b440f380c600141c289ea8187018c0c3896109f627a400289bb0186278480a87e11dda03cc4f6877b05ca05fc09f90f100de44544e68a9113d503ce4dd8005042227aa061c9bb000a032c20782cf00de0cd40b18c85017a45ac7a380db027e05146b889cd0682085483c40bd895e12ac4ef835d13c5018e05e830f0186061c4b684fb01ee288c5108063140604a421989f7134628540798b6713b104a6271814080c7288427184fb050600140658129163e4da41ae8a150baa27dc7bc84af00c504a6506804920ca285441489a30f7220cc2be40f7818600141c28a20818702f4187800501ee0cbc06184dd09c604a43ac8a9501960d443c78b1f26d23bb47cb85ed108e) (ReplayFast.packedGroup 6 0x280a142c61f1c2d0a06095809084ff17f499141eba66a07aa077c3ed01de053213cc0e51936101464e426f86de053207ac3f31ed2412c21680f51f3509b625d8ef081970fcc7858601064a413c66880cd1e6e032a12cc8c9026626fa126c8d3047704cc4fe4235903a245a109c40b081234320a6c14d042629744fd42138426277c0c8814c843f422c84642138426087c195832f139e18f44b1421f829a087c4fb8b7913de16344fc421393e6053410f89f70426062c4b1421f843e27cc89889f8843f120c6e5421389fa0cbc1898b791de2223c4f7421187221e841c7420b8fda15940cd8f3707ea0e420d1c3170d6208740d19364831b029c8bb837b24c2175402a8634817702ec37881b68177063495f80ba831b06340d941f59392283c3268a2483c31bb40bf41d182520c3c0de411389163502088c12f032503de67d862119f903be077811101ee044c6284105820a2ada0e1ccb31b19070610987f1042104f6729861d1ca90416555864d14f902fe2769030809b013405f8a6f154502fe2ec85d714c901365018a6d0bba2ad200bc129038604f400b81bd0332068c18a87650ec601343b98791037202fc0e08292817f06640d183ff045e03ec06a80bf0209070e00b81bd0332068c18a813d0eca1d8c3b98791052a07061768fdc809b03ec00b819903460ffc11780d5017e013463d413d81f6005c0de819903460c541ff822f01aa02fc11a82ef05e64d2c3c887710526402c08281b9009a31e2082c46508c632047c18ca0802f005c04b80fb23ea09da00bc3ff045e03ec04b80d504ee02fc0828baf175604f40f4832d03261eec00b413d81f608bc1ff80d5017e04f40e28b211e92428c47f413d85ba0662082c1d1027a0b740c040178252087405f80170e5a1dbc082825903f206620becf610e2905ee7038b2b009e46c20a4c5a10d9104ce05f80a4825f20e40c581b6823b2c4c0a0411382220efc62f411181de03dc1ea83bd18a503de1ec83d7078103be36583c707b60f1475a40e59cda39fc2038c9e81c709b40c083350445032e873838f0fda3872063c18f11b1030672f82c51cb10296052895903160702052c99f03821bbc0e0899f014a264419780c1133a031c28889a109ba45ec0e08649041615444c940c1814a26440e0832f018e26845bc80c0818f25440e040c197f22652052c191038102664e381e510ee07d2046c4ed19a1006600c808d06120bf402a85d520a5024604b81b2802b061c0c6801521e206dc41281bd0256001414f825a805f06340de828901820634011802f030e0054095916706260264048828124ea20ac38d927304da09bc1a74091831a008c04c8313030e0304048813f02be254c136826f018e0d3c08a878f01b63bb40bd821e813320940bf812b04b600540a0801522ce06340c390f1037a175c0028df08123113c747407583020734123402f899a02644a98457013202440b68113223a078407782f90dba093200ac0c100ea0264266802f04fe00544a9816d2239005603a802f002a024429983b101c500be00a80a5018201d426680a10132005401780cb0a4e071c0728f45072604c4229881301df0be494b40e580ea044482c40e382223f7a03ac015005e063409980750a5202960659157057a3ab405240df875a10a2052c0cb0542107a03ac02f0196063400a80f722ae04ac2ef80750e0e029203ac02f0196063408a80e90266455c22a903109ba14cc0c381bd000a005407b80c102561a04763815f12a601d421185310baa30046e781c2802b00bc060801501870634099402f81960c84061849f02fa038c017841f050a17fc1f792611d5a09e42df402f8182032c09780e3005e05f407280c30642455c095837f06fa34a400f8c07024a037c8fd80ef17620522077c321246a17c4752889281bf0304065812f01ca038c1bf8321018634a48ab80e902fa0df4151849f0a6609e40c480df0ea216fc2fc938f209d038e06580c30642038c0778051253103be06080cb025e039406183211a52007c15180ef2115038e06080cb025e03a4061849f02fa06340c381bd000a039419083f30256107c20e85d5099e137427881c314ae3d9c00f92ff023a346c071860b1b4a0f2411d417d8182032c088812f822a05ac266888725fe05f42678f4f09863d12061c0c1026a04bc26680c302290a9618990e4838737c40e142a1a1161e9213cc27924590a7e8b3817f1a020502000c0010e461ef412e42898256096a142c0cb0bf2107a119c3e5008a0e4a01ec233007900160028a32825700140954281800a2cd213dc0050af502ee00280ba84ef00145414275800a44a2137c005169909b60028a3c84cf00145884263800a1e7a12ec0050891096e0028a1e84af00142594255800a12da128c0050971093e00289d68493001458b4247800a2cea11fc005169d08ee0028b82847300145294231800a284a116c00512d508a60028a3884470014522421f800a296210ac00516e5084e0028ac88423001459441f5800a2cb20f4c005163107960028b3683bb001456e41d5800a29ea0e8c00514e907160028a868387001455941c1800a266a0dec00513cd06ee00288728373001450541b7800a28720d9c00511ad06660028982831300145584185800a111a0c0c005160105fe0028a1a82f3001452d4173800a05cc0bc89cc82e7)))) (q (q (q (ReplayFast.packedGroup 6 0x34c11486cf0471034e07480790252038c06940e98dda44da071c13b02fd03868988c1f02e605fa064c075014201e434382af01320b5c09440999c22386c617827b1c1a3ce410781a71f6e05341e88e0a80eb055403c812b00ea2b2c13581872646038c13b85910d0e0d343c88823014a03840f2824903aa07040e680c91baa1bb404c40e1843a09ac0c3932301c601e413b834d0f1e164409580d302f2099c11f8171179a42ba069c34b226205fa03ac26b030e4c8c0718591025601e410a8247038a088c0c081dd03d201d40b882711baa068c0f04079945202441358a29037a28a4898818701a644b45a3801502fe0a0412d822d014a01e4050816f01af04fc553407982aa093c03c91e30331034e4d18a290caa1a1c04880d30dc644f417f82f70b4a109c070884281a728a404888870caa1a1c3558663204a210c1c680d08193113c7818ff302a6048a063cee9075e497c07380f881171a047454081891e122c2448d5080a7160451f40519a8a123c2468e34800301442b4807d0b16418c5c7800101163ce40408115018e0e540648053033903260458fb70ad201440638395010222a4104815b031e07bc38881b6818f014483180010ad2162c5c78081022a01f40649389202102060458f3900020204028906302a2162c03e82090ad2207c1ca80b3085a13542e7802704fa0fec00f80c703de0b24455823d0391031e13e856900a20e5443d8929173e072440e82c7047902ce31780b711b1022e2b4805120c60544000808b103e22a42c58b8f016604545d982430746418c2c58b8f022a061c1ca81db01ae4582059c05120c60544000808b103e0824059824301a502ce00092f3010206cc2b480511f8a418c000808b103e0e542c5807d003e114c26d85cf004e0d1479f82691f6e0bec309408b80a20824040862f016e0086063817e800300042b4805120c60204010825f0116424c83d858b0166009a05bc61b057a04f2059c80b01d2116405f81b280430004045909300a2418c2b4858b171e1054843938910150006028906302a20e8c045856900a2082483188a902a2020484980b30002162c5c7807d210e00840708121003d008602890630ad2082445481510102022c8498001210e3ce403e80b700420bc41b540b794c606ca000c3ff076607c42c58b8f09da0002059c08b21260ffc040805120c605441d988a903e215a42c58b8f041202cc092829f017e000620a862f02fe186c00082a281670144831808b1e7202c416081ef2126020403e82090342007c05780b31b5202dc7db8337053a1aac07690510baa43ec48089110dbe24b2096c49b176103b627681b6816f02bc11e905109da03840d9408b80a2418c05b82a100a2418c2b4858b171e05bc0289063016e020403e82090306022c843844f08da114c0b282cb0d56236a045c05100fa022c0748f38816f020427581b301d2014404084eb036601f479c808b80a6297a040c05120c615a42c58b8f01f6022c07e8081072a02dc0769033210d02de05b807d00a202042b4839520c6162c5c780fb011603f40968f3900a62e44228846f004e05bc8e082411b5104b6831886701da05bc098880a81db060c84384eb0176064a05bc0810ad201441ca90630b162e3c04580fd1f6e458404b8fc5016e06fc09c886708f502de05881ef0dc502c613082c71e710206028906301623edc04b80bf00a2418c2b4858b171e4e242b4805120c6162c5c7808b01fa01f400f80ed0ad20144831858b171e054404580fd00fa007c0598de101623edc04b8fc50a220a0c1bd83ff115202dc07d83b303e20824096816705360a5c1308f39055e4d6c8fe8c0505be1df43c0877f0f7a3fa43fd82a70cf20204151cc35054630e2153c1850b3238e46b3848d1d9904b626a8283016e05bc24d836b02ca205c29c82af152e0b7c975877d0efe18643de87fb030a166471d40b180a2418c2b4858b171e022c07e8209025a02cc0588de11d5a0904322830b04c20bc479c412da0c6162c5c7807d003e04b4058cdbf017e2ec40bf82bd0c3619e40818c38811703ec02890630b1601f42b4808b015e007c0588417234e421c096c459102102c607d8fc0811703ec028906302a20ecc45481f10ad2162c5c7820901160ab4153812d01620e52153c08b01f6014483181510ad2162c5c782a706f602c60b7939f016211ca153c05120c60544660808b1a8e017c2b4858b171e30d4454880104120ab41d981f12126404415385990ff61ff43e88fe904aa4104241848d19ee444472142a780a2418c2b4858b171e022c1558209057a0ab2096c12d02020a9a15ec61b0c3e188472d42ad998a30e40808e3a85572ecc8b08aa4811722a402890630ad2162c5c7815110020ecc0f88209011630d461c812d072a117412887d30ffa1664151c61f187904b61ff8419054630ea045c8a900a2418c2b4858b171e054440083b303e2022c660805702ce33dc82087250fa2094412a845d08c6120c8498e41082e104c40b408b9152014483185690b162e3c0a88801076607c41048101198a059c657802d054e0e5422e82510f9e1f543e987330e521ff40458599000e18840968da7198d0a9e1ff8419198e0a8e31085990ff21ef40c242a188de421a14fc125210d034606883ef02990a5621a814c850b384c1428e0e8527102445f4289880a) (ReplayFast.packedGroup 6 0x1e0308c21000e34b46c1802d043200ac15782b11ae63c9c0cd402b80c230846c1802d1b1a08146c5811d000e34b402c802b009200b46c68d8300c230846c5811d040a3fa43fe81a303863622015c0611842360c0168d8d040a362c08e80071a5a0164001802b006231e46c280471b12015c076845d154a363c31081a30fea1fec3fe87370efe3fa40a382e105be45bc1878101249d015e02c811d008e121c10287cd0faa1cdc3948783028e45bc17082df02024c6a023c73f03b900b66c180611842001c69680591b1600b46ca8c7f04f60ad46c3823f03ba0f7c3e687d51b0a36243cc87370e5200c4047854f02963e446b98cdb022e040c080807d18f232d40238302805b360c0308c211b1600b40f881f91ae6015c0a8814d1b0e361454d900680af01846108d83005a07e46b981f10b02362c0038bc718e6015c1ef8f271e3e36146c482c9006209446c985590c762c9c0b18fef08ba01741ff840718f22eb40b7402d80c230840cd80071a5a00b411f8061184201646c583df1b0a00c412880491b261c942ac86a30fa20a6c0c4402d847e01842b585b300c230840038d2d00b2362c0168d8707be361401882510092364c39287d1038a0a6c22e824280af362c0308c21000e34b402c8d8709160972003c0611842066c6c58061184206fc6c2814d1b1200c40038c79080e040c02b81e11f21015e12081f100c2308402b8cb5030a36342c1805b1ae646945e3807b22d2097c6d4830d037e36146c4800718f2040c20386b3030606cc7aa81b311ce057c0c888d5249e24aa003c24103e2362c0308c21037e36140a681851b1a362403d8031048e028c0e287cf0f9a3ca439988052002076c0ea8d930a2a144c2a68d8f000e03ec080843d196a060c7e582530c2a3642003c58300f6018461080311b1605345e38f91000e015c02d8cb51ae602c454c91a522d2336c08782c104be40bc0d9830b050606443668245064d028e0518d8a848f362c0308c21037e3614123814c8483362c0308c21037e36140a68241048f1c943e880a3038909066c58061184206fc6c2814d00f636241208c79006245bc07d8101196a060c54c8fcb1b22336c1298461038a1f3c3e68f29100a40f40ea85150a2610f430a4241829a101c081916f03c31c8c3de81e0837f06146c68061184206fc11fc0611842362c0ad8d88837f0f7c0cdc02d1b0d06160308c211d2e06140cd87fc830b06fc11f80611842362c08e818506f6163c5e385970a8e15146c98d8f07da04b42088415102d08fe030858f0ae615bc6b98d9504323d320cdc7bf030a0ffc0308c211b1604742c7819a830b01842c7818501a106fe2c7806101a106160308c211b1604740c28d890aca163c6c18205037e070c0d141bf80c230841028d8b023a36243fd87fd0fa23fa4076916f08ba040c1ca804b18f106160308c211b1604742c78d930a8e06146c3807b1b06086410281bf1ae6077c16586ab130d06fe0308c211b1604742b9827d0b2d0616030802d184101860d3806107c2361c1f28d8d0ae200dc0c28d8a8147118413b40619b0a00dc0d38d8b00c2361c051818584d200dc0df81a681473614030823f1b0d01860d383e31b1a362c0b6826319b500de24180a3006d01760e28f1d03a900de24180611b12069c02e8d8707c60f846c68d851b22070c2a4856d006e07a463c87f9015e1ef40c283ff039d017602e8d8a834f362c0d38d87026236220d3cd891b162f1c03c80f91b0a28ec6c6419b9b12070c0c2405d891605ac696402d9b1605446c58255005a07c4123826a805b362c0168d2d091609aa016c16700ba362c66d802d00921c943e881a70336364c23181c4834f017466d802d00921c7c7cf81a71b15066e12a807f10fe09246c2819b072e03bc351871f0f32090497d848304d5090615782cb04810a6e31d86a3038a117452e866e834f34b424581a6852f380c251427d8ffa3fa4212827782ce336a135c05d04ba362a134c7ad0fa20772133c57104c3077465681c084bb07743e68f9f034d090e31d82431e5d09566c5827b1b29094622f90011e3a0712124c39700fe0db41f44247891634b47a6883484870a0433a42419fae35ca11fc5771b2108f67718ed50c3e3b9a11cd2cf10e108ce32491b1020908a60bb8175122d088e0228210842b2de44c44213808a0e3c107c4eb11f908266478c750916322a0f7ce251c62048472341ed9c4604f470f41e98766164a0f2c3b30b2907861d9825c83bb0ecc12a41db87660dda0eac3b306e507261d98374838b0ecc12841c187660e7a0dfc3b30731069e1d9839a83470ecc2cc4185876606120a6c3d1029906761e7814c830310dc0a64179888605320b9c3cd029905961e5814c82b70f5c0a64153895a05320a8c3c5029904f61e1814c82770efc0a64131877a0532092c3bb0299048e1dc814c82430edc0a6411f876a053208ec3db029904561ec814c81f30f540a640878666021a076c3db04a103a6009811e81c7156c11940e186e20a02069c28314c1032619586c6813334641098c6e80f30f240a6400594520012017c11d04b5001609781ed225a01e4017800480eb139c0dc4005a26209ac002818103ba061c111807903d204ac10a80750d0e05fc09d80a124e60262002c12b000a0324939823e800b029403a8155030e001403c80c901c2)) (q (ReplayFast.packedGroup 6 0x236a017c02f140a0cbc189881f014a036c1368a48805f2034052401782be01047b88b470012057c017868f094a135c037804108ee005c6ae86f90116120434e8c1f1eaa031c06c8f2b18c5036635580d1040e1aac822824a818f057c02084770046057c004802f002e357437c804108ee3d54304868f1c12307c087809d02da010c13f80c701ae1a9c06c806301ce36240a785c101320a2c56340e7852a02c446c40d98c1223444ca80b1029d031e9c28b63132900be020802f013a057c34d8cc91ed21642017c04100120644087815f018e2fe42888477005d031e020815f018e039a059c0fd0165031e004815f018e143c0208011183e043c06c8019206205f401140c7821e04bc0af84d508aa03c406c862924ba10b406383ad004e156c01140f18082057c073c47701a101060af8041075e4972020cb470222010400486e91c05010608884cf183e1354020810f02be039c81384810d1e05bc5a186ab01e20322073c11108ae007c0048e0308aa135460f810f025e057c08a80d906d210b454680e7252a008a08acc1f0222133c26a804108ae007c004815f022a2204062935903ea1834157816f023b018472b8cff0106386208acc1f071e0322088c15f070204540888177022f05d400f41158012057c252868f183e2d1c08a851109de18340fa8ee11dbe03e476941158012043c0c88bf90a22307c1c7802f02da05840af838101522d1c27784d1094a1a5434784a3075a04bc0768021151a228c5dc81151c8a01e471541158c1a3aac76f8cab1a4a236c232823a805f00bc06841118012057c25284a30702307c2879031201e0e3c1fd801f02c205b4011410f831e0022064c0d7019103662e2802101da03642de410188c63d5a073c62901ce052207dce7901c6399a076c5c500423c52072c0d10416025e04b80e5181a04745d040e582b603e45d24097812e2e8a06bc0d700f2067471d40d79c4203e471240c99c46391c0b28e38810318bc50140518102014205dc4ed20a102c60bc8181140500862d985590ab600842d885ad0aae00240588a21017602345028a0f1b82175c51240bb96563a7423e816d16aa02ea061c06917fd02ee05d8e99188e054474840bb817605340928eb28177313c0908c58811f023c71740b18dd232ea010c0b10b5a16cc05d8a030302008205dc5570ab616b4058808d02fd02c600485b3052a05e40c788d10ab6155c04640979816045460840919e4e2264251407585b6276a031c0e5052609e201ac311014900be0178f61005900be2758110805b00b47558ecb02e63182016c02d1d42056c626402d80f2053462e402b9a96351c07c8d48804700b47118e3902e630da00bc68f1d8d00560158e508013005c00480150149005e00b824f16ce06da00bc01702aa0d1405d81bd0366025c0948009014a3da433d82bb03963c5a00bc0bb005e008c0cc8017032500be05d81bd0366025c0948eb10f1e1dd406d80dd045a0d1c5da813f0fbe19ec3714023817606f40d980970252008c1168af1018608c2011c009014a008c38681b6804702ec0de81b3012e04a47588791104606dc0bf80bb037a0b5c1958009014a0e1412d802f151e08ac0dc4017817606f40d9809703a221e41984009817600d41278009025202440c3822d0502096c0de802302fe005c0db4023806a093c88281b6802f035c548400980c605fc1418035049e02ec0de831100460554481823123e608b403a81b30012493c00b80db103e0502011c0bb037a00d41278311004606cc064822d003a02c2064c035049e018c0bf931d036d008e14180bb037a008c061c005036d018e0db80c300c606ca061c00500eb0a0c0614063806a093c03a861901764994031407581763d6a01ac0bb037a00d412d828102523ac43c7877500ea03248f587de819300d405d825b0256064c09f8faf00eb00d405d825b037a0a040948eb10f1e0b5c1888155043a01d45ed90ae80eb02ec0de812905ae2f7a01ac1b7000a01d41168275006a05fc35880bb037a08c437680c9025209c416b90dd158619ec5db8154819300d40bf86ed00ea08b4118814509fa0d840dc91150e8a1c5c06480cf8b6a18ca064c44d02a6483424a4075836e00d45fd817e806b02ec0de803505ae04a404880bb037a00d416b812905b606641958187045a032403a8a488193028406b9160806b176405d81bd0d6e1ac4195831103763f74152878f0f2213048b384e70eda1d8c41186b9006a03240aa834b043a229c3c281430aa609cc30786110ca1032605d81bd06563f743c78eed0c3232c41189115248a08b201ac0bb037a06ec0e580cf02aa00d410d834504c900d60dd80bb037a033c0aa85d906563f743ca8719269a0c443c888230d721d8c3c782a522ce130426e84bd0d6e1ac498980c90f0a08dc05c803504e6154c07682e90c3202ec2e48f69163a3e5c29b870681db4d343ed86230e1207dc77c40cf8bb20cac7ee87950e324d34188879110461ae43b182a5098212f43c786b10da20d2c10e88a7039a00d43c2855304e606b43a687090c1e1732058d2730461028e06d924e811f30dc0928e2280fb05440908c3080f707bc0f68123033a38ba02dc5cb0fdd016620c862901a1015e7ef8b77085501261138221019d00c63af87d4805b00b40ad8079186100b661a814d1c4100ae620815b1c89) (ReplayFast.packedGroup 6 0x326c07880291996006403180771cd100a6087801b00fa021401e809302d6355400b8f271bae120c09f816d1a0600a415c8e7317ea12640958e74805301944a48d99032a046403880a9007e326c014901b0e721cf4385875d015a332c94a8253013a39ba049c03d021e006c038807d010a02a401f8029002e3c9c4a4816d02d604fc2418099012635dc6988c7d032e019408c82b102961ce439e870b0eba02b465b929504a636bc04ec57903b1024e087814102da05ac03e8105010a005c00d89491e4e00f404c80050126118c4c3820103e6379c6f485832041026666a8cdf19d207cc158897681272d9455582db169500f6049808500f2043c00d807100fa02a401f80171e4e25240b6810502d603c400c8d89007a335c67680990562026e0f98a80807b01e4230828b0136321c01e8df6813707cc4bf4093810a01e4087801b00e201f4054803f02da0414078801900c645d468340858746006a03bc0ff11a1015606a8259138e324c646861d1929006e00d816b0f66128a00dc16b0946133c253807d003606940a381108037006c07c80548037006c09880791d29006e03b8e9a8027004c00d80a880fb01f4092809300320274042815108ae007c057881e80fb05b4053809d0346041404d807d000a281204dc0050117043c46d4085816a045c818407d814e0ffc5c681f1030201f41068d891c4209bc042822f073a1d4c3e88e390906095a042c0a701420ffc0c080d50266323203ec0a707fe2e340c0807d1c42029c0c0819d1c7101f605383ff171a060406b8ec480ef048475a4055811604f40ce8e90805b00b49808077005a00340b78055094e12840b584550cde0aa4042908b00f90216811929a80ab05bc443858101da16fc89180a702ba01541f44077805a003400c819b028e04440d684d1094212a4476870f0ba5015624e84a90552424c05a8cbe805b003409a8019021e05b40b384a3037e129c26784d509ae16040a381d107d2156c07988a1072a16948bc8c1b1bc100360c18147089e0034016816d02ce04dc7f990cb0b0e015404d80e501a205ec3d481690a310156042802d801a113c00c816303721594016838300aa422482d90cb01e6254a02ac44f005a0e8c07e402d889e06e4006810f0292006404d81c3037a03f404b804b210e02ca00cc02d000a01dc02a8019089e4b9c768816301362ec40b68096803305bc03b8125021e03242ab85610bfe034400c8f9701ce03d47d280170c95032603b80c907e6006422a80df1d590326016860500ee0fd409f810f003235c494d80f5036d02d609281771e1901de0648005005a050408785d500aa04b405a92bd033202c40688b5f00ee05cc5b2419981363114010412d80aa02d4002802d027e043c1d187b302723ba43d484a30aae04b4303816b064a49648498aa51a223f62064c16f019105ce2e08862819303241978005005a28145128b79144104e61d187b301f904b669785570042180c2e7929a81fb128c0b580ee81370084076809a819304fc002896e80330fcc092810f0f52006426d40b58292113c0b180851ea50156002802d0abe015405a8149089e060c3d486c10c1242a43019039064204e429d83071f5902d66d088690252044202ac55f000a00b4092815507e61b0400693911e5e19bc22a8f951fce21040108096805b00b40b68055020a05ac0cd80fd019218a40cc81bf0952116c1f182a9025a05cc4e480b500c104b631481bf07c6155c00285c2816b4d4c05a8e0b00f23842064c05501ce0322082c44f0371032602a80c881fb00b40b5869717790156016816b02da066c2ea80450ac2053c08881430c52015407e8aa5072a439c7d485f90822029c25385e503d61e6c2c482a90b3604146e88e191a9e0ac408e40fda19630b47f9402d821e00b40f68017202607bc0778097025a052422781e11762024478d8713210e03f4461412da57a439c096847683df18a40c18155161107b601691fd0c520f7c9c7811083c3085c0008218805b034431492590059075610a897c8207325c7208103187d074601080ed0f2507360e6813100f2387a0e6ce2d02423882091c0d71c8d047e7178e39023e388a045c08b1d323a4c09d8ea28117022c75981231d89022e08f81651d7100260458008805f00bc00440bb81760022046c08d0011070e1118008837f0a5c00441bd841e00220ddc213001106e665c8008836f08e400441b3846600220d6ce030011068e108800883371bf4004417b82f600220ccce09001102fe05f80088113022400441938df200220c8c86d0011063e89280088317319400441899b9600220c3d1190011061641b800883072f44004417f9aba00220b9cd81001105be52e800882c746c4004415b97d200220aacbf90011054683b8008829f3f14004414d8fd200220a4c4eb0011051e3798008828b1ba400441438e0200220a0c191001104fe0c58008825f1bbc004412b8a1e0022094c4ef001104962768008822b3d642cb40e787460f9a058c0b101ce2342088c511001103c67aa8008811f187c73040218b8a00842de407d811e03c403e8e1e81b3001c06c867681e3023c03e814d186503660f981ff184d031e003859b18ee031c06c80791c2207cc6e640d997d6383a063ce0b03e6372205ace0f051a3902045c0b5015e3cd2020c457094500be377802f031e))) (q (q (ReplayFast.packedGroup 6 0x291c59e81571605013e09f8349021e07c4027876b1406015c0b5816d00b6166c34580432126035c1f3805f0b0e0444268812900c6063c5dc8a6680c71a7c9cc919d0c8622dc0e3405f8d5a0acc5a8405ba5123c9c2c4805080af03bc79381fc809f06b4005818301220444068859b024a424a025ce45011e3962022c92502f22d4201ec97912ae0cbc0ea403980222612010c583004100460088143019e00f2008c011004b05bc5124011828227ac189804b009e13f40a3818302de061c0c28045002228144da8c69004a1d0c3b1887d014a0644370803900ea067c17f9399130e40a44e4404f827e25ba025c0110282011e087876a808b043c023803d0b72029c06881e10089011e0cd88dd028e012c023804f09fa45f406d815a809f04fc460404b827e011c1898eed0f1e012c46f818711c223a441d8b6711c5012e0a380470306044427e8eed0f1e1d1438b8313030e064401c938f0cf60e5c025844d01d6125a025c8eb121a20ec48f404782822332022c03d014e0faa020c24b1e1e4caa01ec011031100b67e080568047043401f8c66802300448988023005a0494005800d007a01040258413018a0da440180ef075e007a020c02d0032054201ec023005a049400c904f021e4b5c40f402d80460044016817c804700440058022805b44c40064011a566002c92c81390b5616d400685b90016043c0cd83df072a424c01680110096013c23b860d02be077c06c81b30206230a01cc1470db5006e00d8031824a062a00dcb8d0292062a00bc12302ca388a009ced71d560594765400f839a047a005c10f02da05ac03e80030052432c25384a30082135c22a80130016005c01e89170032006c0078db31bda167c68988f525160b2401c82af204e089c1ac93411d79003e03e800302d6043c01490cb007a010448b80190036005c00580130946115426b80e3094e05b4241803111ea4a2c16482af204e089c9a082a9001e33840808db4801f011468a8ec10516003a022c0830402345c1468a7c806337bc6758d791ed63d740ee401b9f06424c06280ba802f000c087807d005201140b68031090605ac001810f00fa00a486580e30026005c00c801b1bfe34ec6fe8df30a8a019c2b8862103821ebc3fe81e88037006c6fa8d3d008e15dc702404784d21ad200dc57103ba1f343e98f9f0ffa07040338d391a7e18842a281e8802f05ac087807d000600a4253869b11e9003e2318b308017004c001816b021e01f401490cb01c605b42418017001e37746848d571cee3a1447a811900ce15c4157800a801f05ac087807d000600a40208017122e02ac00984a309ae432c07184a706da05b4241801b01f6377c6858d59117623d408c80671b3e0abc80d81950072003a00dc16b021e01f400180290082005c48b80130946115426b84a7219605b400d8dd91a0a22ec47a928b0592366c813822726820aa473d846305222cc200dc16b002e120c6a0806704cd005e009800302d6043c03e80292196038c00b88f51bba376409e8dde8027006c2bf80690026120c130803d8006043c03e8029008a05b4018401b8006043c03e8029008a05b400d8031838647247ef401b8036004c001816b021e01f401490cb01c605b42418019006235846b1857303f6151408a81dc8063432c071848300ca0ac40188d150232011a018cb570062077200dc10f00fa000c0148e0c8027043c03e8003005205ac0b68013003639da014c04500e20f84054401b808a120c00d80a900da01c407187ed1abe344c75c88091d79006e1f0859f1abe1d6c6894013800605ac241839700d215fc86580e30026355c6b581fb0036070400c8d650f5e35b43fe85450c42079200dcd6b02763592009c00302d60e5c86580e30afe01a40b684831c220e8415881cb0f5a1ec439d875f0296075c08c806a80070064001801b00fa05ac0878db1011a497400b80131292073c5b180291be639f42ce809b1b1100a60b5807d0036000c00c8db1011a043c92e89490026073c7258c8f034e392406381aa800705b40b5807d11ea058400b8917055e00a400d80031a4235bc01d8119090600647648ed90a9a10140e4879d0e6e052c02f8067199e3aec00483e30079000e0b5807d11ea005c1d18002807b02bc5b180b70101000e0b5807d11ea05b40b08017122e08a41578029003604140878483094e128c813867b251616241648695089635240018e771a12019c2bb811900173fac0e04003844e02ac00180671c5d000e157803d1a2615dc0e087ab0f5a3ca43a7873b0296002c001811b00c6338c2aa907503b60ffc27280771a4611ac7f787c10abe18e402d8d1e80ef338c324828d055206bc11780d504b231c2031d06107cd00f601d811902961ce439d87330e161eb42d3851f032a07046d982071d7900a600d807d02d605b42418e6b1ab6343c08c803d005223d400b80631d26019c753814b0aee1cec3d681c080c705ac03e802911ea0e8c00b402982d601f400d8e6b007a05b46878d5b023204fc08784831bca01940a5873d0e761d743d6810900c600a422d83e3252a36ac12981f303a5018e24180c31d2500f66ad82af056223d46f240298036333403e810f005200fc01e8071074602a201ec16b03cd00a600d810f19423a6407f8019083e2d8c468401b80fa043c00d8071010a02a401f803d0126) (ReplayFast.packedGroup 6 0x41c0094005801a005c087801b0692064c002818f0ed600440098a23001626ca00dc01112d9005e0088a20801b05044f5819313d6003401889e0801b004c00689ec8027050408788cd027e004408788d900262344460832f16f205bc46e400980121b540134013824a062c045400f8146207a004c175001100360a6810f16ce273435b80050a5604bc00689bb062e00444f4843d0bae13a43589115010e1d0c3a388230e321afc3248b1d134e1abc2c786a90c4a19ec05e400d802227a42eb84e9029a27ac006818f002d0036087801113d2053400d89a7001a05c421e84e90d6e04bc0028b670a56004c27e800f0f8a2abc3a1807f003a06c493689e3089a3a1c20181590ad6054a00ec07f12f236f4305401b831e27aa00bc9e9087a1cac4d3400d821e27a421e85d70d6e0ffc00640138e960534007c10f087a175c30c86b707fe44548bf89cd134e078c006c0d50c1204cc652400b86260072004c459017d000e0878009002a354c005807b0022000c0b681ad002606e462a82d50d5a054c246823d172d002e00480150016000c82f400b821e002400a80110006315444881550161002600a816d035a05540dd4001801607c48258011201200240008dce801700040f8802d0b3607c4016808d2096055400085830c5230041f180d8800307c482581250002002c804817f200d002e0f880010016412c7938f1f067a04940468f450aae00cc05f811100b2014c95d80190352064c3538a8d056e0334143400b80be412a000c1f10002001c1014009821e00a2000d04b000200b2003c10f0282003400480a70452001c01b802902d6002c3b58051001e391c708868b040222ec030400f82d605b400480a7021e0034003803700520504005876b19a60254007801b055e008c00b80608047020c08988fa803700240538141021e002c3b58007001a00dc014816b012a016c2cd8017a00a412c84988ab07f610a2007c009014e043c0068007006e00a40a0816b001600ac3b54009801e003408780110016002400d8023026203e400b8e308047003c006800900360044087800b1c8e04ec717801785aa20b40b582b305a60112004c0d7002d001e09f800f021e00440048007013e00fc07880b0801300444c2810f0052003400780091c8e187c7254009801a003c0b58141021e002c3b5802b0c3e38cc2458d4c800f00340048037000d0026006810f015201c403d4007801a05b40038e111c16384c67885490fba3ca43fb828503ca15b470b4007801a0f9c1d280950452002c0b68009000e008c23e803900763c9c020803d02de018a01ec12f0d5d00ee011800d0076407c2b180b6807705ac0b685e921d24c9c05b402380160504837856705320a74103909b008218ec2f88301197a038401e8038800f00341f383a5001605ac0088049009e008c003863b1afa1a7c0258042800f001c0b6803a80470024087802302da05ac02785e91b5a0abc0048049000e00340088c6d2086047402686a10326060c01c913b01810136087816d002205bc854824b00aa0134069404f80120124003800d07ce05ac0b68f271e3e0abc161804f18da457c48b8127035a410c08e86a1130d013e08781cf0fe603a2024c00d07ce01047938f1f067a06a4546404182d60122004c00900c200b604688b101e100260b68095005a049442d801f0012207a016c16b005a0104024c2d3056625da020c1a102da0554020808c805b0684092800d07ce08a4005816b021e05b47938f1f0222023407883f3067a012401680418f3600ee9a982a912e900b603781a91bf24a4a007c00d02da003c02b402b9c62122c6a5400f801e043c0a083e102d6002c0da876a801f0504087800b0ed6003471c8e3b027a38b416a816b1c861234015400d821e0504033802d001a003a016c48320be00b40b581b4805b0f94241905f009e01940b5806907ca013c0328461013e0254053848320be05b40088051007604fc66c85af0aae467423e802d123602d411a402d821e00b47ec82090082093201dc069007611840da8051021e0044029815500ba00b4203820880d3387c2458d42801b043c0a0801107ca038c2ad801b001a3c54010876b02d60142032c10f028200445f3806507ca038c2ad8a3b0036003478a876b02d6123a032c10f02820194033c00b0ed5019600783e3013e029c7118e11021e0044033802d191e101c0324067801e0f8c0538e231c2200441ff806582d63524028811919b20de4726400f801e017e005905e809f05b467c816d19e6043c0a0807907c605b4005876b02d6334a01bc01103e203441f38229012a027c0b68057006e013c6788cf319f607ec100800719ce162c80f8563011a33f407b8288806f0504087800b0ed600440f88e111c46391c34582010b1600dc80f8563011a392420286211405013e068816d009e07c4068809502da015c1f3809f0452017c712803b08c201740e28405080e1f3c7298c911e5222c40ed8555000d017e0f8816d0022098c0fd82011b9236147938f1f0b16407c103856308fa38a40468e2708c60a3c31089c7172e03840f1885480af38e47108e3b04c633da027ce0b1c26098c678404380721abc2cd868b008641bc2b38665009e015c0aa807280af0f9c06b404f835a166c02181410d5e41bc97f8665021e002c3b5813f1292245c0748155009e)) (q (ReplayFast.packedGroup 3 0xe9c214400f802a00340aa8003028a4132005c015001a0494001800b061a0c3c8268035139218040658ca9011a0c1c10f400b800a004c00a83f3000e00340928003146a1e54397800f209e02e4005801701b6006c03f8fdf0022025c26d80f51369003e1a48019001e011a00ac003140a0034003832f000a2de40018024800f25bc001c12f002a000c00e8021000e0fba010c0150112000a00ec003022200742d78477029d00760888125030611dc6ba86ae802b00140b58021003a03040448014803b060c552801c804305ac00a808907dd00460088020802705e4009401da43e004a00dc0dd0025005e08580128017) (q (ReplayFast.packedGroup 1 0x4001898702de289401780090baa1f640c68a0e8013000c00a8007001a00140aa816f144a00bc00583f3024a0234827822506fa0dfc0628009003e) (ReplayFast.packedGroup 0 0x9f8007001a00140078a350f22208c00a800b02aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29895 : (runProg 6 (evenMask 217) (s29895,get4 s29895 0) p29895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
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
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h78 h80 h88 h92 h103 h104 h108 h119 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s29895 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3806,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1004,(R (R Z5160 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1927,(R Z6542 u108 108),Z1927,Z1927⟩,⟨Z2780,(R Z7616 u108 108),Z2780,Z2780⟩⟩,⟨⟨Z147,(R (R (R Z4179 u14 14) u60 60) u78 78),Z147,Z147⟩,⟨Z1304,Z5354,Z1304,Z1304⟩,⟨(R Z2188 u108 108),(R Z6952 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3028,(R (R Z7709 u92 92) u104 104),Z3028,Z3028⟩⟩,⟨⟨Z360,(R Z4810 u60 60),Z360,Z360⟩,⟨(R u93 Z1490 93),Z5537,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2446,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2446,Z2446⟩,Z3307⟩,⟨⟨(R Z748 u16 16),(R (R Z5082 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1752,Z5768,Z1752,Z1752⟩,⟨(R u113 Z2603 113),(R Z7500 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z5187 u14 14) u60 60) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1974 u104 104),(R (R Z6794 u24 24) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2852,(R (R (R Z7644 u24 24) u88 88) u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z184 76),Z4382,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1353,(R Z5387 u60 60),Z1353,Z1353⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6994 u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3079,(R (R Z7747 u64 64) u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z441 65),Z4843,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1531 93),Z5610,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2499 49),(R (R Z7274 u108 108) u119 119),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3352⟩,⟨⟨Z883,(R (R Z5100 u14 14) u78 78),Z883,Z883⟩,⟨(R Z1791 u39 39),(R Z5998 u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2661,(R Z7517 u92 92),Z2661,Z2661⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4011,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1139,Z5258,Z1139,Z1139⟩,⟨Z2048,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2048,Z2048⟩,⟨(R u113 Z2933 113),(R (R (R Z7664 u24 24) u88 88) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z276,(R (R Z4751 u14 14) u78 78),Z276,Z276⟩,⟨Z1400,Z5426,Z1400,Z1400⟩,⟨(R u45 Z2301 45),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3195,Z7784,Z3195,Z3195⟩⟩,⟨⟨Z524,Z4874,Z524,Z524⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5661,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2521 113),(R (R (R Z7332 u24 24) u88 88) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3460⟩,⟨⟨Z930,(R (R Z5120 u14 14) u78 78),Z930,Z930⟩,⟨Z1825,(R Z6250 u92 92),Z1825,Z1825⟩,⟨Z2677,Z7558,Z2677,Z2677⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4147 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1191,(R Z5310 u60 60),Z1191,Z1191⟩,⟨Z2151,(R (R Z6868 u64 64) u108 108),Z2151,Z2151⟩,⟨Z2985,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u119 119),Z2985,Z2985⟩⟩,⟨⟨(R u103 Z330 103),Z4770,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5461 u60 60),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u45 Z2331 45),Z7206,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127),(R Z7841 u64 64),(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127),(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127)⟩⟩,⟨⟨Z554,(R (R Z5062 u14 14) u78 78),Z554,Z554⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5723,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z7364,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3527⟩,⟨⟨Z971,(R (R Z5139 u14 14) u78 78),Z971,Z971⟩,⟨Z1848,(R (R Z6454 u24 24) u88 88),Z1848,Z1848⟩,⟨Z2759,(R (R Z7587 u64 64) u92 92),Z2759,Z2759⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1019,(R (R Z5172 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1940,Z6578,Z1940,Z1940⟩,⟨Z2784,(R Z7631 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z164,Z4198,Z164,Z164⟩,⟨Z1316,Z5369,Z1316,Z1316⟩,⟨Z2197,(R (R (R Z6971 u24 24) u88 88) u92 92),Z2197,Z2197⟩,⟨(R u127 Z3032 127),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4815,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1496 93),Z5555,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7241 u92 92) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3318⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5086 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1757,(R Z5786 u60 60),Z1757,Z1757⟩,⟨(R u113 Z2616 113),(R (R (R Z7504 u24 24) u88 88) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3595⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨(R u93 Z1083 93),(R Z5205 u60 60),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),(R Z6810 u104 104),(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119)⟩,⟨Z2877,(R (R Z7649 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨Z190,Z4442,Z190,Z190⟩,⟨(R Z1357 u92 92),Z5399,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2241 u111 111),(R Z7017 u108 108),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z7752 u108 108),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z459,Z4849,Z459,Z459⟩,⟨Z1553,Z5620,Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R Z7291 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3359⟩,⟨⟨Z901,(R (R Z5105 u14 14) u78 78),Z901,Z901⟩,⟨Z1799,(R Z6027 u64 64),Z1799,Z1799⟩,⟨Z2665,Z7522,Z2665,Z2665⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1143 u88 88),(R Z5265 u60 60),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2052 u39 39),(R Z6841 u108 108),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2946,(R (R (R Z7668 u24 24) u88 88) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z286,(R (R Z4755 u14 14) u78 78),Z286,Z286⟩,⟨Z1404,Z5438,Z1404,Z1404⟩,⟨(R u45 Z2306 45),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3199,(R (R (R Z7799 u104 104) u108 108) u119 119),Z3199,Z3199⟩⟩,⟨⟨(R Z535 u12 12),(R Z4891 u60 60),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1606,Z5675,Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R (R (R Z7336 u24 24) u88 88) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3465⟩,⟨⟨Z934,(R (R (R Z5124 u14 14) u60 60) u78 78),Z934,Z934⟩,⟨Z1829,(R Z6398 u64 64),Z1829,Z1829⟩,⟨Z2681,(R (R Z7568 u24 24) u88 88),Z2681,Z2681⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4156 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1198 u88 88) u119 119),Z5321,(R (R Z1198 u88 88) u119 119),(R (R Z1198 u88 88) u119 119)⟩,⟨Z2158,(R (R Z6889 u24 24) u88 88),Z2158,Z2158⟩,⟨Z2990,(R (R Z7689 u92 92) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u103 Z336 103),(R Z4781 u60 60),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1471 29),Z5488,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2337 45),Z7217,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u76 Z593 76),(R (R Z5067 u14 14) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5739,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3533⟩,⟨⟨Z984,(R (R Z5144 u14 14) u78 78),Z984,Z984⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6470 u24 24) u88 88),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2768,Z7594,Z2768,Z2768⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5176 u14 14) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1956,(R Z6630 u108 108),Z1956,Z1956⟩,⟨Z2794,(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),Z2794,Z2794⟩⟩,⟨⟨(R u76 Z172 76),Z4262,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1327,Z5376,Z1327,Z1327⟩,⟨Z2210,(R (R Z6976 u24 24) u88 88),Z2210,Z2210⟩,⟨(R u127 Z3037 127),(R Z7733 u104 104),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4823 u60 60),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1502 29),Z5579,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u111 111),(R Z7256 u64 64),(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R (R Z2482 u104 104) u108 108) u111 111)⟩,Z3324⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5091 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1761,(R Z5811 u60 60),Z1761,Z1761⟩,⟨Z2647,(R (R (R Z7508 u24 24) u88 88) u119 119),Z2647,Z2647⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3979 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1101,Z5220,Z1101,Z1101⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R Z6819 u24 24) u88 88),(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u119 119),(R (R Z7654 u24 24) u88 88),(R (R (R Z2890 u88 88) u104 104) u119 119),(R (R (R Z2890 u88 88) u104 104) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),Z4490,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1368,(R Z5409 u60 60),Z1368,Z1368⟩,⟨Z2253,Z7054,Z2253,Z2253⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7767 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z489 76),Z4859,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1564 29),(R Z5635 u60 60),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z7310,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3399⟩,⟨⟨Z920,(R (R Z5110 u14 14) u78 78),Z920,Z920⟩,⟨Z1815,(R Z6058 u92 92),Z1815,Z1815⟩,⟨Z2669,(R Z7530 u64 64),Z2669,Z2669⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4130 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1147 u88 88),Z5283,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2115 109),(R Z6849 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2970 u60 60),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4759 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1409 u92 92),Z5449,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2315 109),Z7174,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3206 u125 125),(R (R Z7811 u64 64) u104 104),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u76 Z541 76),Z4896,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5702 u60 60),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z7341 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3491⟩,⟨⟨Z954,(R (R Z5129 u14 14) u78 78),Z954,Z954⟩,⟨Z1833,Z6410,Z1833,Z1833⟩,⟨(R u113 Z2714 113),(R (R Z7575 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4167 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),Z5330,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2179,(R Z6910 u108 108),Z2179,Z2179⟩,⟨Z2994,(R Z7694 u92 92),Z2994,Z2994⟩⟩,⟨⟨Z343,Z4800,Z343,Z343⟩,⟨(R u29 Z1475 29),Z5499,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2360 109),(R (R (R Z7227 u24 24) u88 88) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5071 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1727,(R Z5744 u60 60),Z1727,Z1727⟩,⟨(R u49 Z2578 49),(R (R Z7382 u64 64) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3564⟩,⟨⟨Z989,(R (R Z5150 u14 14) u78 78),Z989,Z989⟩,⟨Z1871,(R (R Z6486 u24 24) u88 88),Z1871,Z1871⟩,⟨Z2772,(R Z7604 u64 64),Z2772,Z2772⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3856,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5181 u14 14) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1969,(R (R Z6719 u24 24) u88 88),Z1969,Z1969⟩,⟨Z2840,(R (R (R Z7640 u24 24) u88 88) u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z178 76),Z4286,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1342,Z5383,Z1342,Z1342⟩,⟨Z2229,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2229,Z2229⟩,⟨(R u127 Z3043 127),(R (R Z7741 u104 104) u108 108),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4836,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1509 29),Z5603,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2494 49),(R Z7267 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3335⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5096 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1786 u39 39),Z5848,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2653 u60 60),(R Z7512 u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3990,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1119 u24 24),Z5242,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2044,(R (R Z6823 u24 24) u88 88),Z2044,Z2044⟩,⟨Z2916,(R (R (R (R Z7660 u24 24) u88 88) u104 104) u108 108),Z2916,Z2916⟩⟩,⟨⟨Z247,Z4593,Z247,Z247⟩,⟨Z1380,Z5419,Z1380,Z1380⟩,⟨(R (R Z2268 u12 12) u60 60),Z7086,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3180 u64 64),(R Z7776 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z501 76),Z4866,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1581 93),Z5654,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R Z7324 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3424⟩,⟨⟨Z924,(R (R Z5115 u14 14) u78 78),Z924,Z924⟩,⟨Z1821,Z6182,Z1821,Z1821⟩,⟨Z2673,(R Z7546 u108 108),Z2673,Z2673⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4139 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1169 u24 24),(R Z5304 u60 60),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2128 109),(R (R Z6856 u104 104) u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2979,(R (R (R Z7677 u24 24) u64 64) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4764 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1415,Z5457,Z1415,Z1415⟩,⟨(R u109 Z2326 109),Z7202,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 Z3244 127),(R (R Z7823 u108 108) u119 119),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z5058 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u80 Z1648 80),Z5713,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2550 113),(R Z7347 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3498⟩,⟨⟨Z962,(R (R Z5134 u14 14) u78 78),Z962,Z962⟩,⟨Z1837,(R Z6446 u64 64),Z1837,Z1837⟩,⟨Z2749,(R Z7579 u92 92),Z2749,Z2749⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4172 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),Z5342,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2184 u108 108),(R (R Z6947 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2998,(R Z7699 u92 92),Z2998,Z2998⟩⟩,⟨⟨Z347,Z4806,Z347,Z347⟩,⟨(R u93 Z1485 93),Z5525,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z7231 u24 24) u88 88) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3302⟩,⟨⟨Z724,(R (R Z5077 u14 14) u78 78),Z724,Z724⟩,⟨Z1737,Z5755,Z1737,Z1737⟩,⟨(R u49 Z2588 49),Z7492,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3581⟩,⟨⟨Z997,(R (R (R Z5154 u14 14) u60 60) u78 78),Z997,Z997⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6502 u92 92) u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2776,(R Z7609 u104 104),Z2776,Z2776⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1005,(R (R Z5161 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1931,Z6546,Z1931,Z1931⟩,⟨Z2781,(R (R Z7617 u64 64) u108 108),Z2781,Z2781⟩⟩,⟨⟨Z148,(R (R Z4182 u14 14) u78 78),Z148,Z148⟩,⟨Z1307,Z5358,Z1307,Z1307⟩,⟨Z2189,Z6957,Z2189,Z2189⟩,⟨Z3029,(R (R (R Z7711 u64 64) u92 92) u104 104),Z3029,Z3029⟩⟩,⟨⟨Z366,Z4811,Z366,Z366⟩,⟨(R u93 Z1491 93),Z5538,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2456 u64 64),(R Z7238 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3308⟩,⟨⟨(R u80 Z755 80),(R (R Z5083 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1753,Z5769,Z1753,Z1753⟩,⟨(R u113 Z2604 113),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),(R (R Z5188 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,Z6803,Z1975,Z1975⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z7645 u24 24) u88 88) u108 108),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z185 76),Z4422,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1354 u92 92),Z5388,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7009 u104 104) u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3080,(R Z7748 u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z446 65),Z4845,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1533 93),Z5613,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2502 49),(R Z7275 u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3353⟩,⟨⟨Z894,(R (R Z5102 u14 14) u78 78),Z894,Z894⟩,⟨(R u103 Z1796 103),(R Z6002 u108 108),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2662,(R Z7519 u92 92),Z2662,Z2662⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4030,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,Z5259,Z1140,Z1140⟩,⟨Z2049,(R (R Z6831 u92 92) u104 104),Z2049,Z2049⟩,⟨(R u113 Z2934 113),(R (R (R Z7665 u24 24) u88 88) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z277,(R (R Z4752 u14 14) u78 78),Z277,Z277⟩,⟨Z1401,Z5432,Z1401,Z1401⟩,⟨(R u45 Z2303 45),(R (R (R Z7111 u24 24) u88 88) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3196,(R Z7795 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z525,Z4885,Z525,Z525⟩,⟨(R u93 Z1593 93),Z5666,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R (R Z7333 u24 24) u88 88),Z2522,Z2522⟩,Z3462⟩,⟨⟨Z931,(R (R Z5121 u14 14) u78 78),Z931,Z931⟩,⟨Z1826,(R Z6290 u64 64),Z1826,Z1826⟩,⟨Z2678,(R Z7560 u64 64),Z2678,Z2678⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4151 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1195 u88 88),Z5317,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2152,(R Z6873 u64 64),Z2152,Z2152⟩,⟨Z2987,(R (R (R Z7686 u24 24) u64 64) u88 88),Z2987,Z2987⟩⟩,⟨⟨Z332,Z4772,Z332,Z332⟩,⟨(R (R Z1439 u12 12) u60 60),Z5469,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u45 Z2332 45),(R Z7208 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127),(R Z7842 u64 64),(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127),(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127)⟩⟩,⟨⟨Z558,(R (R Z5063 u14 14) u78 78),Z558,Z558⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5734,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z7365,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3528⟩,⟨⟨Z979,(R (R Z5141 u14 14) u78 78),Z979,Z979⟩,⟨Z1854,(R (R Z6458 u24 24) u88 88),Z1854,Z1854⟩,⟨Z2762,(R Z7589 u104 104),Z2762,Z2762⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1025,(R (R Z5173 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1943,(R (R Z6602 u104 104) u108 108),Z1943,Z1943⟩,⟨Z2785,(R (R (R Z7633 u24 24) u88 88) u92 92),Z2785,Z2785⟩⟩,⟨⟨(R Z165 u12 12),Z4210,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1321,(R Z5370 u60 60),Z1321,Z1321⟩,⟨Z2198,(R (R Z6973 u24 24) u88 88),Z2198,Z2198⟩,⟨Z3033,(R (R Z7722 u64 64) u92 92),Z3033,Z3033⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4817,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5566,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7242 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3319⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5088 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1758,Z5798,Z1758,Z1758⟩,⟨(R u113 Z2617 113),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1088 93),Z5213,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z6815,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R (R Z2887 u104 104) u119 119),(R (R (R Z7651 u24 24) u64 64) u88 88),(R (R Z2887 u104 104) u119 119),(R (R Z2887 u104 104) u119 119)⟩⟩,⟨⟨Z194,(R Z4458 u60 60),Z194,Z194⟩,⟨Z1358,(R Z5400 u60 60),Z1358,Z1358⟩,⟨Z2243,(R (R Z7021 u64 64) u108 108),Z2243,Z2243⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7753 u64 64) u108 108),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4850,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1554 29),Z5621,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z7307,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3392⟩,⟨⟨Z906,(R (R Z5106 u14 14) u78 78),Z906,Z906⟩,⟨Z1800,(R (R Z6053 u24 24) u88 88),Z1800,Z1800⟩,⟨Z2666,(R Z7524 u108 108),Z2666,Z2666⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4122 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1144 u88 88),Z5266,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2083,Z6842,Z2083,Z2083⟩,⟨Z2953,(R (R (R (R Z7669 u24 24) u88 88) u108 108) u119 119),Z2953,Z2953⟩⟩,⟨⟨Z289,(R (R Z4756 u14 14) u78 78),Z289,Z289⟩,⟨Z1406,Z5441,Z1406,Z1406⟩,⟨(R u45 Z2309 45),(R Z7118 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3201,(R (R (R Z7802 u64 64) u104 104) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R Z536 u12 12),Z4892,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5690 u60 60),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2526 49),(R (R Z7337 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3467⟩,⟨⟨Z936,(R (R Z5125 u14 14) u78 78),Z936,Z936⟩,⟨Z1830,(R (R Z6402 u24 24) u88 88),Z1830,Z1830⟩,⟨(R u49 Z2682 49),(R (R (R Z7570 u24 24) u88 88) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4162 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1199 u88 88) u119 119),Z5322,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨Z2159,(R (R Z6905 u24 24) u88 88),Z2159,Z2159⟩,⟨Z2991,(R (R Z7690 u92 92) u108 108),Z2991,Z2991⟩⟩,⟨⟨Z340,Z4792,Z340,Z340⟩,⟨(R u29 Z1472 29),Z5490,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2356 109),Z7218,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5068 u14 14) u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5740 u60 60),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,(R Z7377 u108 108),Z2574,Z2574⟩,Z3534⟩,⟨⟨Z985,(R (R (R Z5145 u14 14) u60 60) u78 78),Z985,Z985⟩,⟨(R Z1868 u108 108),(R (R Z6474 u24 24) u88 88),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2769,(R Z7596 u64 64),Z2769,Z2769⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3843,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1038 u88 88),(R (R Z5178 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1957,(R (R Z6650 u64 64) u108 108),Z1957,Z1957⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R (R Z7637 u24 24) u88 88) u92 92),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R u76 Z175 76),Z4266,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1328,Z5378,Z1328,Z1328⟩,⟨Z2211,(R (R Z6977 u24 24) u88 88),Z2211,Z2211⟩,⟨(R u127 Z3038 127),(R Z7734 u108 108),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u80 Z390 80),Z4824,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1504 29),Z5588,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),(R Z7258 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3325⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5092 u14 14) u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1762,Z5839,Z1762,Z1762⟩,⟨(R Z2649 u60 60),(R (R Z7509 u24 24) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3980 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z5230,Z1114,Z1114⟩,⟨Z2041,(R (R Z6820 u24 24) u88 88),Z2041,Z2041⟩,⟨(R (R (R Z2891 u88 88) u104 104) u119 119),(R (R (R Z7656 u24 24) u88 88) u119 119),(R (R (R Z2891 u88 88) u104 104) u119 119),(R (R (R Z2891 u88 88) u104 104) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z4492,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,Z5410,Z1369,Z1369⟩,⟨(R (R Z2265 u12 12) u60 60),Z7082,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7769 u104 104) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z495,Z4862,Z495,Z495⟩,⟨(R u29 Z1565 29),Z5643,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),Z7314,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3413⟩,⟨⟨Z921,(R (R Z5111 u14 14) u78 78),Z921,Z921⟩,⟨Z1818,Z6118,Z1818,Z1818⟩,⟨Z2670,(R Z7532 u108 108),Z2670,Z2670⟩,Z3656⟩⟩,⟨⟨⟨Z87,(R (R Z4131 u14 14) u78 78),Z87,Z87⟩,⟨Z1148,Z5293,Z1148,Z1148⟩,⟨(R u109 Z2116 109),Z6850,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2973,(R (R Z7673 u24 24) u88 88),Z2973,Z2973⟩⟩,⟨⟨Z296,(R (R Z4761 u14 14) u78 78),Z296,Z296⟩,⟨(R Z1410 u92 92),Z5452,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2317 109),(R (R Z7176 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3207 u125 125),(R (R Z7816 u64 64) u104 104),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4898 u60 60),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5705 u60 60),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3493⟩,⟨⟨Z957,(R (R Z5131 u14 14) u78 78),Z957,Z957⟩,⟨Z1834,Z6414,Z1834,Z1834⟩,⟨(R (R Z2731 u119 119) u125 125),(R (R Z7576 u24 24) u88 88),(R (R Z2731 u119 119) u125 125),(R (R Z2731 u119 119) u125 125)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4169 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1267 29),Z5333,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2180,Z6918,Z2180,Z2180⟩,⟨Z2995,(R Z7695 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u103 Z344 103),Z4801,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1477 29),Z5516,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),(R (R Z7228 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5074 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1734,Z5745,Z1734,Z1734⟩,⟨(R u49 Z2579 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3566⟩,⟨⟨Z991,(R (R Z5151 u14 14) u78 78),Z991,Z991⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2773,(R (R Z7605 u104 104) u108 108),Z2773,Z2773⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,(R (R Z5183 u14 14) u78 78),Z1042,Z1042⟩,⟨(R Z1971 u104 104),(R (R Z6736 u24 24) u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2841,(R (R (R Z7641 u24 24) u88 88) u92 92),Z2841,Z2841⟩⟩,⟨⟨Z179,Z4306,Z179,Z179⟩,⟨Z1350,Z5384,Z1350,Z1350⟩,⟨Z2230,(R Z6982 u92 92),Z2230,Z2230⟩,⟨(R u127 Z3044 127),(R Z7742 u104 104),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4839,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1527 93),Z5604,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2496 49),(R Z7269 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5097 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1787 u39 39),(R Z5850 u60 60),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2654 u60 60),(R Z7513 u92 92),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3998,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,Z5252,Z1127,Z1127⟩,⟨Z2045,(R (R Z6824 u24 24) u88 88),Z2045,Z2045⟩,⟨(R u113 Z2921 113),(R (R (R Z7661 u24 24) u88 88) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z250,Z4650,Z250,Z250⟩,⟨Z1382,Z5421,Z1382,Z1382⟩,⟨(R u45 Z2297 45),(R Z7088 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3181 u64 64),(R (R Z7778 u108 108) u119 119),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z505,Z4871,Z505,Z505⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5658,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2516 113),(R Z7325 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3427⟩,⟨⟨Z926,(R (R Z5116 u14 14) u78 78),Z926,Z926⟩,⟨Z1822,(R (R Z6186 u24 24) u88 88),Z1822,Z1822⟩,⟨Z2674,(R Z7550 u108 108),Z2674,Z2674⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4142 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1170 u24 24),Z5305,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2133,(R Z6857 u104 104),Z2133,Z2133⟩,⟨Z2982,(R (R (R Z7678 u24 24) u88 88) u119 119),Z2982,Z2982⟩⟩,⟨⟨Z300,(R (R (R Z4765 u14 14) u60 60) u78 78),Z300,Z300⟩,⟨Z1418,Z5458,Z1418,Z1418⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z7203 u24 24) u88 88),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127),(R Z7824 u108 108),(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127),(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z5059 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5714 u60 60),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2551 113),(R Z7355 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3503⟩,⟨⟨Z967,(R (R (R Z5135 u14 14) u60 60) u78 78),Z967,Z967⟩,⟨Z1838,(R (R (R Z6449 u24 24) u88 88) u92 92),Z1838,Z1838⟩,⟨Z2750,(R (R Z7580 u92 92) u104 104),Z2750,Z2750⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4174 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),Z5347,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2185 u108 108),(R Z6948 u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2999,(R Z7702 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z353,Z4807,Z353,Z353⟩,⟨(R u93 Z1486 93),Z5526,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R (R Z7232 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3303⟩,⟨⟨(R Z745 u16 16),(R (R Z5078 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1749,Z5757,Z1749,Z1749⟩,⟨(R u49 Z2589 49),(R Z7494 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3582⟩,⟨⟨Z998,(R (R Z5155 u14 14) u78 78),Z998,Z998⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6506 u92 92) u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2777,(R (R Z7611 u64 64) u104 104),Z2777,Z2777⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3818,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1009,(R (R (R Z5162 u14 14) u60 60) u78 78),Z1009,Z1009⟩,⟨Z1936,(R Z6569 u104 104),Z1936,Z1936⟩,⟨Z2782,(R Z7619 u119 119),Z2782,Z2782⟩⟩,⟨⟨Z160,(R (R Z4183 u14 14) u78 78),Z160,Z160⟩,⟨Z1309,Z5359,Z1309,Z1309⟩,⟨Z2193,(R (R Z6959 u24 24) u88 88),Z2193,Z2193⟩,⟨(R u127 Z3030 127),(R (R Z7712 u92 92) u108 108),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4813,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),Z5553,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2457 u16 16),(R Z7239 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3310⟩,⟨⟨(R Z776 u111 111),(R (R Z5084 u14 14) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1755,Z5770,Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5190 u14 14) u60 60) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1976 u104 104),(R Z6805 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2863 u24 24),(R (R Z7646 u24 24) u88 88),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z186,Z4426,Z186,Z186⟩,⟨(R Z1355 u92 92),Z5397,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7011 u104 104),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3083,(R Z7749 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z447 65),(R Z4846 u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1535 93),(R Z5614 u60 60),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),(R (R Z7277 u64 64) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3355⟩,⟨⟨Z897,(R (R Z5103 u14 14) u78 78),Z897,Z897⟩,⟨(R u103 Z1797 103),Z6006,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2663,(R Z7520 u92 92),Z2663,Z2663⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1141,Z5263,Z1141,Z1141⟩,⟨Z2050,(R (R Z6838 u64 64) u92 92),Z2050,Z2050⟩,⟨(R u113 Z2939 113),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z283,(R (R Z4753 u14 14) u78 78),Z283,Z283⟩,⟨Z1402,Z5433,Z1402,Z1402⟩,⟨(R u45 Z2304 45),(R (R Z7112 u24 24) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3197,(R (R Z7797 u104 104) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z531,(R Z4886 u60 60),Z531,Z531⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5668,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2523 49),(R (R Z7334 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3463⟩,⟨⟨Z932,(R (R Z5122 u14 14) u78 78),Z932,Z932⟩,⟨Z1827,Z6350,Z1827,Z1827⟩,⟨Z2679,(R Z7565 u64 64),Z2679,Z2679⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4154 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1196 u88 88) u119 119),Z5318,(R (R Z1196 u88 88) u119 119),(R (R Z1196 u88 88) u119 119)⟩,⟨Z2156,(R Z6882 u64 64),Z2156,Z2156⟩,⟨Z2988,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2988,Z2988⟩⟩,⟨⟨(R u103 Z333 103),Z4774,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1468 29),(R Z5470 u60 60),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),Z7210,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 Z3291 127),(R Z7847 u64 64),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z564,(R (R Z5064 u14 14) u78 78),Z564,Z564⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5735 u60 60),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7370 u104 104) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3530⟩,⟨⟨Z981,(R (R Z5142 u14 14) u78 78),Z981,Z981⟩,⟨Z1860,(R (R (R Z6462 u24 24) u88 88) u104 104),Z1860,Z1860⟩,⟨Z2763,(R Z7590 u108 108),Z2763,Z2763⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1031,(R (R Z5174 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1945,(R Z6606 u104 104),Z1945,Z1945⟩,⟨Z2786,(R (R (R Z7634 u24 24) u88 88) u92 92),Z2786,Z2786⟩⟩,⟨⟨(R Z166 u12 12),Z4246,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1322,Z5373,Z1322,Z1322⟩,⟨Z2199,(R (R (R Z6974 u24 24) u88 88) u104 104),Z2199,Z2199⟩,⟨Z3034,(R (R Z7726 u64 64) u92 92),Z3034,Z3034⟩⟩,⟨⟨Z380,Z4819,Z380,Z380⟩,⟨Z1500,Z5568,Z1500,Z1500⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7249 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3320⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5089 u14 14) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1759,Z5800,Z1759,Z1759⟩,⟨(R Z2626 u119 119),(R (R Z7506 u24 24) u88 88),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1091,Z5218,Z1091,Z1091⟩,⟨(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),(R Z6817 u64 64),(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119)⟩,⟨(R (R Z2888 u88 88) u119 119),(R (R (R Z7652 u24 24) u88 88) u104 104),(R (R Z2888 u88 88) u119 119),(R (R Z2888 u88 88) u119 119)⟩⟩,⟨⟨(R u1 Z195 1),Z4470,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1359 u92 92),Z5404,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2244,Z7039,Z2244,Z2244⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7758 u64 64),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4856 u60 60),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1555 29),Z5633,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3393⟩,⟨⟨Z907,(R (R Z5108 u14 14) u78 78),Z907,Z907⟩,⟨(R u103 Z1808 103),(R (R Z6054 u24 24) u88 88),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2667,Z7525,Z2667,Z2667⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4123 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1145 u88 88),Z5281,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2084 45),(R Z6847 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,(R (R (R Z7670 u24 24) u88 88) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z292,(R (R Z4757 u14 14) u78 78),Z292,Z292⟩,⟨(R Z1407 u92 92),Z5443,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2312 45),(R Z7130 u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3202,(R Z7806 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R Z537 u12 12),Z4894,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5699 u60 60),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R (R (R Z7339 u24 24) u88 88) u119 119),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3488⟩,⟨⟨Z941,(R (R Z5127 u14 14) u78 78),Z941,Z941⟩,⟨Z1831,(R (R Z6403 u24 24) u88 88),Z1831,Z1831⟩,⟨Z2705,(R (R (R Z7571 u24 24) u88 88) u108 108),Z2705,Z2705⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4163 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1200 u119 119),Z5323,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2170,Z6907,Z2170,Z2170⟩,⟨Z2992,(R Z7692 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u103 Z341 103),Z4794,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1473 29),(R Z5491 u60 60),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),(R Z7219 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5069 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1712,Z5741,Z1712,Z1712⟩,⟨(R u49 Z2576 49),(R Z7378 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3536⟩,⟨⟨Z986,(R (R Z5146 u14 14) u78 78),Z986,Z986⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R (R Z6478 u24 24) u88 88) u119 119),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2770,(R Z7598 u108 108),Z2770,Z2770⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1039 u92 92),(R (R Z5179 u14 14) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1967,(R (R Z6651 u64 64) u108 108),Z1967,Z1967⟩,⟨(R Z2810 u39 39),(R (R (R Z7638 u24 24) u88 88) u92 92),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u76 Z176 76),Z4274,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1329,(R Z5379 u60 60),Z1329,Z1329⟩,⟨Z2212,(R (R (R Z6978 u24 24) u88 88) u119 119),Z2212,Z2212⟩,⟨Z3041,Z7735,Z3041,Z3041⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4826,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 Z1505 29),Z5591,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),Z7259,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5093 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1763,(R Z5844 u60 60),Z1763,Z1763⟩,⟨Z2651,(R (R Z7510 u24 24) u88 88),Z2651,Z2651⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3982,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1116 u24 24),(R Z5232 u60 60),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2042,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2042,Z2042⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7658 u24 24) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z233 65),Z4546,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1370,Z5413,Z1370,Z1370⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z7083 u24 24) u88 88),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7770 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u76 Z499 76),Z4864,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1567 29),(R Z5644 u60 60),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),Z7318,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3417⟩,⟨⟨Z922,(R (R (R Z5112 u14 14) u60 60) u78 78),Z922,Z922⟩,⟨Z1819,(R (R Z6122 u24 24) u88 88),Z1819,Z1819⟩,⟨Z2671,Z7536,Z2671,Z2671⟩,Z3672⟩⟩,⟨⟨⟨Z88,(R (R Z4135 u14 14) u78 78),Z88,Z88⟩,⟨Z1161,(R Z5295 u60 60),Z1161,Z1161⟩,⟨(R u109 Z2121 109),Z6853,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2976,(R (R (R Z7674 u24 24) u88 88) u119 119),Z2976,Z2976⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4762 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1411 u92 92),Z5454,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2322 109),Z7178,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3208 u125 125),(R (R Z7817 u64 64) u104 104),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u76 Z543 76),Z4899,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5708,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2532 49),(R Z7343 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3495⟩,⟨⟨Z959,(R (R Z5132 u14 14) u78 78),Z959,Z959⟩,⟨Z1835,(R Z6418 u104 104),Z1835,Z1835⟩,⟨Z2734,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2734,Z2734⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4170 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),Z5335,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,(R (R Z6920 u24 24) u88 88),Z2182,Z2182⟩,⟨Z2996,(R (R Z7696 u64 64) u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u103 Z345 103),Z4802,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1483 29),Z5521,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),(R (R Z7229 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5075 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1735,(R Z5750 u60 60),Z1735,Z1735⟩,⟨(R u49 Z2586 49),(R Z7490 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3572⟩,⟨⟨Z992,(R (R Z5152 u14 14) u78 78),Z992,Z992⟩,⟨(R u109 Z1905 109),(R Z6494 u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2774,(R Z7606 u104 104),Z2774,Z2774⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5184 u14 14) u60 60) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1972 u104 104),(R (R Z6752 u24 24) u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2843,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z2843,Z2843⟩⟩,⟨⟨(R u76 Z181 76),Z4334,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1351,Z5385,Z1351,Z1351⟩,⟨Z2231,(R (R Z6984 u92 92) u104 104),Z2231,Z2231⟩,⟨Z3045,(R Z7743 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u65 Z434 65),Z4840,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1528 93),Z5606,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2497 49),(R Z7272 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3341⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5098 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1788 u39 39),(R Z5866 u60 60),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2659,(R (R Z7515 u92 92) u108 108),Z2659,Z2659⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4002,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,Z5253,Z1128,Z1128⟩,⟨Z2046,(R (R (R Z6825 u24 24) u88 88) u119 119),Z2046,Z2046⟩,⟨(R u113 Z2927 113),(R (R (R Z7662 u24 24) u88 88) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z257,Z4652,Z257,Z257⟩,⟨Z1383,Z5424,Z1383,Z1383⟩,⟨(R u45 Z2299 45),Z7093,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3182 u64 64),(R Z7779 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4872,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1590 93),Z5659,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z7326,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3428⟩,⟨⟨Z927,(R (R Z5117 u14 14) u78 78),Z927,Z927⟩,⟨Z1823,(R Z6190 u92 92),Z1823,Z1823⟩,⟨Z2675,(R (R Z7551 u64 64) u108 108),Z2675,Z2675⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4143 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1172 u24 24),(R Z5307 u60 60),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2136,(R (R Z6862 u64 64) u104 104),Z2136,Z2136⟩,⟨Z2983,(R (R Z7679 u24 24) u88 88),Z2983,Z2983⟩⟩,⟨⟨Z308,(R (R Z4766 u14 14) u78 78),Z308,Z308⟩,⟨Z1424,Z5459,Z1424,Z1424⟩,⟨Z2329,(R Z7204 u92 92),Z2329,Z2329⟩,⟨(R u127 (R (R Z3259 u119 119) u125 125) 127),(R (R Z7826 u64 64) u108 108),(R u127 (R (R Z3259 u119 119) u125 125) 127),(R u127 (R (R Z3259 u119 119) u125 125) 127)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z5060 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5721,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7361 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3505⟩,⟨⟨Z968,(R (R Z5136 u14 14) u78 78),Z968,Z968⟩,⟨Z1843,(R (R (R Z6450 u24 24) u88 88) u92 92),Z1843,Z1843⟩,⟨Z2754,(R (R Z7581 u92 92) u108 108),Z2754,Z2754⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4175 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),(R Z5349 u60 60),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2186 u108 108),Z6949,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R (R Z7705 u92 92) u104 104) u108 108),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z354,Z4808,Z354,Z354⟩,⟨(R u93 Z1487 93),Z5527,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),(R (R Z7233 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3304⟩,⟨⟨(R Z746 u16 16),(R (R Z5079 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1750,(R Z5758 u60 60),Z1750,Z1750⟩,⟨(R u49 Z2590 49),Z7495,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3583⟩,⟨⟨Z999,(R (R Z5158 u14 14) u78 78),Z999,Z999⟩,⟨(R u109 Z1917 109),(R (R Z6531 u64 64) u92 92),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,(R Z7612 u108 108),Z2778,Z2778⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3820,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,(R (R Z5163 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1937,(R Z6574 u108 108),Z1937,Z1937⟩,⟨Z2783,(R Z7622 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R Z163 u12 12),Z4194,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1311,Z5368,Z1311,Z1311⟩,⟨Z2196,(R Z6963 u104 104),Z2196,Z2196⟩,⟨(R u127 Z3031 127),(R (R Z7715 u92 92) u108 108),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4814,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1494 93),Z5554,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7240 u92 92) u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3316⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R (R Z5085 u14 14) u60 60) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1756,Z5775,Z1756,Z1756⟩,⟨(R u113 Z2615 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),Z5198,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2016 103),(R (R Z6806 u24 24) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7647 u24 24) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z187 76),Z4430,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1356 u92 92),Z5398,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7013 u104 104),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3089,(R (R Z7750 u108 108) u119 119),Z3089,Z3089⟩⟩,⟨⟨Z455,Z4847,Z455,Z455⟩,⟨(R Z1552 u78 78),Z5615,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2506 113),(R Z7282 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3357⟩,⟨⟨Z900,(R (R Z5104 u14 14) u78 78),Z900,Z900⟩,⟨(R u103 Z1798 103),(R Z6026 u64 64),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2664,(R (R Z7521 u64 64) u92 92),Z2664,Z2664⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4038 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1142 u88 88),Z5264,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2051 u39 39),(R Z6840 u104 104),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2942 u125 125),(R (R (R Z7667 u24 24) u88 88) u108 108),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z285,(R (R Z4754 u14 14) u78 78),Z285,Z285⟩,⟨Z1403,Z5436,Z1403,Z1403⟩,⟨(R u45 Z2305 45),(R (R Z7113 u24 24) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3198,(R (R Z7798 u104 104) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R Z533 u12 12),Z4887,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5669 u60 60),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2524 49),(R (R (R Z7335 u24 24) u88 88) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3464⟩,⟨⟨Z933,(R (R Z5123 u14 14) u78 78),Z933,Z933⟩,⟨Z1828,(R (R Z6354 u24 24) u88 88),Z1828,Z1828⟩,⟨Z2680,(R (R (R Z7567 u24 24) u88 88) u92 92),Z2680,Z2680⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4155 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1197 u88 88) u119 119),Z5320,(R (R Z1197 u88 88) u119 119),(R (R Z1197 u88 88) u119 119)⟩,⟨Z2157,Z6887,Z2157,Z2157⟩,⟨Z2989,(R Z7688 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u103 Z335 103),Z4775,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1469 29),Z5477,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2335 45),(R (R Z7215 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u127 Z3292 127),(R (R Z7851 u64 64) u119 119),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5066 u14 14) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5736,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7371 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3531⟩,⟨⟨Z983,(R (R Z5143 u14 14) u78 78),Z983,Z983⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R (R Z6466 u24 24) u88 88) u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2764,Z7591,Z2764,Z2764⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (R Z5175 u14 14) u60 60) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1948,(R (R Z6626 u64 64) u104 104),Z1948,Z1948⟩,⟨Z2791,(R (R (R (R Z7635 u24 24) u88 88) u92 92) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R Z167 u12 12),Z4254,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1323,Z5375,Z1323,Z1323⟩,⟨Z2209,(R (R (R Z6975 u24 24) u88 88) u108 108),Z2209,Z2209⟩,⟨Z3035,(R (R Z7731 u64 64) u92 92),Z3035,Z3035⟩⟩,⟨⟨(R u80 Z381 80),Z4822,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1501 29),Z5573,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2477 80),(R Z7250 u108 108),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3323⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5090 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1760,Z5803,Z1760,Z1760⟩,⟨Z2628,(R (R Z7507 u24 24) u88 88),Z2628,Z2628⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3978 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R Z5219 u60 60),Z1095,Z1095⟩,⟨(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),(R (R (R Z6818 u24 24) u88 88) u92 92),(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119)⟩,⟨(R (R (R Z2889 u88 88) u104 104) u119 119),(R (R (R Z7653 u24 24) u88 88) u108 108),(R (R (R Z2889 u88 88) u104 104) u119 119),(R (R (R Z2889 u88 88) u104 104) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),Z4474,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,Z5408,Z1360,Z1360⟩,⟨Z2247,(R (R Z7041 u24 24) u88 88),Z2247,Z2247⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7762 u64 64),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z488 76),Z4857,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1556 29),Z5634,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),(R Z7309 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3395⟩,⟨⟨Z908,(R (R Z5109 u14 14) u78 78),Z908,Z908⟩,⟨(R u103 Z1809 103),(R (R Z6055 u24 24) u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2668,(R Z7527 u119 119),Z2668,Z2668⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4126 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,(R Z5282 u60 60),Z1146,Z1146⟩,⟨(R u109 Z2110 109),(R Z6848 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2967 u60 60),(R (R (R Z7671 u24 24) u88 88) u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4758 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1408 u92 92),Z5447,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2314 109),(R (R Z7154 u108 108) u119 119),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3205 u125 125),(R Z7809 u104 104),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4895 u60 60),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5700,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z7340 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3489⟩,⟨⟨Z953,(R (R Z5128 u14 14) u78 78),Z953,Z953⟩,⟨Z1832,(R Z6406 u92 92),Z1832,Z1832⟩,⟨(R u113 Z2713 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4166 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,Z5325,Z1254,Z1254⟩,⟨Z2171,(R Z6909 u104 104),Z2171,Z2171⟩,⟨Z2993,(R (R Z7693 u92 92) u119 119),Z2993,Z2993⟩⟩,⟨⟨(R u103 Z342 103),Z4799,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1474 29),Z5492,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),(R Z7220 u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u127 Z3296 127)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R Z5070 u14 14) u60 60) u78 78),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1723,Z5743,Z1723,Z1723⟩,⟨(R u49 Z2577 49),(R (R Z7379 u108 108) u119 119),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3538⟩,⟨⟨Z988,(R (R Z5148 u14 14) u78 78),Z988,Z988⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6482 u24 24) u88 88),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2771,Z7599,Z2771,Z2771⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (R Z5180 u14 14) u60 60) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1968,(R Z6706 u64 64),Z1968,Z1968⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R (R (R Z7639 u24 24) u88 88) u92 92) u119 119),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z177,Z4278,Z177,Z177⟩,⟨Z1341,Z5380,Z1341,Z1341⟩,⟨Z2215,(R (R Z6979 u24 24) u88 88),Z2215,Z2215⟩,⟨(R u127 Z3042 127),(R Z7740 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z406,Z4829,Z406,Z406⟩,⟨(R u29 Z1507 29),Z5593,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2493 49),Z7262,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3333⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5095 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,(R Z5847 u60 60),Z1765,Z1765⟩,⟨(R Z2652 u60 60),(R (R (R Z7511 u24 24) u64 64) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3986,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1117 u24 24),Z5236,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2043,(R (R (R Z6822 u24 24) u88 88) u108 108),Z2043,Z2043⟩,⟨(R u49 Z2895 49),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z244,(R Z4578 u60 60),Z244,Z244⟩,⟨Z1374,(R Z5415 u60 60),Z1374,Z1374⟩,⟨(R (R Z2267 u12 12) u60 60),Z7085,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3158,(R (R Z7775 u64 64) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z500 76),(R Z4865 u60 60),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1580 93),Z5645,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),(R (R Z7320 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3422⟩,⟨⟨Z923,(R (R Z5113 u14 14) u78 78),Z923,Z923⟩,⟨Z1820,(R Z6126 u92 92),Z1820,Z1820⟩,⟨Z2672,(R Z7538 u64 64),Z2672,Z2672⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4138 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,(R Z5300 u60 60),Z1167,Z1167⟩,⟨(R u109 Z2122 109),(R Z6855 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2978,(R (R Z7675 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4763 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1414,Z5455,Z1414,Z1414⟩,⟨(R u109 Z2324 109),(R Z7180 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3209 u125 125),(R (R Z7822 u64 64) u108 108),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z5057 u14 14) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u80 Z1642 80),Z5711,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2549 113),(R (R Z7346 u92 92) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3496⟩,⟨⟨Z960,(R (R Z5133 u14 14) u78 78),Z960,Z960⟩,⟨Z1836,(R Z6422 u108 108),Z1836,Z1836⟩,⟨Z2748,(R Z7578 u92 92),Z2748,Z2748⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4171 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),(R Z5337 u60 60),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2183 u108 108),Z6946,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2997,(R (R Z7698 u92 92) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u103 Z346 103),Z4804,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1484 93),Z5522,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2381 u78 78),(R (R (R Z7230 u24 24) u88 88) u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3301⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5076 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1736,Z5754,Z1736,Z1736⟩,⟨(R u49 Z2587 49),Z7491,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3575⟩,⟨⟨Z993,(R (R Z5153 u14 14) u78 78),Z993,Z993⟩,⟨(R u109 Z1906 109),(R Z6498 u92 92),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2775,(R Z7607 u104 104),Z2775,Z2775⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1057 29),(R (R Z5185 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1973 u104 104),(R Z6778 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2846,(R (R Z7643 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u76 Z182 76),Z4336,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1352,Z5386,Z1352,Z1352⟩,⟨Z2235,(R Z6987 u92 92),Z2235,Z2235⟩,⟨Z3049,(R Z7745 u104 104),Z3049,Z3049⟩⟩,⟨⟨(R u65 Z440 65),Z4842,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1530 93),Z5608,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2498 49),(R Z7273 u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5099 u14 14) u60 60) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,(R (R Z5982 u24 24) u88 88),Z1789,Z1789⟩,⟨Z2660,(R Z7516 u92 92),Z2660,Z2660⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4010,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1131,(R Z5255 u60 60),Z1131,Z1131⟩,⟨Z2047,(R (R Z6826 u24 24) u88 88),Z2047,Z2047⟩,⟨(R u113 Z2928 113),(R (R (R (R Z7663 u24 24) u88 88) u104 104) u119 119),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z263,(R Z4662 u60 60),Z263,Z263⟩,⟨Z1386,Z5425,Z1386,Z1386⟩,⟨(R u45 Z2300 45),(R Z7099 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3183,(R (R Z7781 u64 64) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z512,(R Z4873 u60 60),Z512,Z512⟩,⟨(R u93 Z1591 93),(R Z5660 u60 60),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),Z7327,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3430⟩,⟨⟨Z929,(R (R Z5118 u14 14) u78 78),Z929,Z929⟩,⟨Z1824,(R (R Z6246 u24 24) u88 88),Z1824,Z1824⟩,⟨Z2676,Z7555,Z2676,Z2676⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4146 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1186,Z5308,Z1186,Z1186⟩,⟨Z2150,(R Z6863 u108 108),Z2150,Z2150⟩,⟨Z2984,(R (R (R Z7681 u24 24) u64 64) u88 88),Z2984,Z2984⟩⟩,⟨⟨Z329,Z4768,Z329,Z329⟩,⟨(R (R Z1437 u12 12) u60 60),Z5460,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2330 45),Z7205,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7831 u64 64) u108 108),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z5061 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5722 u60 60),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7363 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3506⟩,⟨⟨Z969,(R (R Z5138 u14 14) u78 78),Z969,Z969⟩,⟨Z1847,(R (R (R Z6451 u24 24) u88 88) u92 92),Z1847,Z1847⟩,⟨Z2757,(R Z7582 u92 92),Z2757,Z2757⟩,Z3756⟩⟩,⟨⟨⟨Z141,(R (R (R Z4178 u14 14) u60 60) u78 78),Z141,Z141⟩,⟨(R u93 Z1299 93),Z5353,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2187,Z6950,Z2187,Z2187⟩,⟨(R u127 Z3026 127),(R (R Z7707 u92 92) u104 104),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z357,Z4809,Z357,Z357⟩,⟨(R u93 Z1489 93),Z5528,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R (R Z7235 u24 24) u88 88),Z2435,Z2435⟩,Z3305⟩,⟨⟨(R Z747 u16 16),(R (R Z5081 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1751,Z5759,Z1751,Z1751⟩,⟨(R u49 Z2591 49),Z7499,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3585⟩,⟨⟨Z1003,(R (R Z5159 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1924,Z6534,Z1924,Z1924⟩,⟨Z2779,(R Z7613 u108 108),Z2779,Z2779⟩,Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29895 ok29895)
