import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s27151 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 11611234443) (lf 7822320299542938452008) (lf 11611234443) (lf 11611234443)) (node (lf 16174948553) (lf 1130538756467507222) (lf 16174948553) (lf 16174948553)) (lf 132507191877809)) (node (node (lf 1188989886728839172) (lf 1597470) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 92487031301390908245950482) (lf 1135002771931004974) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728667) (lf 140754334302278) (lf 1728667) (lf 1728667)) (lf 69827109511283)) (node (node (lf 3556941829) (lf 963880284506996808) (lf 3556941829) (lf 3556941829)) (node (lf 11511308765289750364200) (lf 9372026953419035902006) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16443547813) (lf 114358605185036) (lf 16443547813) (lf 16443547813)) (lf 68727329366077)) (node (node (lf 6641602578041397330052) (lf 109955995140126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276696404162) (lf 139654620758136) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941613) (lf 16510222454) (lf 1941613) (lf 1941613)) (lf 3277079))) (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 1080956277062631464) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544308438262509879364) (lf 1044926383417786406) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 9445818463007429755056)) (node (node (lf 7453250302387237781643) (lf 810742494416699427) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 98962489475124) (lf 64325255864357) (lf 64325255864357)) (node (lf 8523604055) (lf 2097403) (lf 8523604055) (lf 8523604055)) (lf 140204444672231)) (node (node (lf 47830836371463) (lf 1117009263874179139) (lf 47830836371463) (lf 47830836371463)) (node (lf 1466523) (lf 1117009263874179136) (lf 1466523) (lf 1466523)) (node (lf 15638257831) (lf 1062946280089419812) (lf 15638257831) (lf 15638257831)) (lf 1720444884832075870)) (node (node (lf 96218610196615) (lf 16643981342) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466154191170060422) (lf 1144052852273938528) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135039063399416036) (lf 13959299128) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 1360112928808026126) (lf 100067101294636) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1761367) (lf 138005085290612) (lf 1761367) (lf 1761367)) (lf 68727597867093)) (node (node (lf 1433743) (lf 900827140072210486) (lf 1433743) (lf 1433743)) (node (lf 1499191) (lf 963869282746941492) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 8707601867903835865096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9150697582724241866934)) (node (node (lf 1269899) (lf 1144006672784883742) (lf 1269899) (lf 1269899)) (node (lf 1024061) (lf 1144050653250650176) (lf 1024061) (lf 1024061)) (node (lf 108807456308923179341512744) (lf 11812519974) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 1157564759124410608)) (node (node (lf 57728185999399) (lf 139646433230878) (lf 57728185999399) (lf 57728185999399)) (node (lf 110514274869385) (lf 1130533257969762312) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203907735787) (lf 127556503011396) (lf 140203907735787) (lf 140203907735787)) (lf 3408183))) (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (node (lf 97318524526761) (lf 963864884700430380) (lf 97318524526761) (lf 97318524526761)) (node (lf 761939) (lf 17181925432) (lf 761939) (lf 761939)) (lf 139104933028053)) (node (node (lf 1450121) (lf 548928) (lf 1450121) (lf 1450121)) (node (lf 855784546461073558) (lf 8855337975369133785142) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7047258181) (lf 1062924286098341896) (lf 7047258181) (lf 7047258181)) (lf 141303956283625)) (node (node (lf 1368227) (lf 98960341893150) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 9372062992111659581512) (lf 614467) (lf 614467)) (node (lf 136905372803273) (lf 134152230699064) (lf 136905372803273) (lf 136905372803273)) (lf 3514795)) (node (node (lf 128104984289445) (lf 9297969753449839362088) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040730823) (lf 1130494775464869902) (lf 16040730823) (lf 16040730823)) (node (lf 9372026984762366017710) (lf 17181802604) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3178821)))) (node (node (node (node (lf 548871) (lf 3424599) (lf 548871) (lf 548871)) (node (lf 15771984011) (lf 9298059825442386935848) (lf 15771984011) (lf 15771984011)) (node (lf 1728595) (lf 137999715598372) (lf 1728595) (lf 1728595)) (lf 141303419347153)) (node (node (lf 11342520453) (lf 810740296400142376) (lf 11342520453) (lf 11342520453)) (node (lf 12282388627) (lf 1144009971320225838) (lf 12282388627) (lf 12282388627)) (node (lf 6510321749) (lf 1130534362313244752) (lf 6510321749) (lf 6510321749)) (lf 69827109511223)) (node (node (lf 12147925139) (lf 786467) (lf 12147925139) (lf 12147925139)) (node (lf 417835) (lf 1080973869248479296) (lf 417835) (lf 417835)) (node (lf 7986815079) (lf 108861583835156) (lf 7986815079) (lf 7986815079)) (lf 141304224719085)) (node (node (lf 8412526040113556504708) (lf 6442975262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 1117009263874277460) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129722662957) (lf 140753059053672) (lf 62129722662957) (lf 62129722662957)) (lf 3490077))) (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 9150666016837537234984) (lf 103915460010125) (lf 103915460010125)) (node (lf 117112149942421) (lf 1130537658029604902) (lf 117112149942421) (lf 117112149942421)) (lf 16577896691)) (node (node (lf 1206988890263601156) (lf 1135001672419213347) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 93091568025198314593337380) (lf 1144013269854847028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 17114587351) (lf 1130538761970434152) (lf 17114587351) (lf 17114587351)) (lf 136905775440055)) (node (node (lf 14429642899) (lf 139646433230883) (lf 14429642899) (lf 14429642899)) (node (lf 2056347) (lf 1080981565829988416) (lf 2056347) (lf 2056347)) (node (lf 16577781959) (lf 1044925280483213348) (lf 16577781959) (lf 16577781959)) (lf 141304358953151)) (node (node (lf 100617059360903) (lf 116554675683358) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 747682759421771784) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135037413930598572) (lf 16375513144) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3457321))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (node (lf 131403519221927) (lf 11543248940) (lf 131403519221927) (lf 131403519221927)) (node (lf 12617996332616565440534) (lf 108859906113592) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 68727329300533)) (node (node (lf 1171597) (lf 963877534855512118) (lf 1171597) (lf 1171597)) (node (lf 65424767508503) (lf 1144013269855109172) (lf 65424767508503) (lf 65424767508503)) (node (lf 1876163) (lf 7305658325498614562824) (lf 1876163) (lf 1876163)) (lf 66528440393833)) (node (node (lf 156136825651212) (lf 954857684640038942) (lf 156136825651212) (lf 156136825651212)) (node (lf 138551150149804) (lf 131954818023496) (lf 138551150149804) (lf 138551150149804)) (node (lf 136905372803303) (lf 140748628885542) (lf 136905372803303) (lf 136905372803303)) (lf 141304157634800)) (node (node (lf 57727112224777) (lf 1135043453861691422) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 140754333794312) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175194343) (lf 127556637229126) (lf 16175194343) (lf 16175194343)) (lf 3277113))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (node (lf 132503030849705) (lf 1144008871808598060) (lf 132503030849705) (lf 132503030849705)) (node (lf 12765696389844770111562) (lf 1130531062973005892) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 136905641074869)) (node (node (lf 936845489046913160) (lf 117653516058659) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1107989974220062870) (lf 954863183003811894) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7315693605) (lf 8560172030501967134728) (lf 7315693605) (lf 7315693605)) (lf 136905708437736)) (node (node (lf 29140078370853) (lf 1080962874132037662) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 138552693194836) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063176) (lf 13154779204) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211529)) (node (node (lf 1044931881915957412) (lf 100066832859176) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1071978771065159878) (lf 140754333843470) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 62129856913489) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 59926403964965) (lf 11275075624) (lf 59926403964965) (lf 59926403964965)) (node (lf 16309199059) (lf 96768164323366) (lf 16309199059) (lf 16309199059)) (lf 141303419314353)) (node (node (lf 13490266249) (lf 11274616867) (lf 13490266249) (lf 13490266249)) (node (lf 1482805) (lf 7822239241346715402292) (lf 1482805) (lf 1482805)) (node (lf 761941) (lf 15570526312) (lf 761941) (lf 761941)) (lf 69826975260727)) (node (node (lf 14295408773) (lf 16643981379) (lf 14295408773) (lf 14295408773)) (node (lf 1548459) (lf 14362001472) (lf 1548459) (lf 1548459)) (node (lf 7449927751) (lf 140749300744214) (lf 7449927751) (lf 7449927751)) (lf 9445872513900345131228)) (node (node (lf 56628003282983) (lf 139646432968734) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736550504384708614) (lf 1080981565830070358) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429734148749317144620) (lf 891820483057057848) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3440927))) (node (node (node (lf 4630585349) (lf 3228009) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 9372080988917983051816) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134705007206549) (lf 138001864065092) (lf 134705007206549) (lf 134705007206549)) (lf 16577880243)) (node (node (lf 1171471) (lf 900818886352986164) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 9150485879449511854132) (lf 134702859460773) (lf 134702859460773)) (node (lf 1585320401457348688) (lf 1130538762373087342) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 135805995245751)) (node (node (lf 118209782145171) (lf 92363272028190) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575917) (lf 131948912312384) (lf 4362575917) (lf 4362575917)) (node (lf 1908841) (lf 114360215797796) (lf 1908841) (lf 1908841)) (lf 9445881521099733975230)) (node (node (lf 8486285992611741450374) (lf 117654187327518) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874309) (lf 74775045537800) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856929839) (lf 1099005860212703288) (lf 62129856929839) (lf 62129856929839)) (lf 3457325))) (node (node (node (lf 7231862348606289805445) (lf 3342711) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131404458746023) (lf 1080958476085624876) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804116066455) (lf 2056248) (lf 135804116066455) (lf 135804116066455)) (lf 112434528969722038816768052)) (node (node (lf 1450127) (lf 1116992771199516707) (lf 1450127) (lf 1450127)) (node (lf 11437512781245968695334) (lf 954863182198341686) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1892547) (lf 936845488643768328) (lf 1892547) (lf 1892547)) (lf 1693419988264583272)) (node (node (lf 157236471259158) (lf 1135001672419213342) (lf 157236471259158) (lf 157236471259158)) (node (lf 139650796011694) (lf 9298113886230101524552) (lf 139650796011694) (lf 139650796011694)) (node (lf 136904835915945) (lf 127554489745446) (lf 136904835915945) (lf 136904835915945)) (lf 3219847)) (node (node (lf 10920940896786378424328) (lf 774711499179786280) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1044945627757707400) (lf 1130512367516958732) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194287) (lf 1153051260267364422) (lf 16175194287) (lf 16175194287)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 16174686381) (lf 7896026214343152943150) (lf 16174686381) (lf 16174686381)) (node (lf 2056413) (lf 1130538759554515012) (lf 2056413) (lf 2056413)) (lf 134705544077493)) (node (node (lf 12013707411) (lf 131948912074816) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 9298122883533751631926) (lf 66524279136309) (lf 66524279136309)) (node (lf 15906709733) (lf 17180983304) (lf 15906709733) (lf 15906709733)) (lf 1024123)) (node (node (lf 99517413531813) (lf 900819985864507422) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940565910847266882) (lf 16107044960) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 9150666052579047833768) (lf 140750777352262) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3178765)) (node (node (lf 1044931881915941000) (lf 9371765736944066543656) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1071978771065127054) (lf 1130537656821645332) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 1657386792527921232) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856059428) (lf 139649252048936) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16309182611) (lf 1130511269750145062) (lf 16309182611) (lf 16309182611)) (lf 9445818464107210014896)) (node (node (lf 2885804043) (lf 1080956277062393896) (lf 2885804043) (lf 2885804043)) (node (lf 29140480991253) (lf 9371765743541136310324) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 16375570548) (lf 1826911) (lf 1826911)) (lf 113038991888536552793096246)) (node (node (lf 1237015) (lf 17046683715) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 16912449600) (lf 1564843) (lf 1564843)) (node (lf 6912794663) (lf 91270471270436) (lf 6912794663) (lf 6912794663)) (lf 9335178535360133824700)) (node (node (lf 56628003266567) (lf 14227767326) (lf 56628003266567) (lf 56628003266567)) (node (lf 118210990497927) (lf 1117024657037197408) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104396091621) (lf 140750642249784) (lf 139104396091621) (lf 139104396091621)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3195245) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 98967589650476) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364884) (lf 2056368) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 66528306159701)) (node (node (lf 11745222795) (lf 98962489376803) (lf 11745222795) (lf 11745222795)) (node (lf 1098981675319574676) (lf 131953475846196) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 827459) (lf 7305586267904576503816) (lf 827459) (lf 827459)) (lf 135805189939383)) (node (node (lf 1237129) (lf 92365419511838) (lf 1237129) (lf 1237129)) (node (lf 499765) (lf 1117024657037197376) (lf 499765) (lf 499765)) (node (lf 62129453998121) (lf 1153049058962374692) (lf 62129453998121) (lf 62129453998121)) (lf 141304359002353)) (node (node (lf 31338833174565) (lf 1144031961552699422) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532530700077023300) (lf 16845438984) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 69826438324271) (lf 140753461166136) (lf 69826438324271) (lf 69826438324271)) (lf 3375413))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 8781442908838841073806) (lf 11543511084) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1108003719927611542) (lf 134148673929272) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139104664576213)) (node (node (lf 14026907785) (lf 109955995164736) (lf 14026907785) (lf 14026907785)) (node (lf 135801968418983) (lf 1135007169977516086) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929278100447367282850) (lf 882780298319167496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1693419988130267192)) (node (node (lf 319523) (lf 954858784151683102) (lf 319523) (lf 319523)) (node (lf 21475369020) (lf 1080973869248675912) (lf 21475369020) (lf 21475369020)) (node (lf 132506789388457) (lf 1441848) (lf 132506789388457) (lf 132506789388457)) (lf 3326211)) (node (node (lf 97318121824393) (lf 6715425583125804515368) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486246156182241290) (lf 1130531059214909452) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 17114718439) (lf 17181573200) (lf 17114718439) (lf 17114718439)) (lf 3473729))) (node (node (node (lf 1188989884648439812) (lf 3539327) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3691421747) (lf 900815587818078254) (lf 3691421747) (lf 3691421747)) (node (lf 2056415) (lf 1130533262130511942) (lf 2056415) (lf 2056415)) (lf 9150688575524852891828)) (node (node (lf 7748434236364146507923) (lf 139646432993344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 1135007169977778230) (lf 35737953542185) (lf 35737953542185)) (node (lf 16443613413) (lf 11812306956) (lf 16443613413) (lf 16443613413)) (lf 2089211)) (node (node (lf 125906229469349) (lf 1080963973643681822) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 136355548954736) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726091) (lf 1071971072335528016) (lf 15906726091) (lf 15906726091)) (lf 3178773)) (node (node (lf 3154468875) (lf 1116985074618204200) (lf 3154468875) (lf 3154468875)) (node (lf 1513271053890756680) (lf 1130512368188047382) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 141303419363561) (lf 3178833))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 15772000427) (lf 7896107275837910876200) (lf 15772000427) (lf 15772000427)) (node (lf 1712329) (lf 140754333909014) (lf 1712329) (lf 1712329)) (lf 141303419347177)) (node (node (lf 1122439) (lf 117660831105054) (lf 1122439) (lf 1122439)) (node (lf 12282405043) (lf 11677728814) (lf 12282405043) (lf 12282405043)) (node (lf 2056395) (lf 16846028880) (lf 2056395) (lf 2056395)) (lf 66528440377431)) (node (node (lf 5704425477) (lf 1144024269602144328) (lf 5704425477) (lf 5704425477)) (node (lf 11511308769138242404392) (lf 9298276005921082507318) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15369543845) (lf 936845489046421518) (lf 15369543845) (lf 15369543845)) (lf 14020088513050675347516)) (node (node (lf 8412526040113757855906) (lf 524318) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 954873085387358340) (lf 963886874932985940) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 68727060930667) (lf 2097328) (lf 68727060930667) (lf 68727060930667)) (lf 3375389))) (node (node (node (lf 1597579) (lf 3195235) (lf 1597579) (lf 1597579)) (node (lf 130303739125901) (lf 1116985074618466344) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544200348022960848916) (lf 1130531060959739942) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 7986913395)) (node (node (lf 1155085) (lf 94562295316515) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 1080962874132135988) (lf 64325255864341) (lf 64325255864341)) (node (lf 6376054815) (lf 1130533264412213352) (lf 6376054815) (lf 6376054815)) (lf 140204444672215)) (node (node (lf 47832447049751) (lf 1144030862041055299) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056371) (lf 1135023662652096576) (lf 2056371) (lf 2056371)) (node (lf 16577847527) (lf 140749300858916) (lf 16577847527) (lf 16577847527)) (lf 14093884496544902529118)) (node (node (lf 127005338443943) (lf 16912449566) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 9372063014101892137072) (lf 1646665) (lf 1646665)) (node (lf 9298240007368016167084) (lf 1098992666072973368) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3260711))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (node (lf 1360147563759878182) (lf 819749696624312364) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 65426781003799) (lf 138005219508342) (lf 65426781003799) (lf 65426781003799)) (lf 68727597867061)) (node (node (lf 11745222795) (lf 12215148598) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796951) (lf 1080962874132398132) (lf 31339772796951) (lf 31339772796951)) (node (lf 1892581) (lf 1153011673687425032) (lf 1892581) (lf 1892581)) (lf 9372063017957162926262)) (node (node (lf 156134677839884) (lf 819749693805658142) (lf 156134677839884) (lf 156134677839884)) (node (lf 12685058221) (lf 1144052852273938496) (lf 12685058221) (lf 12685058221)) (node (lf 108807751456828358694338600) (lf 1044931881714122790) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 141304291885304)) (node (node (lf 57727112241161) (lf 1117024657037197342) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 1130534357481406472) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194347) (lf 17181474884) (lf 16175194347) (lf 16175194347)) (lf 3424567))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (node (lf 11879702701) (lf 9298122878036193493036) (lf 11879702701) (lf 11879702701)) (node (lf 1007709) (lf 1130512371275055172) (lf 1007709) (lf 1007709)) (lf 139104933028021)) (node (node (lf 1712265) (lf 1597504) (lf 1712265) (lf 1712265)) (node (lf 1107989974220161190) (lf 9298059833138968330294) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7047258149) (lf 1098953083654176776) (lf 7047258149) (lf 7047258149)) (lf 1153058410315284712)) (node (node (lf 1400995) (lf 900818886352863262) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 9372081006510169096264) (lf 680003) (lf 680003)) (node (lf 136905372803241) (lf 135251742343224) (lf 136905372803241) (lf 136905372803241)) (lf 3547567)) (node (node (lf 128104447385737) (lf 9371756729744811786280) (lf 128104447385737) (lf 128104447385737)) (node (lf 13624729743) (lf 138000521609230) (lf 13624729743) (lf 13624729743)) (node (lf 1974385) (lf 135256305746036) (lf 1974385) (lf 1974385)) (lf 3195205)))) (node (node (node (node (lf 548883) (lf 3539287) (lf 548883) (lf 548883)) (node (lf 8633859947400709554314) (lf 9371846801737359360040) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839167571) (lf 16845668388) (lf 5839167571) (lf 5839167571)) (lf 141303419347121)) (node (node (lf 11342520453) (lf 92363272028195) (lf 11342520453) (lf 11342520453)) (node (lf 16308953267) (lf 819754092523339828) (lf 16308953267) (lf 16308953267)) (node (lf 8389402717) (lf 1130537660848177232) (lf 8389402717) (lf 8389402717)) (lf 66528440279095)) (node (node (lf 14295408787) (lf 1335392) (lf 14295408787) (lf 14295408787)) (node (lf 1414197357230571562) (lf 1135017065582231616) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 7047274567) (lf 17181081620) (lf 7047274567) (lf 7047274567)) (lf 141304224719069)) (node (node (lf 1368103) (lf 131948912050206) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1135023662652194900) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 1071986465498316908) (lf 68727060930605) (lf 68727060930605)) (lf 3522845))) (node (node (node (lf 872488965) (lf 3342691) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 9298239969427482083368) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470319253) (lf 1130538757541249062) (lf 134704470319253) (lf 134704470319253)) (lf 16443662547)) (node (node (lf 11610988683) (lf 819754092724666420) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025198314593337364) (lf 109963242962996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2089183) (lf 140753058881640) (lf 2089183) (lf 2089183)) (lf 136905775308983)) (node (node (lf 12282159239) (lf 1117024657037197347) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150015983770) (lf 1117010363385823296) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16577781927) (lf 1062939679261130788) (lf 16577781927) (lf 16577781927)) (lf 140204310257855)) (node (node (lf 127005875364007) (lf 1080980466318344222) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 1130494775062216712) (lf 57729796874311) (lf 57729796874311)) (node (lf 1135039063399366828) (lf 16509747256) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3195253) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221903) (lf 954857684640202796) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104422856248672278) (lf 138001997414456) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 68727329169461)) (node (node (lf 11879440525) (lf 100062001020963) (lf 11879440525) (lf 11879440525)) (node (lf 30239992635415) (lf 9372080995515052818484) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876131) (lf 91268592222216) (lf 1876131) (lf 1876131)) (lf 66528440393785)) (node (node (lf 1279072875734794252) (lf 963864884028997662) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12819292335) (lf 136352864600136) (lf 12819292335) (lf 12819292335)) (node (lf 132506789404873) (lf 8560172046994641551398) (lf 132506789404873) (lf 132506789404873)) (lf 3162371)) (node (node (lf 57728185999369) (lf 1144050653250650142) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044949476249747652) (lf 1130481581190922252) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507192058031) (lf 134153707094086) (lf 132507192058031) (lf 132507192058031)) (lf 3359035))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (node (lf 16174686383) (lf 9298276000423524368428) (lf 16174686383) (lf 16174686383)) (node (lf 1827037) (lf 1130533261996294212) (lf 1827037) (lf 1827037)) (lf 139104664461525)) (node (node (lf 1543675923) (lf 117653516083264) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 8855392018564662329398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564549) (lf 108860778528776) (lf 7852564549) (lf 7852564549)) (lf 140754200477928)) (node (node (lf 88255274378863047984037892) (lf 1135006070465789982) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 14362083414) (lf 1728707) (lf 1728707)) (node (lf 9150666052579048063144) (lf 140750643134532) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260681)) (node (node (lf 8560081976655523119240) (lf 819747497601056808) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 999913480043151502) (lf 1130493676355878932) (lf 999913480043151502) (lf 999913480043151502)) (lf 62129722695761) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 59926403964941) (lf 131952670539816) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916691) (lf 138000521805862) (lf 14295916691) (lf 14295916691)) (lf 132506789224625)) (node (node (lf 13490266249) (lf 13087604776) (lf 13490266249) (lf 13490266249)) (node (lf 31339638579237) (lf 819754094670823476) (lf 31339638579237) (lf 31339638579237)) (node (lf 1024093) (lf 16846225512) (lf 1024093) (lf 1024093)) (lf 69826975162455)) (node (node (lf 14295670933) (lf 16912449571) (lf 14295670933) (lf 14295670933)) (node (lf 1548443) (lf 786496) (lf 1548443) (lf 1548443)) (node (lf 7449927719) (lf 108861718052886) (lf 7449927719) (lf 7449927719)) (lf 9445872513900345131196)) (node (node (lf 56628540153895) (lf 13422362654) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430052551) (lf 1117010363385905238) (lf 14430052551) (lf 14430052551)) (node (lf 139104396091627) (lf 13153894456) (lf 139104396091627) (lf 139104396091627)) (lf 3473695))) (node (node (node (lf 1409392645) (lf 3260777) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 783720899605282860) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 134704470204565) (lf 138001998282822) (lf 134704470204565) (lf 134704470204565)) (lf 9224480056519836713138)) (node (node (lf 25840603750411) (lf 900827139937992756) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702322458773) (lf 9298059832039456702516) (lf 134702322458773) (lf 134702322458773)) (node (lf 193520556818512) (lf 1130538762775740532) (lf 193520556818512) (lf 193520556818512)) (lf 140204310323415)) (node (node (lf 963870385950048390) (lf 900812289282998302) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532541) (lf 136347495694400) (lf 532541) (lf 532541)) (node (lf 66528037642343) (lf 127554355527716) (lf 66528037642343) (lf 66528037642343)) (lf 9445881521099197104318)) (node (node (lf 8486322021408760414342) (lf 1080981565829988382) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120437257) (lf 1130511267736879112) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574823) (lf 140753058463800) (lf 69826572574823) (lf 69826572574823)) (lf 3359023))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 1116987273641459756) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951430) (lf 127553751547960) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139104933028083)) (node (node (lf 1712271) (lf 1116999922186387510) (lf 1712271) (lf 1712271)) (node (lf 11437512781245968695318) (lf 100062001102902) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1990891) (lf 11812274184) (lf 1990891) (lf 1990891)) (lf 13872496543863466164280)) (node (node (lf 157236471259150) (lf 1144008871808172062) (lf 157236471259150) (lf 157236471259150)) (node (lf 175926223011896) (lf 8855401035659521736776) (lf 175926223011896) (lf 175926223011896)) (node (lf 128108608430249) (lf 17181229094) (lf 128108608430249) (lf 128108608430249)) (lf 3227907)) (node (node (lf 97318121824421) (lf 774711501327269928) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044949476249747592) (lf 1130517865075179532) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 17114718443) (lf 127557308317776) (lf 17114718443) (lf 17114718443)) (lf 3375425))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174686377) (lf 819750796135940142) (lf 16174686377) (lf 16174686377)) (node (lf 1810587) (lf 140754334285892) (lf 1810587) (lf 1810587)) (lf 9298276040563618513108)) (node (node (lf 14161191059) (lf 136347495432227) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558569) (lf 9371909859828724056118) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443580645) (lf 8707908112678497615880) (lf 16443580645) (lf 16443580645)) (lf 1040507)) (node (node (lf 95119098552453) (lf 12214255646) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940559313576148996) (lf 16643981408) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9150666052578913616040) (lf 13960085584) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162383)) (node (node (lf 1400875) (lf 11274813480) (lf 1400875) (lf 1400875)) (node (lf 1071978770662473870) (lf 1130494776001740822) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 132507192107241) (lf 3457353)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 11068532865973856059404) (lf 954855486422417448) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8929188018558074372242) (lf 1130512369261789222) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8892402629997261095088)) (node (node (lf 5033287691) (lf 1080971124227833896) (lf 5033287691) (lf 5033287691)) (node (lf 64324987412517) (lf 900818886352961588) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510338135) (lf 16846323828) (lf 6510338135) (lf 6510338135)) (lf 140204444672243)) (node (node (lf 30238650327059) (lf 17047249022) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564827) (lf 17046683712) (lf 1564827) (lf 1564827)) (node (lf 16040927463) (lf 96768029556772) (lf 16040927463) (lf 16040927463)) (lf 2089087)) (node (node (lf 88859811084653856798556166) (lf 14362001438) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503909063) (lf 1135039055815114848) (lf 15503909063) (lf 15503909063)) (node (lf 132507057823917) (lf 13288128568) (lf 132507057823917) (lf 132507057823917)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3244397) (lf 4630683653) (lf 4630683653)) (node (lf 25841409253391) (lf 810742497369554988) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098995421161226388) (lf 138004279984232) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 66528306159669)) (node (node (lf 1171595) (lf 1144013269854871604) (lf 1171595) (lf 1171595)) (node (lf 1098977826827436180) (lf 136351522422836) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 942183) (lf 792723703497785352) (lf 942183) (lf 942183)) (lf 9372063017957968363734)) (node (node (lf 1220745) (lf 1080956277062172702) (lf 1220745) (lf 1220745)) (node (lf 8389107765) (lf 1135039055815114816) (lf 8389107765) (lf 8389107765)) (node (lf 66527500509225) (lf 1153051257985663012) (lf 66527500509225) (lf 66527500509225)) (lf 141304358969585)) (node (node (lf 22542605918217) (lf 131948912312350) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532526851584983048) (lf 1044920334828765192) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 69826438291503) (lf 140753863868472) (lf 69826438291503) (lf 69826438291503)) (lf 3391797))) (node (node (node (lf 1543626759) (lf 3506553) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715651726) (lf 131952938975276) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1108007568553853078) (lf 138005084799032) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139104664576181)) (node (node (lf 1450125) (lf 109964249595968) (lf 1450125) (lf 1450125)) (node (lf 105015642742935) (lf 1144014369366474806) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876069) (lf 891787497708126216) (lf 1876069) (lf 1876069)) (lf 141303956300021)) (node (node (lf 352291) (lf 963865983540641822) (lf 352291) (lf 352291)) (node (lf 21475369016) (lf 1117002666804510792) (lf 21475369016) (lf 21475369016)) (node (lf 136904835899593) (lf 127555160834104) (lf 136904835899593) (lf 136904835899593)) (lf 3416479)) (node (node (lf 128104984289447) (lf 810740296198815784) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925323) (lf 1130533258238197772) (lf 1925323) (lf 1925323)) (node (lf 140203773452463) (lf 134155988795496) (lf 140203773452463) (lf 140203773452463)) (lf 3506497))) (node (node (node (lf 9740205152082650513412) (lf 286750) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7717953587) (lf 11677466670) (lf 7717953587) (lf 7717953587)) (node (lf 1826971) (lf 1130534361642156102) (lf 1826971) (lf 1826971)) (lf 9298262528114529304756)) (node (node (lf 1220629) (lf 13423370312) (lf 1220629) (lf 1220629)) (node (lf 66524816023605) (lf 1144014369366736950) (lf 66524816023605) (lf 66524816023605)) (node (lf 15906676933) (lf 140749300662284) (lf 15906676933) (lf 15906676933)) (lf 2056435)) (node (node (lf 99517413499013) (lf 1116992771199516702) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 138554572243056) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726059) (lf 15570698344) (lf 15906726059) (lf 15906726059)) (lf 3195157)) (node (node (lf 7181033515) (lf 1134999473396121640) (lf 7181033515) (lf 7181033515)) (node (lf 184725470322760) (lf 16845553686) (lf 184725470322760) (lf 184725470322760)) (lf 132507192074417) (lf 3211601))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 286725) (lf 286725)) (node (lf 11745452171) (lf 900812290893873192) (lf 11745452171) (lf 11745452171)) (node (lf 1974481) (lf 1130494776941264932) (lf 1974481) (lf 1974481)) (lf 132507057856721)) (node (node (lf 11342520455) (lf 139651063988254) (lf 11342520455) (lf 11342520455)) (node (lf 12148170899) (lf 963865984212058158) (lf 12148170899) (lf 12148170899)) (node (lf 1663131) (lf 1130531063778312272) (lf 1663131) (lf 1663131)) (lf 66528440377399)) (node (node (lf 5704687637) (lf 14227767331) (lf 5704687637) (lf 5704687637)) (node (lf 499763) (lf 9372080996614564446262) (lf 499763) (lf 499763)) (node (lf 1892455) (lf 11812323342) (lf 1892455) (lf 1892455)) (lf 14020088513050675216444)) (node (node (lf 8412490009117514285188) (lf 116553870213150) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 8855401042256591503444) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129722712109) (lf 1062977067220303976) (lf 62129722712109) (lf 62129722712109)) (lf 3391773))) (node (node (node (lf 1597587) (lf 3228003) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 1134999473396383784) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308438262509879316) (lf 1130533259983028262) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 7852679219)) (node (node (lf 3020005387) (lf 13087637548) (lf 3020005387) (lf 3020005387)) (node (lf 64324987297813) (lf 1116991671687970868) (lf 64324987297813) (lf 64324987297813)) (node (lf 8523603999) (lf 1130534363923857512) (lf 8523603999) (lf 8523603999)) (lf 140204444672183)) (node (node (lf 10256777044238822162438) (lf 1117010363385823299) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1400987) (lf 1144030862041055296) (lf 1400987) (lf 1400987)) (node (lf 16040911047) (lf 891802890870915108) (lf 16040911047) (lf 16040911047)) (lf 141304358953199)) (node (node (lf 100616656707719) (lf 17046683678) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120453701) (lf 1130480481410842632) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080994218402152620) (lf 15570108472) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 1360147563759845390) (lf 9297978762848117375020) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 65426780905495) (lf 17181925552) (lf 65426780905495) (lf 65426780905495)) (lf 66528306044981)) (node (node (lf 11745222791) (lf 954863182198366262) (lf 11745222791) (lf 11745222791)) (node (lf 31339772698647) (lf 1116991671688233012) (lf 31339772698647) (lf 31339772698647)) (node (lf 1925349) (lf 792724803009429512) (lf 1925349) (lf 1925349)) (lf 9372058511608756486326)) (node (node (lf 156136825323532) (lf 900814488306286622) (lf 156136825323532) (lf 156136825323532)) (node (lf 16980091061) (lf 117661166649416) (lf 16980091061) (lf 16980091061)) (node (lf 108807751488355205487591464) (lf 140749300875302) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 141304291885296)) (node (node (lf 31338833158153) (lf 1135039055815114782) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035269) (lf 1098953084124430344) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507192090799) (lf 1153051260133146692) (lf 132507192090799) (lf 132507192090799)) (lf 3178809))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 132503030849709) (lf 1116987273641721900) (lf 132503030849709) (lf 132503030849709)) (node (lf 778323) (lf 1130517868833275972) (lf 778323) (lf 778323)) (lf 136905641205973)) (node (node (lf 14027202697) (lf 116553870237760) (lf 14027202697) (lf 14027202697)) (node (lf 1107989974220161174) (lf 9371846809433940754486) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7852630117) (lf 140746615619592) (lf 7852630117) (lf 7852630117)) (lf 1153058410315284712)) (node (node (lf 1466531) (lf 12080021534) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 14227865684) (lf 1614019) (lf 1614019)) (node (lf 132506789159081) (lf 17181311032) (lf 132506789159081) (lf 132506789159081)) (lf 3383707)) (node (node (lf 128104984289417) (lf 819747495453573160) (lf 128104984289417) (lf 128104984289417)) (node (lf 14966907023) (lf 137998239203342) (lf 14966907023) (lf 14966907023)) (node (lf 62129856946281) (lf 17181868148) (lf 62129856946281) (lf 62129856946281)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 116559507521576) (lf 1417261) (lf 1417261)) (node (lf 7718215763) (lf 1098968477287219236) (lf 7718215763) (lf 7718215763)) (lf 132507057660081)) (node (node (lf 1384585) (lf 92363473551400) (lf 1384585) (lf 1384585)) (node (lf 16308920467) (lf 7379517383576880857140) (lf 16308920467) (lf 16308920467)) (node (lf 794717) (lf 1130538760359821392) (lf 794717) (lf 794717)) (lf 66528440148023)) (node (node (lf 117110136283283) (lf 786499) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564861) (lf 1144024264971190336) (lf 1564861) (lf 1564861)) (node (lf 7047274535) (lf 7305658333195195957270) (lf 7047274535) (lf 7047274535)) (lf 141304224719037)) (node (node (lf 30239724216359) (lf 136347495432222) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736542807803314182) (lf 1144030862041153620) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 68726792429613) (lf 140753327489132) (lf 68726792429613) (lf 68726792429613)) (lf 3359007))) (node (node (node (lf 1409359877) (lf 3178857) (lf 1409359877) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 9372026945722454507560) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134705007206597) (lf 140754334040102) (lf 134705007206597) (lf 134705007206597)) (lf 16443662515)) (node (node (lf 11610988677) (lf 98960341893155) (lf 11610988677) (lf 11610988677)) (node (lf 99517816152213) (lf 7896107282434980642868) (lf 99517816152213) (lf 99517816152213)) (node (lf 1585320401457348688) (lf 140754334580840) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 140204310421719)) (node (node (lf 14429642887) (lf 810740295393411102) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 1135024762163740736) (lf 1548349) (lf 1548349)) (node (lf 15503777959) (lf 140748494667812) (lf 15503777959) (lf 15503777959)) (lf 9445881521099734106334)) (node (node (lf 6715398561535624495238) (lf 1135023662652096542) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453641) (lf 138000521560072) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 2097208) (lf 1957999) (lf 1957999)) (lf 3375405))) (node (node (node (lf 13221666949) (lf 3211639) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971431) (lf 963864884029161516) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 138002668585016) (lf 135804116164807) (lf 135804116164807)) (lf 112434676557187077582389332)) (node (node (lf 1171593) (lf 1080963973643681827) (lf 1171593) (lf 1171593)) (node (lf 65424633258007) (lf 900819985864589366) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925351) (lf 1153012773199069192) (lf 1925351) (lf 1925351)) (lf 66528440295481)) (node (node (lf 52228882882575) (lf 94564442800158) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325175) (lf 139651399532616) (lf 17114325175) (lf 17114325175)) (node (lf 132506789404841) (lf 108862791794726) (lf 132506789404841) (lf 132506789404841)) (lf 3187075)) (node (node (lf 10920940896786378440740) (lf 1144052852273938462) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 936859236700815496) (lf 1130494775330652172) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114734831) (lf 135253218738246) (lf 17114734831) (lf 17114734831)) (lf 3391803))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (node (lf 11879686313) (lf 810743596881182766) (lf 11879686313) (lf 11879686313)) (node (lf 1810643) (lf 1130534361507938372) (lf 1810643) (lf 1810643)) (lf 139104664461493)) (node (node (lf 3422724115) (lf 6442975267) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558581) (lf 963870382258569270) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852564517) (lf 114358336749576) (lf 7852564517) (lf 7852564517)) (lf 140754200461544)) (node (node (lf 88255274414891845003001860) (lf 1144013269854748702) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 131955757547606) (lf 1613893) (lf 1613893)) (node (lf 8855486620552901755048) (lf 936857585956028486) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293449)) (node (node (lf 1044928033423917192) (lf 8855256902879259574312) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1071971074081079438) (lf 137998641856532) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 1657386792662171752) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 136350717116456) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309215443) (lf 91269867438118) (lf 16309215443) (lf 16309215443)) (lf 141303419117745)) (node (node (lf 1006739467) (lf 92365419511843) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579221) (lf 8855256909476329340980) (lf 31339638579221) (lf 31339638579221)) (node (lf 16980353237) (lf 16846258284) (lf 16980353237) (lf 16980353237)) (lf 69826975031351)) (node (node (lf 117110136283269) (lf 16912449603) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056381) (lf 16107044928) (lf 2056381) (lf 2056381)) (node (lf 7986798663) (lf 17181098006) (lf 7986798663) (lf 7986798663)) (lf 9445872513900345000124)) (node (node (lf 30239724199943) (lf 1135017065582231582) (lf 30239724199943) (lf 30239724199943)) (node (lf 15503794375) (lf 1135024762163822678) (lf 15503794375) (lf 15503794375)) (node (lf 132507057873069) (lf 1044942872669356088) (lf 132507057873069) (lf 132507057873069)) (lf 3490079))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 810742495222071340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269653364932) (lf 138002669371472) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2007157)) (node (node (lf 25840603750407) (lf 954862082686738484) (lf 25840603750407) (lf 25840603750407)) (node (lf 846776247694688404) (lf 9371846808334429126708) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 193520556802128) (lf 140754334695542) (lf 193520556802128) (lf 193520556802128)) (lf 140204310323383)) (node (node (lf 1237141) (lf 11274616862) (lf 1237141) (lf 1237141)) (node (lf 8389140541) (lf 138546787385408) (lf 8389140541) (lf 8389140541)) (node (lf 66528037642313) (lf 17181212708) (lf 66528037642313) (lf 66528037642313)) (lf 9408965512754617893054)) (node (node (lf 8486322024707295297670) (lf 1117010363385823262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 1130512367248523272) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856897071) (lf 1099008059235991608) (lf 62129856897071) (lf 62129856897071)) (lf 3162419))) (node (node (node (lf 1543577607) (lf 3408249) (lf 1543577607) (lf 1543577607)) (node (lf 7010555477762724118670) (lf 1135001672419377196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 999917328870719638) (lf 138004279394360) (lf 999917328870719638) (lf 999917328870719638)) (lf 136905641320661)) (node (node (lf 1155209) (lf 1144014369366499382) (lf 1155209) (lf 1155209)) (node (lf 11437512781245968597014) (lf 1080963973643763766) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1925283) (lf 1044931879700856840) (lf 1925283) (lf 1925283)) (lf 1693419988264583224)) (node (node (lf 1288081172555022350) (lf 95661806960670) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 175926223011896) (lf 9298122893429356281928) (lf 175926223011896) (lf 175926223011896)) (node (lf 136905372803301) (lf 1153049059096592422) (lf 136905372803301) (lf 136905372803301)) (lf 3260675)) (node (node (lf 92919941079177) (lf 9297933724652820332584) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044949476249731208) (lf 10403020812) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 140203773485231) (lf 129756331606096) (lf 140203773485231) (lf 140203773485231)) (lf 3408193))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 1080961229026328744) (lf 9150404811357684154414) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1827027) (lf 16845946950) (lf 1827027) (lf 1827027)) (lf 9298276040563618513076)) (node (node (lf 12013723795) (lf 136347495456832) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 1080963973644025910) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638241477) (lf 1153049057083326472) (lf 15638241477) (lf 15638241477)) (lf 1007731)) (node (node (lf 125905692598437) (lf 963870381587218462) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 16912449632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449976939) (lf 1044949474571255888) (lf 7449976939) (lf 7449976939)) (lf 3211535)) (node (node (lf 3154485291) (lf 963862685005905960) (lf 3154485291) (lf 3154485291)) (node (lf 1712209) (lf 138000521674774) (lf 1712209) (lf 1712209)) (lf 141303419363565) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 8855392010868080934952) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 1130517866820010022) (lf 1744981) (lf 1744981)) (lf 9445818464107209818288)) (node (node (lf 9597722763) (lf 1116999921246863400) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412501) (lf 12080119860) (lf 64324987412501) (lf 64324987412501)) (node (lf 8523620447) (lf 16846340214) (lf 8523620447) (lf 8523620447)) (lf 136905775538391)) (node (node (lf 47830836371475) (lf 963886874261880899) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056383) (lf 116554675683392) (lf 2056383) (lf 2056383)) (node (lf 16577798375) (lf 11812503588) (lf 16577798375) (lf 16577798375)) (lf 1720444884832141422)) (node (node (lf 88859811120682653817520134) (lf 786462) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430036103) (lf 1135043453861691488) (lf 14430036103) (lf 14430036103)) (node (lf 139104396091565) (lf 1044943972181000248) (lf 139104396091565) (lf 139104396091565)) (lf 3309861))) (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810471) (lf 9297969755648862617644) (lf 61026049810471) (lf 61026049810471)) (node (lf 9003002017000365523092) (lf 138004548419692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727329415253)) (node (node (lf 11745222791) (lf 100060054945846) (lf 11745222791) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 138550545711156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 843843) (lf 738665109437841416) (lf 843843) (lf 843843)) (lf 9372063017957968363702)) (node (node (lf 10067542152) (lf 1116985074618007582) (lf 10067542152) (lf 10067542152)) (node (lf 499757) (lf 1144046255204073536) (lf 499757) (lf 499757)) (node (lf 108807751488355205487820872) (lf 96768163774502) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 141304224751857)) (node (node (lf 57727112241189) (lf 136347495694366) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 1130531058946473992) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503584177088541573222) (lf 108864805060676) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3424565))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715618958) (lf 954857685445673004) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798001593970114710) (lf 138005219033144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 134706483601589)) (node (node (lf 1712269) (lf 524323) (lf 1712269) (lf 1712269)) (node (lf 135802505322663) (lf 109963377180726) (lf 135802505322663) (lf 135802505322663)) (node (lf 7315726437) (lf 9127264264) (lf 7315726437) (lf 7315726437)) (lf 136905775554793)) (node (node (lf 417827) (lf 95663954444318) (lf 417827) (lf 417827)) (node (lf 565315) (lf 1135017065582428232) (lf 565315) (lf 565315)) (node (lf 136904835899561) (lf 129754184122424) (lf 136904835899561) (lf 136904835899561)) (lf 3449251)) (node (node (lf 128104447402121) (lf 7379508369780556333096) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663115) (lf 1130537656284774412) (lf 1663115) (lf 1663115)) (node (lf 16040911023) (lf 135255500439656) (lf 16040911023) (lf 16040911023)) (lf 3522881))) (node (node (node (lf 9740205152082650513412) (lf 1335326) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3691405331) (lf 95663954591790) (lf 3691405331) (lf 3691405331)) (node (lf 1728715) (lf 1130538759688732742) (lf 1728715) (lf 1728715)) (lf 9298276040562678857908)) (node (node (lf 3556941843) (lf 963880277192015907) (lf 3556941843) (lf 3556941843)) (node (lf 66524279119913) (lf 9150666024534118629430) (lf 66524279119913) (lf 66524279119913)) (node (lf 15906676901) (lf 9395699724) (lf 15906676901) (lf 15906676901)) (lf 2056427)) (node (node (lf 125906229502117) (lf 1135007169977434142) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 139654083887216) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040943819) (lf 15839133804) (lf 16040943819) (lf 16040943819)) (lf 3277077)) (node (node (lf 90068884478223274941366282) (lf 1144006672785080360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 184725470445649) (lf 1130531059885998102) (lf 184725470445649) (lf 184725470445649)) (lf 141303419363537) (lf 3244369))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 548869) (lf 548869)) (node (lf 15772016811) (lf 8855337967672552390696) (lf 15772016811) (lf 15772016811)) (node (lf 16174948553) (lf 138000521789476) (lf 16174948553) (lf 16174948553)) (lf 132507057856689)) (node (node (lf 1122437) (lf 810740295393411107) (lf 1122437) (lf 1122437)) (node (lf 16308936883) (lf 1135002771931267118) (lf 16308936883) (lf 16308936883)) (node (lf 9224371956932425629850) (lf 1130533262801600592) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 69827109511255)) (node (node (lf 10182981059645083369476) (lf 14362001475) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1007677) (lf 13422362688) (lf 1007677) (lf 1007677)) (node (lf 7449944167) (lf 140747018272782) (lf 7449944167) (lf 7449944167)) (lf 14020088513050138345532)) (node (node (lf 8412526037914533249156) (lf 117653516058654) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 1080980466318442580) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68726792478765) (lf 1071984266475061352) (lf 68726792478765) (lf 68726792478765)) (lf 3440925))) (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 1144006672785342504) (lf 130304007577765) (lf 130304007577765)) (node (lf 134704470319301) (lf 1130534359494672422) (lf 134704470319301) (lf 134704470319301)) (lf 111830139851395719213236274)) (node (node (lf 3020005381) (lf 94564442800163) (lf 3020005381) (lf 3020005381)) (node (lf 93089501971846011145191444) (lf 1135006070465888308) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827031) (lf 1130537662458789992) (lf 1827031) (lf 1827031)) (lf 136905775440087)) (node (node (lf 12282159251) (lf 1144031961552699459) (lf 12282159251) (lf 12282159251)) (node (lf 2056363) (lf 117654187327552) (lf 2056363) (lf 2056363)) (node (lf 16040911015) (lf 11006312484) (lf 16040911015) (lf 16040911015)) (lf 141304358953183)) (node (node (lf 127005875314855) (lf 963886874261880862) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259987013) (lf 1130485978969063432) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135039063399415980) (lf 15972810808) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 97318524477583) (lf 9371765739143089799212) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104422856248672326) (lf 138001863180344) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 66528305913909)) (node (node (lf 9597722761) (lf 963870381587324982) (lf 9597722761) (lf 9597722761)) (node (lf 65424767508519) (lf 1135006070466150452) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990885) (lf 747672308692598792) (lf 1990885) (lf 1990885)) (lf 2039929)) (node (node (lf 156136825651220) (lf 11543085086) (lf 156136825651220) (lf 156136825651220)) (node (lf 16980091053) (lf 13422559304) (lf 16980091053) (lf 16980091053)) (node (lf 108807751488355205353373736) (lf 11140530214) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 141304291852528)) (node (node (lf 57728185999397) (lf 1144046255204073502) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455598217) (lf 1130538755527983112) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735783) (lf 114362497499206) (lf 140203907735783) (lf 140203907735783)) (lf 3211577))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (node (lf 11879702697) (lf 1135001672419639340) (lf 11879702697) (lf 11879702697)) (node (lf 1007711) (lf 16845930564) (lf 1007711) (lf 1007711)) (lf 136905641205941)) (node (node (lf 1712305) (lf 116561319460928) (lf 1712305) (lf 1712305)) (node (lf 1107986125593821334) (lf 12214599734) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7315693637) (lf 107761266884616) (lf 7315693637) (lf 7315693637)) (lf 140754200477940)) (node (node (lf 1351717) (lf 98962489376798) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 131955623329876) (lf 1630403) (lf 1630403)) (node (lf 136904835670185) (lf 936856486444400708) (lf 136904835670185) (lf 136904835670185)) (lf 3178761)) (node (node (lf 792726454291169416) (lf 7379517376979811090472) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040648847) (lf 16845488142) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946257) (lf 1153051262549065832) (lf 62129856946257) (lf 62129856946257)) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 117659019165736) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 1130537657895387172) (lf 14430150867) (lf 14430150867)) (lf 141303419314385)) (node (node (lf 1646729) (lf 900827139132686376) (lf 1646729) (lf 1646729)) (node (lf 8929043885775664726162) (lf 100067638165556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369941) (lf 140754334384208) (lf 8389369941) (lf 8389369941)) (lf 69826975260759)) (node (node (lf 12147925125) (lf 1597536) (lf 12147925125) (lf 12147925125)) (node (lf 1548467) (lf 14227767360) (lf 1548467) (lf 1548467)) (node (lf 7986864231) (lf 11812388886) (lf 7986864231) (lf 7986864231)) (lf 139104664527069)) (node (node (lf 25841275035655) (lf 138546787123230) (lf 25841275035655) (lf 25841275035655)) (node (lf 98531217821732469624815622) (lf 9372026969911710318676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788193594314408036) (lf 140753864360052) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3408159))) (node (node (node (lf 2483101701) (lf 3211625) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 9298275998224501112872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510330671253) (lf 16845766712) (lf 121510330671253) (lf 121510330671253)) (lf 16577880275)) (node (node (lf 94567463469188) (lf 98960543318068) (lf 94567463469188) (lf 94567463469188)) (node (lf 103915996881045) (lf 900818887963639860) (lf 103915996881045) (lf 103915996881045)) (node (lf 193520556818524) (lf 1130537662727225452) (lf 193520556818524) (lf 193520556818524)) (lf 140204310421687)) (node (node (lf 14429905047) (lf 819747494782369822) (lf 14429905047) (lf 14429905047)) (node (lf 4362575925) (lf 1144031961552699456) (lf 4362575925) (lf 4362575925)) (node (lf 9076870068535266164902) (lf 108862657576996) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 9445881521099734106302)) (node (node (lf 8486322024707362447522) (lf 1144030862041055262) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259986953) (lf 85221278416904) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574827) (lf 1062977062656868408) (lf 69826572574827) (lf 69826572574827)) (lf 3391789))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 105015105872015) (lf 94564442964012) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804653068487) (lf 1007672) (lf 135804653068487) (lf 135804653068487)) (lf 112434676557187077582389300)) (node (node (lf 11879440521) (lf 1080963973643788342) (lf 11879440521) (lf 11879440521)) (node (lf 11437233557518980268054) (lf 12214337590) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1990887) (lf 96766150508552) (lf 1990887) (lf 1990887)) (lf 66528306077753)) (node (node (lf 157232243326990) (lf 1116987273641295902) (lf 157232243326990) (lf 157232243326990)) (node (lf 17114325167) (lf 954873078608461896) (lf 17114325167) (lf 17114325167)) (node (lf 136904835915977) (lf 114360350015526) (lf 136904835915977) (lf 136904835915977)) (lf 3195139)) (node (node (lf 10920940896786378440712) (lf 6641602578033813061672) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8560226109437932765320) (lf 138000521592844) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203907735727) (lf 17181491270) (lf 140203907735727) (lf 140203907735727)) (lf 3522875))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (node (lf 132503030833321) (lf 7379517380278345973806) (lf 132503030833321) (lf 132503030833321)) (node (lf 1810635) (lf 1130537660042870852) (lf 1810635) (lf 1810635)) (lf 139104664330421)) (node (node (lf 3422740499) (lf 131948912050211) (lf 3422740499) (lf 3422740499)) (node (lf 31339772813353) (lf 8855401025763917086774) (lf 31339772813353) (lf 31339772813353)) (node (lf 6778560549) (lf 127552476479496) (lf 6778560549) (lf 6778560549)) (lf 2056315)) (node (node (lf 88255274414894044026257412) (lf 100059853537310) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734143692805) (lf 136353804124246) (lf 46734143692805) (lf 46734143692805)) (node (lf 9150634525732254580904) (lf 13288996934) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3326217)) (node (node (lf 1044931881915957384) (lf 9297978760649094119464) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1071978771065159822) (lf 16845537300) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1657386792662138960) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 11068316684945203691532) (lf 138549740404776) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430134419) (lf 137999849816102) (lf 14430134419) (lf 14430134419)) (lf 9445818464107210014928)) (node (node (lf 2885787659) (lf 1080956277062172707) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864371) (lf 9297978767246163886132) (lf 64325255864371) (lf 64325255864371)) (node (lf 16913244372) (lf 16846274670) (lf 16913244372) (lf 16913244372)) (lf 113039213253971786519593014)) (node (node (lf 954862087049461892) (lf 16913031292) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564851) (lf 16643981376) (lf 1564851) (lf 1564851)) (node (lf 7986798631) (lf 792724804888477732) (lf 7986798631) (lf 7986798631)) (lf 9445872513899808129212)) (node (node (lf 56628540203047) (lf 1144024264971190302) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512007) (lf 1144031961552781398) (lf 13490512007) (lf 13490512007)) (node (lf 139104127639725) (lf 1098986069003108408) (lf 139104127639725) (lf 139104127639725)) (lf 3522847))) (node (node (node (lf 4630618117) (lf 3342697) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 7379508371979579588652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990909030104334484) (lf 1441947) (lf 990909030104334484) (lf 990909030104334484)) (lf 68727597867123)) (node (node (lf 1215997189164187654) (lf 963869282075697204) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1098981675319574692) (lf 12080382004) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 843877) (lf 6124994647185017716744) (lf 843877) (lf 843877)) (lf 140204310192311)) (node (node (lf 10134659209) (lf 963862685005709342) (lf 10134659209) (lf 10134659209)) (node (lf 4094074925) (lf 139646433230912) (lf 4094074925) (lf 4094074925)) (node (lf 66528037642281) (lf 8707908128071660404772) (lf 66528037642281) (lf 66528037642281)) (lf 141304359002361)) (node (node (lf 1384489) (lf 1135024762163740702) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 1130517864806744072) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574767) (lf 140753326932024) (lf 69826572574767) (lf 69826572574767)) (lf 3277107))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651750) (lf 1144008871808335916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108007568553951382) (lf 129750627352632) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905641320629)) (node (node (lf 11879424137) (lf 1144021519950659638) (lf 11879424137) (lf 11879424137)) (node (lf 100617327796375) (lf 1116992771199598646) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990819) (lf 140749300629512) (lf 1990819) (lf 1990819)) (lf 1693419988264484920)) (node (node (lf 303139) (lf 11677319198) (lf 303139) (lf 303139)) (node (lf 175926223011896) (lf 9371909869724328706120) (lf 175926223011896) (lf 175926223011896)) (node (lf 132506789388489) (lf 1153051258119880742) (lf 132506789388489) (lf 132506789388489)) (lf 3293443)) (node (node (lf 128104447402149) (lf 783718700582027304) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 16845471756) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 130855843250256) (lf 16040943791) (lf 16040943791)) (lf 3440961))) (node (node (node (lf 1188972292462395396) (lf 3506559) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1466419) (lf 9371765740242601426990) (lf 1466419) (lf 1466419)) (node (lf 1827019) (lf 1130531063107223622) (lf 1827019) (lf 1827019)) (lf 9298276040563618382004)) (node (node (lf 14161207443) (lf 138546787123235) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 1116992771199860790) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638241445) (lf 1153051256106614792) (lf 15638241445) (lf 15638241445)) (lf 2072827)) (node (node (lf 99517145063557) (lf 100062001020958) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953940565910645915652) (lf 17046683744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 1062963873080770640) (lf 16040960235) (lf 16040960235)) (lf 3244303)) (node (node (lf 3020251147) (lf 92365419708456) (lf 3020251147) (lf 3020251147)) (node (lf 62128917192777) (lf 1130511268676403222) (lf 62128917192777) (lf 62128917192777)) (lf 132507192107185) (lf 3244363)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 963862685677174824) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327135043605) (lf 16845684774) (lf 64327135043605) (lf 64327135043605)) (lf 9445818464106941382832)) (node (node (lf 13624270987) (lf 1144006672785104936) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 963869282075672628) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510338079) (lf 2097275) (lf 6510338079) (lf 6510338079)) (lf 136905775538359)) (node (node (lf 30238650327047) (lf 963886881576763476) (lf 30238650327047) (lf 30238650327047)) (node (lf 1466539) (lf 1080980466318344256) (lf 1466539) (lf 1466539)) (node (lf 15638257863) (lf 1044931881579905060) (lf 15638257863) (lf 15638257863)) (lf 1720444884832141406)) (node (node (lf 100617059377319) (lf 16107044894) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503777927) (lf 1144050653250650208) (lf 15503777927) (lf 15503777927)) (node (lf 139104127590573) (lf 140750776483896) (lf 139104127590573) (lf 139104127590573)) (lf 3162407))) (node (node (node (lf 10000343173) (lf 3211631) (lf 10000343173) (lf 10000343173)) (node (lf 61026049777679) (lf 819749694476828716) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653250196) (lf 138004682637422) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 68727329415221)) (node (node (lf 1171591) (lf 900819985864613942) (lf 1171591) (lf 1171591)) (node (lf 1098981675319459988) (lf 954862083492184116) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 942147) (lf 90169080578056) (lf 942147) (lf 942147)) (lf 9372063017957968232630)) (node (node (lf 1269907) (lf 1134999473395925022) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 1135043453861691456) (lf 8389107757) (lf 8389107757)) (node (lf 108807751488355205487820840) (lf 936845490657034278) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 1157564759124410608)) (node (node (lf 31338833174537) (lf 138546787385374) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147973) (lf 1062924287105400840) (lf 128106595147973) (lf 128106595147973)) (node (lf 13503521126143666995246) (lf 114362363281476) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3359031))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 8855392013067104190508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 778333) (lf 17180876856) (lf 778333) (lf 778333)) (lf 139104933028069)) (node (node (lf 14027202701) (lf 1335360) (lf 14027202701) (lf 14027202701)) (node (lf 135801968320663) (lf 7896107283534492270646) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852597349) (lf 1044909887320424456) (lf 7852597349) (lf 7852597349)) (lf 141303956300009)) (node (node (lf 1351843) (lf 819754091852234782) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 9372026963314640552008) (lf 581699) (lf 581699)) (node (lf 128108474212521) (lf 130853695766584) (lf 128108474212521) (lf 128108474212521)) (lf 3482023)) (node (node (lf 97318121808009) (lf 810740298346299432) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772246155) (lf 1130538755796418572) (lf 15772246155) (lf 15772246155)) (node (lf 17114718383) (lf 17181769832) (lf 17114718383) (lf 17114718383)) (lf 3547567))) (node (node (node (lf 1188989886728839174) (lf 548894) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 7717969971) (lf 1116988373153087534) (lf 7717969971) (lf 7717969971)) (node (lf 2056403) (lf 140750776918086) (lf 2056403) (lf 2056403)) (lf 2023543)) (node (node (lf 5704425491) (lf 963880277192015939) (lf 5704425491) (lf 5704425491)) (node (lf 66524816023593) (lf 9298239977124063477814) (lf 66524816023593) (lf 66524816023593)) (node (lf 16443547845) (lf 140746884055052) (lf 16443547845) (lf 16443547845)) (lf 2072701)) (node (node (lf 125905692565637) (lf 1144014369366392862) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 138555109113976) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224444023324234301610) (lf 15973351534) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211543)) (node (node (lf 11745468587) (lf 109962437656616) (lf 11745468587) (lf 11745468587)) (node (lf 1513271053890756680) (lf 1130537656955863062) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 141303419363505) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p27151 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8da78ec46f07dd3bae02183671dd53c6e2e8861a9e33179429e4f1789f63be270ac34b1c291e9e3e887a69dfb070477e4373806e0dca786c5231e193c562bb8de89e2712a473f4ea583821b3403f8e599d4a150a16fc16105be3962788c47d08b920064328800885f1eac1a94429885e10a21bac35d06e93c3e0ac819c9dfb05642868efc9e1b1c9435d41b580da058416f81b49e17142c1c64f098186009a76fc50b1dbd3c1e2bc84869e0b38cc7614f038bbe39fa1f2c3e5090d3a161b3806f08a20e8234cc1bf00ae145c36586989073127474243f190be20e21f6c3ed08ee0fc23cfc1bf058e1e7c03f477390ba1dca3e5c8710f960c2a780c4f10aee17cc2d24eff896e0e32721c2c51dd921460b08e428d3301fc311869910a21e9a21fc6ab05cd10ee21d846d087d0e1e1b283868fdb11f423b84528fc71f8c42f80630fd93bf6162819c9df711f42294ef986ca01241c24ef7847216fa03fc15900fd3ba62ba85909dcf3b9c3f747eb9bc63ba43f54ef58a220e32421c69b09b11db616c82dd065516f63b688430b793bce1df856c90a31f44428482390be208c26041b382c206ca758c51f077e13d42b748439022210a3f6c7ed1bc502060ac805700ff145c758400180fe00040404ef18f0a1e3a777c20706553bb60ac851903393bae27f8384906f20dc3d3445b88b601f2774c85d0ece01f2773c8110f493b9626985e09dc713742a14ee18a863b7e1c68edd9d3620b276dc4d30ce5116e3b787d10fe20e3222cc45908ea116a76cc40f08ad38261b28e0880070154092800300f93b5e018807c906f1f4441b853e9dab1454222838e9da73b0c02c883500fa0ba6408876c85cf0b9c18b82e88073055c01c4ed182b20b1c0e0819d1d4a15123bbc84f0eed3b3e0ac81bf03363a9c03e478190821e0215fc177022a0aee15f830f05753b36379849d0e3e3b2e6fb81509d93129c1c984529c8701c47214ec7895617343964e4f869e393a51ec335065e0cc451e4ec588e211ac1a687308cfb1a9473d4677893e3a2a2d5c67d098e19da2d3c5ab098a169a3d8c869108e1ec2761c50b0a853b062818188885310a42434ebf8c5219d26bcc34b05c135de26184c50bc105ae0ab8035042a05aa361ce27065618c414746bf8d7e133c3614d759aee35e42f28d749d7b05840dac52b03693aee43c87cf86161f7c3e74eb985a621d43e1c8590f853ade35e86bb05be115275ac4110c65212e42f884a9d033a046bd4eb382c608040134eb1858e067200ec01d09b1378e28c838d86be0e326d5cde30d9e36aa757c35f00c60e3a756c28306553aae3658da49d53058429384d89d4f38143b3479b8f36217c3b44ea59c0a20b2751ce9b0ff121be3f5885d0ecd1ffe43788710ffd2fc662d829f17e1200e42c88029d43136437d862f090d218e28d856a82df055c71c816e8eb7218c3ad8e9f902a12ba433c33306ad215e43386d50ebb1d7442b4e9d86ba0dca74dc85d0fd53a660ab816a8e071bc43814e978de20cec3814e9586ba13841d8837280730a7c271803902d91e7e180879f10ba1f12749c66f0e293a2e74584ae9d231be425486b70e613a3e335865909b13a362588e8b86b23a2640d881d0fb53a1e37b84950cc21c62404c44b10121e423a8c3db0dfa12ac2e98733063215fa38bc6f70e2a1c5c31484f909b11d3e00687510e9d3a1625887211d0737d44094e819ab21b346c04e7f869e1cd273ec4f703ae15b273dc34d0e5d39e6279856a9cef0a2c1954e758cd21ba2739c28305c539c619a83589cdf39943e347358df21cd23e4c8410f910e261b283889cdb13d41c04e6b89f60e023bdc85f0ef539a6732882e9ccf140c02783848fcf20443f34e6590be1e6a050c1410141398e292852d04ad39860b980269cab0084099478d9caa1e3272fc5ad04b51d963c687651cbb204c2584e5b8df206d4293852b0e69396629581b29caf05840da4e5590e2204a729c10b0222009a728ce3d0961393e37c84ab0bbe1cca726c1610a5a06d2725cb710e722dd23bec8410ef920ee427883a9c9318a43394e478dee1c5a722c85f0fc5390e29681b29c83204c403c871100d38fe3c288148f5f21943d74e3d9bfe205271dc80710e22182404c75d101138e63f388110f3938de2b383d49c6b1ef442c87868e5f1be43974e338fc6217c4174e318c860cec3824e2f8f7a2164433457383fe095a2b8c571098615ca716c76110d5211605185811c491d7e3af88449c2f0cf470b4e2b9bea2182714cdff1c430ce4710425f85d60c7c12f4e2782c605941954e2583fe08ca711c5370bdd382e3788e0a9c431bc424986430e091eae3ea878590ca1e123a6ce0d06a907f63a687ab03f9387e0b8834304591eee43287ba9c3b0da41b584869c37102c2254e1981f618d421c4e178926162c3834e158506384e0ff83430655384624981469c1f1bc417d864306aa1c0c706cdff0fa9382e24987049c1313fc1c34e078f32381642e879e9c0721e43eec3550ec71d8c3ee48218e9a208426047b390e21eca700c40f087137fe43288629bfb0d640a98dfb8fa637e6438878c9bef21dc3cac81d0f2937d6438886e9be70d0c1174df186b237be43788710fa51e263ed81490ec31d843c44ded891a0ccc0a344b5893e0542259c4b508be12ca6f5c57f064a121a6f4c3db07d1) (q (ReplayFast.packedGroup 6 0x3e6210dc1f5043538be3258e2ea007101480150058e76173c33e50038ba203041f750018ac607c27ffc3dd017602827fec1a91af13fee3ab87f69ff31abc35a8ff78b36165426c4ff589423ef27f9c6351c153fc619d864b0e093fbe25687d110b53fb60b8828505691ffe2058687084a1ffc38f4fe3815a3f8a7f5c1ff04c603042ef834f04b53fa617c83549fcf0a0c0b882b49fcb16dc3904fe38156009a7f0c26d1fbf05c40f34fdd85060ae27edc4fb070d3f663a687049faf19fc08c82e69fab12947cc4fd386aa3f4670687069f9f044c21c4fcd83160b42717c33b1c5e1c127e5c7c30f213f260d78e4d0bb20fb27e3c527035d3f166fa87209f87104c07c4fc18376350a7dfc0bd04a920163c588049f7b1a1c38f4fbb8682124c2c087069f7305c47da8fb78e1208ba7dac171056d3ece20784549f630e6c26c4faf8c6a0ae27d6c18d05a13eae03480269f5316747234fa78fa212b27d2c71f1bee054a717ce2f05553e8e4398dff0fbd3e8618f822e9f3f123c32087049f3b19047054f9b8d2a1c7a7ccc6890e3d3e5e13c87ca9f2b04140a54f938a4206ba7c8c50103053e3e21a804d0fe13e3602581809f17046433f82e49a1b067c12a4cc989ee060a65cc1830302130c00781b0996f343465c806300c232da65ccd0d1992017c65c4d0d80aa015c02c8d0c9f1313dc7c3c04103093b4e1e18ed29de713d47794e6f82da0a8473740f181e20a3a129c06904a50dd620f83749bd701a46f54f858f961eb410d4f6d8a063db27c1c1d7030d3e06316828e9eff1f241804f498a06013c7a44f7d836238540d94f7b85d201da7bcc04b0a020acc0c34f778a06013c1c44f758faa0d5a7b9c20b06553dc626984c50cf13dbe1de8e669edb013c1c34f6b89ea0f1477c4e09809a38227a5c1d71e950f961f183e482db0a840b64f6989e61b842b4416d89da05b21c6c3a907193d9e2778e9c9ecb184c1e2856c9ec7044c15c4f6185060b92737ce6f06013d7e11c884090df14b40d845118a220164015838d10de01e27aec74b0ee202a27adc05f058a3c3a7acc3a700c23b827abc501030d3d56141834b05c93d4e1a18e249ea3044c7004f4f825203e27a6c4f703093c8e79187989e97148427b8f49836606c40c38e1503093d1e28181869e8b184c2b64f438a0606127a0c22503093c1602081809d9f13847828ef484a7094c2938e569bd7094c6f54eb79d6e3bd23fdc813095d00de01b87fa8f6f12bc3db88148ff70fec3fd87f91c8a3a6c7674f3f85060ad279ec52b03613cee21982b69e730a2c2744f37840e136279ac25b063e081401380f91e6711d423e83ee9e6311ec24283ea9e5f10cc1c44ee18a1613847704f2d8dbe348a795c34d06553ca63c28dec9e4f13742f5853c9dfb017c77e4f25905a3c8e74d8de29dff137c36785429deb00dc74a437589d60dd2775c7c900193a4e01987538ea602da718c2c51d25346e3bd877e8eef38c468d47538eee1d4a773c1d900ca385a2a3c7fd0fc915161c2838309fe10e225bc547096e151276ac0950e9d38262198e08908f1b344234ed380ce217a768c4f50709097e1a5825e9d9f3bfc74e4eb79c663a92755c7d306ad3a9627085409d27378c72dcee71d81390e37686290dd5066e0cd8de28fe313ec1c247a788ea11f41f5419b8fe21e9c0cd4e319a3e070468b4e17849237ae29381b090bb11ac42e48718efa0032432c52d0741217e28f83a090bb11bc1f54859891a12ba427c52b1d6d21261e08eea908f1434768484180ae3b3a415c3af1da50dce1ae837290531434752479f80ae1e7a413c1611cb5209637e8dea8d330b1c34c481d86be3b5240dc0631c8520463648eaa901f1bdc749416d82ae05b21b8c35d06e10dde1ae8376871f0d7c1c7419b82b2066a38ec6f30e391c8e37987228e3f1bcc38f480d8de2385a3efc6f11c611c16378870487230d7c1c847078de21c1a390c6f30e411e5e3ef87968f171f7c3c547d1903a206a3acc7d10eb11dbe3e8876e8eaf20443ab47ef90221fba3f9c8470fe51ea642387a88f7b21643de462790ca189a3dbc8650f6d0c2e432830a88d321c423447bf90e21efa3aac8410ea90f6642783d88ffb213c3fe47b590be1ed2140c85d05011d2e42e874a8c4f212431344c1905613023fbc82909811fd641384c08f9b20942604469901a11a23dbc80f08d10f663fb83d88f6b1fd41ec430b8f9a0c2a140c7b505011d563db8280801b1d5400647538ea600323a5c74b00191d5e3ab800c8eb31d640064eed80ba3bd2760c0631dd93ad60af8ec089d31bec75a416b89d205aa763c6f91d8d378e0318de28073071c01c4e6b86ca39aa736c3651cd939f62908e7c81f304fc07c46338df618ca105c16304151cb637c872c8e631be439847338df21cca0d8c161036106be0b081ae8313057c0c4418782be061a0c1c15f030506160af8184835b05840d6438386ca0e0a2bfc6fd0afd1c5637b87148e271bdc38947118dee1c421d0c36707410a3e0b2828e88370dac20d418182be060238cc6f70e31382e1a08e0a870b0d941c2438186ca0e0216fc06d05bd3c0e2558f029d0b14a47424e91869a3a42726c0711c99399e1b28e669e430c7c18c82e29e3f103c2294e598e8e19843a2419d8a1a056472c819c846f01940b081d9048e06c2118c2310622) (ReplayFast.packedGroup 6 0x458633982b8a2bf37ec0a7515d85ea27aa8adc7ab06b145666fd8358a2af1f541ad515585763d0c21d5153823204f28a8c3590faa0d0c7d7514f8cce1ba28a6c5670dd1436e86d8242a1f343e418f8faea1f343e4119514b85063eba8a4c18d05e634f28a3c4ab0e61451617a8976a2870c7c18883251e6d450618f8311056d44fe0bc809303e144f60848026877f0da41df513b850e18ca89cc2b7057244de0258184a26b162c52c5133866a124c898c70721eb43d44364f138d463c4a897c3db0afd44b61428026a2570d0c7098e27050e1362165c2410596053a894c6350579440635a9100a24f18bc360512588fa0fa2891c2572236096a890c5290d81447e02483d49e6f389c79b832aa23b011c7a6511b80d206ca7fcc5cd09560d347fc8734a2330a1c1955117898e130c3605115a1c60af2845c3692115444e0368826a22305f4118510f905a3a6c776510d80920e22885c18d1a89442603281aca20f0c24121510582f608c2881c5db09b1440635784d8a1ff104421a50fd8d4a3c0a87dc0fb0c6a10ea87cc0a3215943de2518152a1eb1d8c1ac50f384de05c485a82b4a1af159486b4f41808e3d02878c12309460542877c0fb087543b6089843aa1d705e40f850e98b5a090a873c4930e0d439626c86a903560b8a871c31f046943861568234a1bf18f441150dd8b163632354c69f0d52136286dc7b30fa5170e2e185c909b1435e13790d6a1b3100430f50d7812643560b881f0a1a7129c1f750d183fe08ba2e2c5c50b96136201bc3a5006d20e63798838a133143484c507780ae41da767c3ab1d9d3ade1d88eb69dc30e9c7704e1b8936386a78cc5071e310e3602c838ca02f0d3480b5037882e40da0d2c08503493ed61a18fb48a230eb42884f6589ea3d92140c15d0501189e37a86268eab05743aa41fd82b607f21ecc36107b11ed61b087b4a16f129438f50af868a42da856c341215d424e25590ac9ecf00f47b34ff183b6424a7dfc2671f7d3e0e2478ff09de7147c779437580760dd274bc4f71f052076030881c9c1f0cd47074dab8e9a3a5a6d4cdab0d921b346d450a589fa4292797c4ff1e5d427e1b3909e9e87013c7a14f8983c63e22432c07110c93ad60278eb4a19f37e46fa84a50e3e054433f811908ad43367338f170459432e3b18e709f5f0d0424987851bfe051c7d78e0aa1930d14089866f057135e60cf8d789f3712847cd50c786620d4a862c4a51bf237d40a882c90e3d430e24e84aea18340c485fc7491c9d2f5e24d885897ab2f5c5ea8486901320240a850bd86320c34136822e90e302540198870a17712bc85cce830e3d34361a58d0c9f9f11ac23a86691f9d42de3318712a16b0c7c1878171045d3eae12b825b013a3eaa7d0c3431f420ada859c34302e23e847da50b1866a3e7a857c493029142b62ec86a10e5942ae0a4878b10da1c1a854c6a30dcd429e2e984d88ecb1d940a94acd869e173c39748438d42210a53cca79031a2b32852c04704560622851c4f920f93cbe0268f2e9e33137478c500f8cae0ae274cc2c5033938e6330871498a713bc629419b80c6066a629c03d18a5007600f801c98a73a7471c8e98833714640cd4c2189c23a7260ac04721452eee26685a4975f013c8074ba9982a2eec5d481c1175d30566108c5303863052610c1cb037e3082849c6070a42424a851c4fd04560612807c227201d428627b861303c215b284fc13f028205840388026a13b02c41f5509b894a054a2a3c5471d39426626e81c30a81425e24983410e0d21be038886ea12b1014074487190e2041a849c4f10ad942463518452a11f132c013508d89f6010c1e38384a1170d9c1f45089825e1aac17250878e6e1c52842c0c101d1420e32986329f4b12947d250819d0a04f283fc76900ed41f62bb8ea8a0f705ec1165079838a01f283bc1bf00f941d626685a8a0e70b1c4ec416f82de3a72838c05500ed3dee7bd879ca0df016403b504d893e4132836c52103610efe1b383f283d70f041df81ea901f12541a2880e9e9314b40388f48a0d7044c09e506986d60d9c22a506789f613e421a5065859e0d5c3e187d6a0c71bf4830c57d090d417e0b1816104a94176102825aa0b716642c984d8a0b3196c33684d8a0af12748038e83095d415634286390da9414e26784c30cf1414671f84b0a09f11f423b8456a09b054c825c78d095d41266fa8df9202a054c2d680b107e53c462538f1107e5411e20784a707263b2422a867f02323b32822c49d093e2642821c0bf073a0fb2800c08d04e6400210dc33104353efe188830d03423efa820c4d30cf540fe2808188a07b1a8c2b186eaa07706840f341a5834a079a81cc5df04b1097635184a90e61096612e831904b140de253812908ad40d606085d104d6096a819c73b0d463b1a818c6a31e05405e35b9016a05f16ac6c7502d823202c40aa502b869e1cca814c355204f37bc38f50258a5606ba811c48b0fbd408620b80f8a03f01a40d6501d83ea0634121501b90a20fb280cc5b72029405e09782e4a02b129439050138a6e36226b0cd5d0e123582808c3dd0141403e27e81849f5f03ec7d74ee5899e3b927c2c1f51f0918c6379868904f23aec38f40f18c6203c242bc8571c15397e0588e5e8f5b1f2c3d68218a01b13f40c1500b8d4a1cc2804c16904320c241545007893a))) (q (q (ReplayFast.packedGroup 6 0x1baa8f0ce1123c138e624a8e38a54310049504e35820a38d2955c28905c908f6379868904794aa617d8356a54f0bb417a8ac4a54b0bec57b52a384261f2a950c5650c414a460f4929103dd4a7e2518b969d771984373421184223aea94ec6290d79477632f87108c8b0d348ee463b8c761914260529b8a3e136294cc6610e214a5e3ea9246a52b4a546865147869a451a94ac31f1af138461a08e10a5270a246bc5291808240fa7e6c67f1f993ae634a8eb91f354a3e07e81010eb11c0e3e7886d0e054a1e27e9286a51b0b5c12a528b85120caa944c65509d14a1e0208186a50b3e2c4308e20a50737e46fa8f8b063e397a940c6ab025e10fc4378458a4ff13cc2b584cf0ce949f62f38706a4f718d43735279825e129c76c527789ea10ea7eac339092204140a34e2f8926041471748458682124c3c28dff215a21143834fa389263e8c7ea52758c8636ea7e5c51d0d893d1e0e48db28f7b013c7a342a78f0e1ef41534e118f0a37fc70882a31c150b4e09184a305a63f2c0a85235866a48d41a942ef85de2a4c17c8ad285df0bbc1798aa0a4e70be46b24e359c6a0aaa332c66509b13d5e119822f008e3d5a938d27115da2bea938cb93173e1a345cb4b938d121a545c951b3a3661f4a937c3310431440e2ea9102a35b05dc8d6526d894a0542935c3450cde125438c52699f161f4a666c1c11999499e1088702a3fb47f4932c4f709e60aea931c39323cb129c8f252618b5a02c412c501ba036096292fc4d3099a1b0292ece030e41496e102901082c7058c0b08256a4973c2492547b18f621c0a92cc4a90e69495e15a92410309495627e85a2a4a7068c12c4eef8dfa3bba928c5d70bba1362927c4f10ad6493626685a2a497096482e81a9004d0b3625290b7059a054288cc6fb2231492602280470575421e1a28663210d43662b290d8a48f0cc41ac52459bf21ecc0a782410232062c1704fb187de0fb41ed8fb0a487242c48780269f1712946fc8df51f15402e1a6900aa4830ad428082b8a47f19fc22e523d856e13f489c523b83d207c40328e56a36737d485b4197821e46ca0cac197032a3fea11ecdf50f7e08f43e552398d4a0b9291bc5610dd948d67068e0aa3f747ec10b52338d6e3d82225c68d0816048c22552318ec221da80bc283202d3dce0e38d42813f120c04f83db1ee548be23f8471086d482628d9208a4471a347e0c40b1013128c4044d1f83fe09841174d178ba6488a65dccbb1a3e3f0466a4cbb9976070c0e48d16906320ec41851fb82ce47ea7fec12b1ff948b666b8d450376348a65dccbb037a3312915c3891eee0124116522983fe0d0c61b832aa44f149c2f0522589561ccc39885d32201488e2ec9058a4430d0c336859f0e25487e290856aa33f19fc08c919ea43b0d04708521b872a0fb290cc4150d3a195c89d52179fee44bc26c4d1182723442765c4a51d964052576caf70d0e2bb290ac13d05661ba27a9c3411ea5484e14182e0a1570d0424990aaa423183c2fc83eca4030d0c900520f975a30bc0e58c3aa41b19cc15b520b8a9a1362904c51d0e69481e08c91f0a40b0e4c25383e8a4070c7c1165125894e4492900c17d09e60ada8ffc5ad07d947f62b588630a3a1cba8fdc0fb056947e628e86bca14f12ac84990a70e6547de2518f9b02463b2a156c2ad065547d609c82e4a3e7080c89751f181f604f28f7c67f0e4537de61b8e148ae707fc12a8573016216b46fb909aa3db3f1c812872e836701940d951eb8a3617828f4c785028937de6fb9014a2570d3c89551e789423f928edc4a7069a1adc8ed501f9f8e407a8f2c7a708a9478e8128e4d035a01b422c501f9c9a407c1f651cd8506464470a86fb23990c261208309059d47863ea8e70a35746ac57c5167a2ce0c7c15e51df866a1c128eec6b70e69476e2e68734a3b31f4c1ad51d78cfe42da8eac59d0e7a42ba8e9c49116c947463ea91cf8f0a051a11ec23d0e3947361418e1506961bf487251cb8cd245528e4c669238f044c15d50e38686438c15a51c59e021bb28e1c5db1cfd44ae2ed85d52255470639b86a51d8a1c528dfc57b041546f61ca83cca377081c8975125a24a11528dcc3db0ba615fa8dbc39307990b2e165846702a546d62518dfc9c3b387438b46d38e3218d436951b382ee0aea8d8c5cd22fd46be39c8b76a35b043c15a51ab944a063454351a98a621b4a8d3c049086d46962b386eca3470e4c1f651a190a211621ccc12d073211628cfcecb216d3e2e85b8f8b02a146762b18618a337417401351998faa0d628cbc1652259397e80a8e5f21353d4e6ff8785092642b438380a30b023d4a8cac3170569464e37e8203065546461a1817d0cce0ada165cdf90f660b2c3e5518f90c221b48c6d0c50fb9462e19a9158a313158437451478d4a451a8c3c2f51ac9459619a9164a30b456c708518382760aea8c0c17d0cce0aea8bfc4ab0e6545f639d867ca2f7048c251917986a645de6fd8150a2d31efc3d9818d05e645a28bac17103d121264248436847b0c2411e82d0a2e743f485f4f09818a3c22709c13f050a384a8b8c2b50c6a03ec8b5c493068245ac0a3516f82f645b608782ba9f93407c7e4516b9c5a382a8aed16b22ba288a8b5c2ff05e62bda8b4cfad061209028b3c2350c1608b28a8c283066a45428b2c3591f5e1f528b1c06d0361) (ReplayFast.packedGroup 6 0x1734139861b0ab2153405f80c1092e12ac845809f104e01ac6f48d4f0d5a13640af81e69a9f12ac1f48485018202fc41380bb21161b040f3844d0a2101ae37c806a813f1564724854d09561734845828326661abc7da83e91bd24cb4242809f22020abc680c16103cd16f620280f304e602446d345139a0237546eb8d4f1ba633b42ba85130386015c01585bd00ed3f266e38dd3075e33b277dc4ab1f923cf41a6873481e703440794cf982be13f488685a887871be499983c290af3bec1f444d392f6261c4b7898d0d1a26344c788571309113626b8047015e009c1a1821f257d0f0e1f28529089a449a079c4050b9a0f0c30d84d31cd602ec05f84ab2116032406680f3099613f427c8d7d004e042415d40f38b9a1014255873b0e7202fc05d83c309a6032406680f31bd2186c61b80b1211616a41a180f719f144361a1822102f644b267cc739262a1cec826897b1ab1106e1a186f90e6a389c7248ff7223208848a040f78df20d347138ff881e7173430d8e6b186e125c255908b0df20f940358735062e0c3418c80f30742105c07b84cb09fa33e207bd10d02be135411685a881e7133c1cd841b01e603dc09e510d874210547fb8673247924ce0e1893289a70f0c269462f89f64432269c40501821ce424b80cd07a6173430d8c370e7212ac37c83e310de0e4c1f2862f0e6a0c3418c83d509f60e2491580130b52134c20d43c38b9a101439c873b0c060f0c89c531b807e44f2963d2491f4202ba89cce6d017602fc255908b0192033489c84cb09ee35f4013810924c944e62b784cf241219cc18b830d063208cc89c4cf99afa009a1e1c5cd080a152c2ab83c319f125ee98e897b127a0bd44974cf9818202fc06684ab07d211f46f481b121160f341c4801509b235fc67c86ad1d9133e61e68389002604cc67c4d7f869a1abc96343c387861cec75880c1017e152c0d883a30c06173403cc71b0bc601e2317c73b0b9a12ac394862f2636106c09392129afb043c02840799afe35f46a08d6919a615d4289803100ae16f403c504ba096214299ac1231e551e363c68150a097476c4324f2b893e34ce82581509a331be41418f2a934f0d6c3ea87db1bfe1f444d38ccb893612ba02fc05f1d3132fe6998cbf037a07246654cbf997e070c68c4d339a6633bc0dd8d5080930d0c024804d22294cce2e684ab23b60d341d086b50e690af618f831105794cc60be84f31f414cbe19981489a874cbc69e8d4303963312997d32f19aa0704667532f838606fc6ad406b80d614a461b844d0741215e3208856a65b1364339815f0575113622683e499f30f3409e810f071114466b78d7f1ae633e42888cd29b4f15946d381f0a657122c4d153298916477a993c48b1631448639a911922414c96713912da25a0caa906c34f1e06483412d53239c1a0d6a75bc23f1afd05960af81651d6d4c8623783e8a63f0cd487a91dea41b0c7c8b04eb789ae132c9064dfda1620cd43a64da79eee0f526d0cd7d19f2085468e49b5893e37f24d3c9a7136a42c44db497b85fe0bcc4bd4cfd9a8e369c67e8da11b4a364c2898eb6a63b24c44c682f712dd250e4a182f5129d4c6e200920522420fa298cc81f262f1d8c1ad5315891612245b451d99bf24762989c47d07e5458615c862924824582988c7d109654c3e24d8446a61b27ec19f89d09cbf37d46fc81ff04c60d2c72f4ef188da18ca08bcfd51de243c200dc01b001e045a332c6550cc9380e7018ff4a617125425587510e22391c747830d0bb21cca94cc49525314c262c587aca60f12547478714a5a304141538fd4a1cf0d043c28dff215a439c05192d0847737e43df87cb029e08ec1675305833e030412a4e2b9c561c1a981c27925d14c0627884f90dc94b4e0d381ee8ceb140433a4abf957e4b4c5634abf8c862afa688c2c51a210bbe17789eb13be0bb44fb52b1a5622b1a97fc2f905fa2cca97ec59f25f7197c389502b895240aa97cc1770116079a97bc27905a53e5619c84911f29441e0c682f7220e3eb297ac49508694a4e0939292a5e719a47b14eb982463ae296ed15302a14a0e1a59282957f190455f4703866e083c15082930e053e0613c92dc85570cbc15540f581ea3e02978c7d3248d4bbe25390ce8a2f144c28b871c80e70e7403952ed866a1c1a975c69d082a114a750c5291d411b5633f86d4a5d307d419b830aa477130c27e923aa33f0d2c0cf84a51af2467c171429b8f5e0c2c14d8218a26b2dd489a8b70a5cf0d1c3298714a5cb0d1c19552e38ab2482a970c56303dd4b7e27e85a0a5bb0ce471a8fd4a5b70d3425592cf0ba61cd2299c5b50a6617ba96cc5970b3e440296bc6a31db14b563528734a5a7191c5c552d18b0208c2967c4ab09b244042ec8734a59b1adc76c52cb908a1f52964c33306a64a9e34491b2a54b4a9455092a715254a9696492a725494b2659982f115a54b1e14582e2a58b09e41544f1d88d63c72961c4190c65419613c9064a5831f743904b939cd214fa576cb9315d941961769064a2af0bb48ab52bf8df60a3419552bd9bf237d472f5231a462050a95dc32f25514abe9578ab6a5730ccc1ac423d84f208f295bc39307a54ad619992b39c42383495452b185da2be2716cfd51c5a3e0a3d5c3590f563f52957cfd516c91f761a0887310f238443ee41e982be05840f452ad8d56)) (q (ReplayFast.packedGroup 6 0x36fa424c59d24d5209e4138dc107523722413c3af076a36f2317c489161d144e0e28d1c8853105c21444d5825e484a269ce6b0c35132e27c8edb0b51121627984f7056d111e34486951655106e6fd9246877f0ccc7454049809e0122086c4af23d2205207bc285026503ce1a290590e31027e23593208123127485d406b9a3a35040dd8cd2808b01140358091011a1734255840507de0f741ed83ed04e60efc07480f7021a027c1f180f281ef1734255840507de0f6c1f68273077e1ce42b2861b07aa144c7f580f681e7044c25585cd077e01c443280f3081e10a41a7919a83d706d4229409180d609cc048410d87c605dc0cb81f10ce219749054091817602fc06080cd0e7201140358091080a12ac2e6908b022607ac1f48de908fa11bc3178439086e07c4338865d0a9a04320f5c3e3022603cc97c81ef004e217c2098428812312ac2e68405211602442b283d507a6186c1bd80f70996009c83581ef024e393207bcc3702e203dc72681ea87c7057c680422382ee07c2086c385002a1362035c0450e7201ac08686110b9a1014255826b04e20fbc237847d104e0fb443780e1022610e431a848d197e134c4f9410d8b9a12ac202806b07de11bc23e83ed008a1cec08682230c36044c42484371e2e03a2111c51f088e15ba086c73b0e72011403585cd095610141f783dd07b611bc23e83ed2116486c1cb810d0c36419c2d483e30b9a12ac20283ef090a0fb423e846f0726043430d83db20ce16a484580f70686023c08980e904464654890410d9d62106a03cc283069a0b82035c0d1080a173403c810d018224cc05880cd00d5132e26584d50b51144627e8f8680d712340354429850a3d3a08ac4c320e9043603c85cd080a02ec05f84ab2116011439d810d07d211f423784470ade482418b830d0c5e044c15a410d8a3e3ac42b784cb0ce210ec08a810c80f3101403c8429011e0f4a214c0cd0b9a101403c86110192144203cc0cd00f10f8e0af8cf90cba3fda03cc39507c602ec05f84ab0b9a101484580450df201e41ea837906f633743058c37085229e40648cfd030a0aea67ec34322ce33e63058c370df2057c8868ff7062e1ca42744cdd8b9a1014068861a94f310b421383e480f3180c39d86111d620e8c2e68405018224cc03c462f9cce18ba424c8490871279632e84e8934f0c5c274493380d23bea413cf430c5f10dc1598434821b043401345bda0ce16a2289c3d506f216a2223c46f08fa19c427a84348837044c21b43c386860ae207bc34301ed0596400842080d741346bd8d411ae6334c1db8932808b1ce439d806b0786059413985cd095610141f783dd07da422c04680e9013e0584038804501e60d3c81a8311241905960b280e10b9a12ac202806b07de0f740b2826b04e2184430583c307da412c1eb87390e76178c20d80db262a111c65f89f3066619dc49a44d386664c7c33b89a2888f3ddc1c593150956422c38d84d312f6111c09e84d782323caa223cf7702be043c08480272086111a269cda519ba351c0e18cfc888f4c54223851309ae16f44d38da709a6127c25788131bf2209c3648d511b8233bc1d98a7888370d34999806f242505962e68405078612ac03583ef07ba0f6c242847d07da422c39c873b0c5e019c67c861b010e27941a180670e721cec09c813b0836059439a8027062e03e24f2c5a9099613f427c89e499f3019c28f856f099613dc27989e5a6360aea317c06b0786173420283ed209612ac1f783dd07b6121484587390e7603a4317861b182a279420d8cbb1d02285220dc59b0e721cec3948529083527962e6861b0b5202bc27c92488c5f180c28f856f09ee13cc96343c38b9a101403583c304e602442b2862f01d10f0e2e6840500d60fb41c98397071612ac39c873b011e0f0c73f87351df60d3467c861104e22792223c3070666134c24f8f2b095e204c6fc880708d2111c526833f1659111e22184469b4f16f4269849f095e204c40a8df91bfe1c146a7cad921e22cb24f2c3d51eee32fc26bc4d706664c3226bd3150b7a269c26b89f50d1a279267cc405011e01ac07485cd19f218be30d862f07a933e6202808f00d6173425583c307da0e5c73f8efb07461cec3018eb100f11e26199844d8f120d621e1c5cd080a01ac1f6921b09560fbc1ee83db0e761ca41e1861104d611324d3d3150b7a134c24f84af102637e44038b11088f111c878840b15a1209e56b90f1165516f633b897b0b7911361cb8efb011e0e4c255908b07aa3ddc22686c1222e18a48b683888b7b19dc4d344d7927a19dc4fc444da42616f4093908f07110f0e394808f080a01ac39c873b01d217341f68393072e486c25583ef07ba0f6c242908b07861b0426b8629089a011415d43c3878604d40228161242516f600a837d22010f0e14186af22c24cb41a18557223e02ba022c045227903ce9998e4c813f4be47ef80ae80d703342e684ab00d61cd41a685bd01e609cc05d80bf0182101484587390e761be404f8de90786180c91d81f102e216a21e1c2730c36153472b8fe103ce05dc0578510813f0c6c13980bf0182125c20283e51c9a027c30181ee813f0c64186861b225e15342ac885f082a059426c406b8e5216f40798273017602fc39c849709561734202908b0e761be40358603186e0f0c6f48cf9019a07c2035c0cd080a) (ReplayFast.packedGroup 6 0xc7c946444f8916466a1e4c5b710710e1e24f8e8c86df1be489541bb8fb6064e3e88858806b0bd41a940158dbe00d400a819303b6354a01fc5191b9d00d636386df0dba48ec00a8035007e06dc1d1851d1b8637946ec83870a3233c46e780311d0a34541628d831cde428469a403f87ea0e1c3284035802a1b7c01a836f1aa500d636f8035037600fc00a838783ca360a0ddc6df0dba37940dd80151a6a07846c141bba4761b7c1d18e851a2a0b1400a81b702de1b1c15084ed07920e1c20e83010f8e1f144258e0503750f260148e6e806b3dac00a86df0792079467d83c9002a079436f836f1a8a0f2400a81e303ca1b7c22780351a45113e1e4801503ca1b7c36e923b036e113c6c786c71a2239ba227c01503c6079479643c987921b7c36e816f247600540db836f1aa637941d183851cce00a469a816d0f3a0ba4014805700ed0f2636f80e719ad0dbe0ed8d82802b1b7c1b78015009a010c28e83c91eca360a1e4c3a3210200fe6788dcf075a376200ac36f002a005c0b7851d074615b491d86dd0dbe0f24328803f0082230c769869d0d56113c2e18fb1019e0aec21d85b31ad60e8c6f28d0b1a6a349c150841f1521230e2d98dce879305bc28e83a30ada184c0c9436f82de14741d1856d0dbe0dbc1e486510c26360a328ccf11b860ecc6ec451999e20ea46e1436f82de147436f83c90a3216cc1b78d828b67370c1d28dd88a331b7c6e7816f1da61aac34e923b0dbe033428e83a30ada1014769844f06ce16cc28c85c28b673ec428cc8c30746349a1e4c16f07460e121b7c3c906dd12ee28c8eae86df07947a241bb8ca212ec7ad416f8dbe360c07084f50dbe370c36f8cf10dbe156c0b78dad0376157427b86dd00620ea43638d351bca39bc1608d268377064c27b86df01c2472a0c9c6df1b0505be2ad8b070aba156c4ff86df0dba156c27b84f102de15749058aab215e36b450482f3032619fc35586a5215e0aec5aa8b6301f64724250833316a21c7c24891cf10e5064e57190af151905be1b7855d09ea13c427b855b09b61b7436f8b09160e23f40c989dd02de0bcc546419391fa1b7c36e855b09ee13c427a855d06de2c1c19a84db0cfe06ec17c81931b3236ec6db8d2d06ba18fc2c181571fd23d9c3e987e11bea20842d9871c8377279c1768d991b6e34b42c58c52832723f41b786df0a3a1b742ad84f709e213d42ae8b0709b60be46b28d991b7636dc696835d0c7e160c0ab8f670fc23a6c41088ff1a92064c0dd844114bd23fe88d8851204a341c6cf82491dda36e20ddc1bb0a3233947698d9e91fb156c3528b4d0cfe1b7c36e84db0ab613dc27884f50aba0dbc5848b070d561a94556833516a6280c47e88ff05f23fa46cc8dbb1b6e34b43e9863f0b0637d47b3871d0fc216cc4104b538ab62c1c33f8a5a955b2ad452d8aac96132c24583416f9b3236dc696858b007a05ba584c2bb01f62b7e19a918494bf297c35586a516ad297e56f86a315c9296e25090271ce10dbe2ae84f10aaa13dc2ad86dd0dbe19fc52d8b7b23d20aec07d923b06de281c58482f315c21aac3528b53242e2d7a1b7c6df09ea370c1b7923b23d21b7c36e855b09ee157428e8a5f0d560a0c15b91d91b9e472c1d28d8301ca376252fcd35239606e40d98d5286df297c1b7923b0dba13dc36f855b0aaa15745c28cf107522e3c4f68d279b9e3a144288d15058a354a5c7c6c7058237947378d34970b1b7427b918323d1297e36f86dd09ee1554278855d14b62dec8f4923b24920cd415d80fb0cfe472450e849305e62bac35586a505062e145c791910942297c6938de10e3e08544398785029549268e48b1ea4771b7c6d6521789421c7c439920d8f0a48728f4c5551572155458a86df23d2482e17c8daca3d315742aa8a129a4f13dc69a4a5ba15e44b458a8a1314b60be455c4a5b9a4e2ae40b48a5aa3b30c341878e8510ca0b825bdc55516f53a0e24f84b11d0642da6d3c49d1b4d355e03281b09a7736dc69d81b91aad472e6d68d35038a33c26d5c32f0b1636aa783d0670b421bf478351bb8a6e0bdc36c519b866a430c0488815103e37fc3b191df0d960d5a8cac2831ec53f4619a858b1fa2491a67cc2fb19f145b698887daa2cf153430d51618e7a4a6289ec32f05f6380a89cc339028d36766ce83ec8897128c2254cdd86663372896c34725f9030e061925aa24f0a3496145d78bae46ea79ad05f1e693eae0b18faaa093129482447ff89421ffa7dcc3431f71402619b9008a11f0ccc8474d47893a351c2574857894e215a890c8271f92447e67383b119dd34166828eb79d6e350288cc33f0e09443e19e8148a21b044c8e550bb959e43c45884cdd867a33726bec17b1af942e600c800f015d423e2178148a117476484d4429821210a283ac49d093e126c4dc504b88f20faa7e2c86507d93e9e23c848307dd051605181449e9f129c22a4f2988ea4c4a037c06f07413c5e3c684b09df714b426c4d9da1a60e8266dc2df08a5336666c83a719b536566ca83a91b390e0e8878f18809301241c14edb89b2080c90b4e81893a34026fdc47d08de10e26f4c33d028d375e24683be9bab3e9c43b4da7a17212c26d2c3331aa30d6479487d49a8f3f144094d0186663a3267ec317061a0ada67cd31909650fa623c848307d133761a08a5493cb0a1c4f24a79876a)))) (q (q (ReplayFast.packedGroup 6 0xb1c46b88d30d0e0aca181c3030dbe3282181c6fb0df20b1635d812f0d790ace72d84ba833b00ac4618bbd03c22eb203bc6fd0df60d9c94d402b8a8e00ac461853103de06dc159807700b23b841d7850b033a0b1425b419d875e016476f4077856600ac461853103de314400081b702be01dc60c8c6300ae14340ce80811c0a20b418183b718ca0f846368a5b18d601fe306807e8607143442382c59dc6178c03f8c6a833b318c37d86f918e2018422885291d0a136c36283a30582067203bc1b705660ed4270807705d220d41c88c1e80ef06dc03b8c1e856700ac62886fb0dee1b1c3678c9b0a0219cc33a82b3245d01de02b82c480c31bf4241832908f211c46388c6306ce3a82015cc5100c2151c03b802b03371b3c64d402b98a2230c29881ef00c2151c03b83af036e307c181802b071e137426f8caf033641da1c7c02b105501de03b84331eed0c0e461853103de0c0c3e286f709ba137c5ee8caf044a0452181c1b700c2151c60f83af1e4a0e4203bc077183d066e174807f106a178c25b4077875e01640db87eb005a2fba030c7c50a0a140c1b288c30a6207bc62881b70dfa120c1948479063a11c437c832302be01845d58bb502b23a8429282e3178e2f0c36682c7071e2f2403b807f1602233c5e084dd0aea296c41788230d1e0e6c57740778f8a141446181b704de182c75a8bc10522296c7bf883280c3230c29881ef00c201dc63c807f0c16320203bc06118a2230c29881ef0a060d9437e8483065211e4238815f1d423254113807f1d6a182c1488a09185a1e7c65a4061836e3144461853103de018463a87c508f2140c0af836508e21bf424183291d4213742828c9d183e1b3441b808080c3178c03f836d0b46179464a40038dfa1be42f0823903350006628806100020784649400180c2000c0008c1f060601fc36685090a8e06dc02b80810f4a3814174882d14b61e7c1488077058a31aa03bc07f036e3ad41128bdb005601da181c6cd0a8e06dc2f1826f060612dc1db83b5075e1f2429f8c650c2a31ca29fc53f1d691f2660e8c191ede306a181c6cd105a20cc41a8e050f920ba40408bf300aa0b2418082c505223ad460c4001800601842a381b700020c0c40dcc270bfe30b2181c30300ae211c1da881a8a7f0a443cf4001860601fc29f84dd0002309229fc6cd0a1214fc4168e05103a0edc0408841184d207660f805710510c0e36685090bc601fc0008c2517e6309c26e85eb00aa21042a1882d106a3a6c174881d058a0c0a420c3b5075e0c0e3d18c1a80ff1bf437b83028003015c03f87a505d2000402b807f0f4a0ba4162881b875e168a3d1c5250f8a280a2d1cc7518ce325c29287c48a8f230c5dc438f8dfa1bdc2f185e517820c0e113925480fb0f845e1400380c20784191831d05c2230c0db80031772307c03e852919390b161da8ed680fb015c1b386fd0df61be40af87c509b2136c280807d19260c0c16286c48607300465986cf1d310b1602b86fb08f21be423f84570d7a1b1c74c8bfa80fb324c1da8c66800701840f08323063a0b8446181b706061f145568cb70df61be403e8003177a2eac5e38bb3058a1af427086c70339000e03e80030a8d01f637d86f917fa30045fc8bf70f3a1b1435e84410d8e0e3c76e85b280070b14001881b1dfa31da001c6fb0df21e8c3d2878105d2000c03e844100621b1463845478df61be46118c1b1856306435e84e100621b1c4154303983e230c03081e1036e0c0c2918ca9178e300463e83af1dfa1e941748000860714144618cb700c20784191831d05c206dc37c852f06060b145d38bfd17f20ebc2a386bf1dbe23222a3c47908fe1152181c47908fe11540db85051e1e381441687a30f92130c0f088c30dfa1bdc37c86bf0d8e31d4181823904c209a42d188410a8e2ef45e18bc114b713742f2853e9083141446181b710822ef47718bc09083130c282884114b60c02181c6f90d7e1b1c0db85051e1e381441687a505d21e8c3e487810986078446188c90606178c13787ef14dd151e46181b7075e0c042a382911d6929be46181b7096e2ef4180807d14b70a44014818891932e9c5fe83af1dfe300c36d8bfe86070c0c1d18e3086071be435f86c70dee23245378bc3194a0ebc001830315c6296c5724a6f8df229bc3f78ae494df16dc3f78ae0919329bc3f7cc93075e2ee2030c323063a0b8446181b708f211fc0af81ef09ee2a4446485050aa2153428d851f08ba327465b831d06460b846178c33064e0c7412b86f900c22fcc61382c9088a29c457985b715dd018603f87a50fde01845fa4a7194ea29c43438a769193057c191831d05c2230c0f784f715221bf437d87c509b20d9c191831d05c22ab4584856718a2307c1b3847908fe11745fd86f9058a235c46488d30d0e3272584c47908fe0d9c22e8323063a0b8437c88c11202240c34a8c5d18560b146004aad977231d41d48c6695231bf437d84790df21474362906909b1297e63383b11905282663086cd1969280e1f08c6493cf31d41d38c6691ff1b3462848fd87820e12461c1df18711f1e2928c3e8f8b1bf437d815f06ca140c26c479d8a16143460d4651992a4234641454798ee31a41d48bbc87ff139c2a383fe8b6713841d38ec2872314342a1406180c211141c845198dba3afa11dc32f04f20d4c11d87d289db) (q (ReplayFast.packedGroup 6 0x18c1c582370bf2323a11bc6fd0a36120c23c86f90bc20fac1258c34806f018c1c580010dfa120c37d84790df2057c1c6803709ee146c26c80171e9a08dc2f083eb1bd6092c18e86f9123615cc44042378bf617e46224037871a319c0318037046e30ec28e8ca309ce0dd41248c230706032c28a8bd8846f00dc031838b06ea08dc1e58b48846f0e3401b82370492018c28e80030716120c23c85eb184a070c5e080cf07d508de03180370a3a0e34633838b06ea000411b8deb0b423bd43f087e51d361ff46f183fb0bd6309201bc38d00c6000401b8547182a00ac5ec854d0b422f2a2a3c38d0a8e17fc61d838d0a8e17fc01b80630716120c23c83eb0b4300046f58bcf1826000c0e180c71759151e01b838d0006018c1c58001090611e431083910a8e15342d080cb179a070c0678ba48b432f840e08be48a9b0e2c24184792139151e1c5848308f22f6402ec0cb07d500de2f1838d18ce000c031838b06ea0004241847900ba151c3108391006e328c61184e70a2b1f8c1b9403788f2120c000838b00c60e341c88c67006e3bd4722882f18ce1384285837517d2033c28a45478bc600dc00085ff18762f8c6f58c13038230ba02ec38d0bea00ac622403780ba00da28ec6fd0dee4b7a1c6c38b00c60fa21c1c38b046f120c825402b8dfa1bdc27e802a8007018c11b86fd0dee000c63584fd0b420e0c2fa8c7280070dd400089ff00060e321c8cdeb07d5000e11b806306ea000437e86fb02be13dc1c8800318e2147444984d887230e2c37e86fb111e136416fc51b07d1000e27b8063046e31941ba80010dfa1bec0af854705be0e442f38c6d1862146c124800318310b7e000838b05bd151e1c58c730bf20fa21c8c54711360e4451445478ac2152c44e84d885bf19fc23c86f908fe114c2a6423786be0dd400086fd0df61bdc37c815f046e00ec16f84e70a8e13dc2d989ff142e224c4488a191d3a13643f085050a9e146c28e854b142a284c2f3858319621a0441045b380c6320a2a3c2df046e00ec07d806306ea0004238847f0b66140421e86050a8e17f464545479d2a38cc2a34605994e17f620f8a0c8b670b7c27382370076018c1af837500021bf437d86f70df2057c30285b3190a285c449889114323a74509858309b21f842f385051c0a32944108ea90a46308c65486911d8116ce30282df000216cc2f58a128b67142c16f84e7046e00ec031835f06ea000437e86fb0dee1be40af86131e8217f45e985e506e6322450b8893112228643f08e450b06136441788210a4616cc3408c8c8c27018c61a460585be139c11b803b00c60dd42f186050a1615044178e451d2a320a302c5e305be139c11b803b00c60e2c1ba80010df6057c4ff88931d3a0f3c3f28041107606141068ee90b8632922fec4e70a1615044178e451d2a0dcc5e942df80c6320c1ba800102be0b7c280819d0d8e17f437e86fb0dee325464985a10a92158444784d88bfb0004241847908e211fc767858f992a30545ea42df846e03ec917806307160dd400082df0a620f2c500841f19350b7e11b80fb245e0004506841f05be329a2a6ca190d0e283a11bc00108e211fc5f78f79086a08da2a3c50b0bd63a921c6c06307160f2a11bc001046e28321c1c38b07d10b7e62d800111261bf437d831d0646057c27b84d90a4214741718c2919660b1c4f442378002018c37b8a17091e1be450c889306ea27fc1c586fd0df611e423f815f079613dc26c854f0a3a285422986410ffe283a0cec5010a8d018e1ba800100c615342c78c6718a23274367819d039607045dc8c1f187214ac03f8ee7046e325464b838317cd067662886cf193a142c77f882f105a39147028e9b033a0e345f78bb90bfa307c16f8f5917f5180644b90df143917f677e85fc8b231804124438d8a160e322a6c063193a326c28085470db6328228ac54d0a81018e0318c390c2a3282031cc670b1e145464b84e106ea000462888ff0c0a16cc4168e9b00c6307c6f5859080c7018c4144605838230e41248c1e8bfb04dc5fd45a3984619fc18e832318aa0b8c0df82c713d916461ba8f0b00ba2f9a124c6fd0df20924913454d9792070c616453f8d8e1b242a38c9a8a2b15342c788ff18ce138428a867f0a7e0d7c1ba8c950bca15d478c882d0b22326c3748623125620822c8c3750b1e23fc64a8f19105e391463384e100023de45f7803b1d39163e29f8c928a9b01fc61c453f8a7e30e2040c1bf0101151e00086fb0dee3de491786728a7f184c37b86f90e8a32821c8c54f09b10dd61d183750722399c556450d98ea2ee41d68c8289b718142b6439181c60e8c1ba8e67072112ee63a8c93075619421c8cc6718ea0e94641437586ea0e8c1c844b79d423272219c6cd188d0e467338c66871f15d42f2859086eb0c0c1d883b51772320c0728c388607324c03bc15f09ee01da174c5fd1901000600081d318710b160188e9485671bf437d83671df5089e1f890df0b1d06761d383748057089c2d440018056324c00085510a9a328437b86f90e7d00060af84f700ee07840ce8c510002230c37e86fb0f8a13641598c6300622ab40db86fb0df20ba416286df19010ba660d8c7d01021e941749076856711e418e86f9064611fc63383a906060b8c62182b30ace240c460869508a62402159c323063a0b8c0db86f9183e) (ReplayFast.packedGroup 6 0xb7e11380e719a50b161b2836b25e9092e7b4803e818f12ac063422786ce0d941138ce719d60e94676422786ce0d94113836706ca36fc1d48dc68493127c78b42479c0e05b211bccfd1ce50896112890e844f0ecc1d68dbc844b0d0444088e3033b127c0dd835882bf056c0ae830a819709b40b88230818f0d9c1b59090804b0d9c1b5888321222212011c025003e005c01192428127024c2b5407f892612ba03ec08f079901ee20f837680ef36042228d0e80cf130c5dd405580aa00bc83c40638cde4652030c33f0b16122c383405d89f20e0421684270c121c2478384ab1cb100b60168a23173214e45ad402d805a288429a8a04805b14dc29d8b58800b013c000909f1e91000600080051905000e35384528003000402e8f7917de000c62887c50a0a0dd473383c7078a0ef45dc8c9318ea00b40e5805908b501760018f770002000c3de831506463d8a01bc8ff193900ae1a0874d212d00160008003000a32545d78c38800b00ac0028bad0002000c7a18581064e0c54002823307ea00dc2418479018e0faa01bc0030782399a002c3f500061f14002807705bd0016031800100061ef47bb86f70df2001433487450dd90016001806300ba1f1437b86f90e7e00dc002852300c22de2031c00100063d0c132805d07ea399c3e2831d06460f4c031852b23ea4422031c3f50006399c02e83d31eee00043de83150646018c9798479063a1be4191847f02720b8422a86be80c7000c02e87c50a060d9437d815f0b8614ba030ca09195901760018e6700560f045dc402b87ea000c3e280750056399c2a58060805701d41fa80030f8a399c02e85e700c60f4c292802a80c7146c64b405d80060fd40008e6700ba1f14281836502be018c03b851b0009018e03a86fd09060ca423c847107a60acc75085a31951017603a83f500061f14298805d00c30e541e9405d9cce000a01bc5eb195900ae2f585e7194900161fa83e88007000401b83f500fe00144378071044a01fc0008077000601d401b83f506ea0182002c02b186200dc0028375000601fc03b802b187617ac1628e45105e018a015c00500fe01dc0018375005631a4611803109ce015c74e87e90ede01ec0df8c548057000c0158c19038601fc03b800300ea00dc1fa837500020172015c037000a17ac0018375058a391441790990056072c60b402b86ea000c00280370bd60b14722882f213200045098ea50a0e206a002c00300ea01fc03b803707ea0f5403f8077000600dc1fa83750002120c4ff80050056328c0e18c2510de14b40388e17048e3672002c07f00ee000c0af8c3b187a070c27e82b31825000e001800500ee019a002c003000a019e5da80e1000630ca002c00500ce01f464a83670dfa1bec0af84fd00561f1c26c407d80fa31ac0158c3080fb141c01b85e906ea138403e853d105e391477a8001090611e4238847f0b1d01f6363819d06ce1bf4241832908f211c40af8c95193613f436484b680cf0014651802b187500160028bb91926319c01b806707ea000403e886f0196089670b80df848e3e9a065c15f00fa0acc2808c4102be01f4159850108fe11c421a80370bd6325c065841f02762fba065c00110de17445b3407d9872325c01b85eb183e057c37d86fd06ce149426c8501000211c437b847f18a207045098a170bfe10d43768a0d142a190464d4061a41e01761ea89fe800b00dc1ba8005177a2ecc5d6805d174a3bd43f287fd0bce0fea02ec0370b5a0fd40658fa6800b319c02e8501192611fc2388435006e0d7428384dd0aea0dd437b8c9b000a0dc44828b690fc23914410882f0c6e3c9a002c35d0a0e13742f3857506ea31443678f19105e391411380051d2901766498041006e179c2d6858106ce0fd41ba80010dfa1bec0af84d9030a0174112861b072a2d2202ec0410002061410684dd00060dd40af805d00c210cc78c8831071d01760208001030a083423c836702be11c437e848306523a8428384dd006e0dd41c7883d07e21f9c4178ef51e4e14fc5ef403780fe0c0c001805d006e318c3d18c6c806f0174641803700fa01fe0018c7480fb038c03e403780ba320c001807f18f600dc0018c7b00ea14c41ba80011896072c1e882e9140d00de018803709ba000c1ba86fd0df2178c619859118361e7402b8c4b105231f42918f5f0bc101fe02e8c8307c2325a02ecc39190601740718507006e17945dc807f1c8a037c01b84dd00060dd40af8c51039615044168e05046e31bc28082b300c2020460c423786ea00c461040df990600dc02e85e50a0e038c5dc807f0aea0004628863509ba14c437b81cb0d9e037c5158a2f0c2a1bb206fc63508fe11c421a8ca10c2a2264300407f8a0e17942ba84dd06ea0004417883f0a8242640e58c171dee21ba031d0991825017607180370006318c6198bb50a0e179426e83751896072c752882f1c8a0dcc06f8bd0806f00dc03f8c94806f30f428e86091889000e031803700062f4c61a838b090611e402e400380c6000c6338037046e32141c582491916092c64384e106ea0004241847906e639144178c4d03821b3c60e8f1907223222125c02b1869092627083750002120c23c8501186a00ac7a08c8717a60dcc3f2883b049208341c78c89072230740e08c4c849314040008185008231340e58bb6846f018c1c583e9006e))) (q (q (ReplayFast.packedGroup 6 0x20441f8e6501af05ac29f80d71871020603285bf047230e40ec81b080bf00540008c0b038e138c0b085310dfa1bec27f8e0905663aa426c8bef0976325c282852b0072179401b8b9280bb05841d783b5193631d428a8c66807b00742988ca10002017c01e81ed026e14ec60f8c5101022ee4000832709060ca418a847908e20c8c23f83b51816326c63384ff1c12017477c82b517de325411a8bd5053e08544e74081800214c40f68bb900020c8c18a8635056e017c1d78c0b18ea00bc0d9816d01021e647428e051dfa2fea0cdc19b18a104de00e8531000200f40f689ff00bf000402f81371811017e00081c70382301201ecc39003a328402f813907e21bdc37c8c51183e2fec77e87a11c8a399401c8bef1c12319c01e8e950a95017e0008c0b0272007409b84df194206f46288c1f17f6066c02f41bd8dee1be42a08a5f008604ec28e4137838e06f460b401d9942324c61c8611003a07942b886e1026e04ec2a241b398a20a8464d41379926328461c8611003a07942b886df0dc204dc1918001062a0adc1f8808186460c741718c51183e020464e413780020c8c18a82b703ca0c9c18e86f70a42035c0d98ff1046a0b9409b8545192a2af451c858b1571007600e8bb8810306e4839401d8002302c6498c39194214040ed81b7005e0074286854d09fa02041638c5d0a3e30aa163c02f0a9a13f40408323063a0b8c0008315056e314460f82a1058e2a32040cc5b185232cc83b8ea7010113f618e83231d0a0b8427e454d805e314464d8c75183e3c8c0b6451f82da1e6c83b450d992630e465086110dee1be43708740803b30e465086f70df215ac6498c391942184437b86f90e82184428f8f690a02076c37e86fb0dbe157400e885f0882314464d8c9d0d32307a280c6110ae21b842a683f507e2140428683b31de6319a280c00106460c5415b8c5119360714280456b8a8214322a6c6f70df2152e2a08c8287c700541f192e28a8f00046178c07054231022a2c0010a8a302460782a317d515165f882a1054a2fb20eec52103ba06ca27ec6df09f9037e0ec8ee701bd150630a87448a7f120c23c847108fe2f5229ed2e90fa9137e00084e309be303a29dcbb9076e320a297c065098606c206fc0df10dd1476238847f0a89145627f82b28a030a844ee44fd8df61be48fc409d802a08cc117809d1cc113be1cd8f1089cf0c7c18882b489c3005427e907c89bb2c4c5bb8ab701272dac89e8b728047100c1ea40159102008c246904d0162005404944db85fe0d6a049c8e30046024c6eb415782ae13bc01e8ffa89a319fc70d44c9893a0f4624583d0896f203c424874686d307fc131825a86cf0d343994015802a0d9c1b4849989560fca22dc49d1fc911566ea9006888b190488c44338396071c661403f8eee00fc0dc8f72884f4af472e4425818209621fdc0c107d90fc60008c0a818f1d6c383407d864e031a01fcd3d037a356a00ac03f00fa00521e5ce2b20290d9605880a301d1051629885ee818f0004117402581f6051200ac025002a100c47d4093893a127c4424025804a005447d836706ca024a012c0230b5a031c48d88810046009480a88770fa22164011409381260f32124c1190491024e26884c906ce0d9404983ca87a30cd474543c585da0cbc8bd438d81a20faa162c48d07a108968288fd4818f0f14162848d018e089448f88e70666126c7454225878a12341128015018e0d941c6890111b6126c2578dc3102a1e147ea8ded1166107c3318de4871b08946c1836706ca0e32112c2250e6e245a1f4c737228d0f46199838687170d3c1c543c79d120d5a1e2c225122d011602291b087830bd41ad43a7868e167438943a5868e3ea21c8cfd5100a10921b5c36b1b2a337a1c7c28306e90e3607080e707990e2e2e7825a8707167486843758cc60dce1a282b886e30a0c1a6923886d733641d783b51b210c0e31a86d485d3173430e42df8c82091a125c27905e21a341694247866a3f62113c495086d078e17c835a83bf0bcc1a940258932127424f849b0049039608c84b481c719a4876407d86ce0d94203807c80ef078c0c3403f802a23ea018c67b0dd9007e13c8e2e802f01dc6b74015802a0d9400b801f01c600c40f2803e81c7038c00a401f802a005c1b3801f1a9a07646b7401f86ce007c6978017002a366c6b781e51b9204e409d8d131a123bf47038038803f0d9c00b801503be35ba00bc01506ce0d9400b82271b7a35bc6e480e50762371a00bc0170992007c0c28015074613441b383650ada09c46b780e3007d007e00a8367003e03846b7401f802a0d9400f8227806203946bd83a71ad1007e00a8365003e089c070803e844f0e8c26484d1002a036407284db0462229200fc3a3099213442b68015003e036407284db1b41007e00a83a309a2007c1b48365007e033c2fd8d9c807f35cc1d28d68806300c46df83a71ba500c61d583a51b8100561d184d109920d9c1b2822705be209c00a803f0ad90056113836506ce0b7c413803f002a0b7c1b383651b360ea46c9401580620b7c00a83a906ca35a2018c0e7044d0056264836506ce0b7c41384d1074615a400a836506ce0b7c41384d1074600c41258dca80630d9c6e682df06ca36f401884d1104e0e8c0db82271ade076c8508d4d1a5e091c040403f8c1e00fa162c6610589) (ReplayFast.packedGroup 6 0x209c03e8c3706560cb41b485ff027e343406b8135127e4acc49641358696098c82f81ff04aa06a4413807d186e0cac19683690bfe16b409f8d0d1fd604d495989e3110e222425287211d963e2c24988770f0621840a38795216203ac84d805b0a7504d64f08a3124d24aea06bc34b04c6417c0ff82550352209c1b485ff027e343449889fb13b64a147f589fc80fb098c03e86fd06960da40ff82550df6035c278831509c204d406a920e826b0d2c131905f062a1bec27081ff00fa160409f8d0d026a028c855893e826b0c541a586fb09c2028c131807d06d207fc12a82110b021be482f85ff0352209c2d6813f1a1a151c414832f0a8a03ec09a82e50cfe20ac8558a30905712949188722905342ac4f0454784c6151c4ed482786960c3c144828b02d6138209fc34b03fe09540d486f7068e209c0b5813f2515209e1a386f7069607fc61b8e7709c117fe1a185fe904712a43518737069e1cc240ec2fb078d1ff625487fc90371aac93c48058cd248dc07147ff8e7645f435285c10b8e141c37341638696058a02ac00100a901ee24e8fbc807700ec03d44ed862e13b23fec12f25991fae1a587ea8abf157c89f47ef80023d2a23bc73908ed1a0624a86808c1f0d3c3074063868a018a28cc4f30a310ed618c83b4808313dc020407d862a01f2381c00118110a6e19b829a832b0854381415982b20652271c6f71c39058e0b184e28907129c24140499cd6012200ac47f00291fae13393048fd30cbc8324501869a14023f3c4f1266111c61a68470876b0c9c1da47e58952170c39847e3851618ca3e4c7371c711f1e94187d2878f0f1c25747c58dee4b92116c0c904591aa619986a88edf1dbc1ab47a584f23ae2155c2ed04f20aaa1c1c34707051e8e248810505f61682266c39309991e8619991f11aa11e7e324863f09811e76199819c8f370ccc8ac479989263f423bbd3231019083e3e987d50f961e14107910e8edf1f4c6fc8df50e2d1da617682468e9b38f46654741a2b2054239fc12324451c0619987008e2f426c93090148e03127c2468357211e1f4c3ed80a31bf21f440a984b101620fd4074423f847e34fa377c49d0e411b56245931e8d9346cc43346c7a2e20ada360c7210bce12c235ec4af1c7e42b235dc2ed06b51aa617690e71ee91a662b181e8887f04bc21f46818cc2380233dc4a925ad0e0e13283828ceb182c8d8467385da4bda23bc5930ce61ccc23584771c8e0c442bf4673861a0c64723846f0afd19961918e7a8ca31acc2b5461385da3e02045c08b02e6079a307c5cf0e6918163378f508c03067c73942a184b60a8412a45ff850637dc37d800100fa084415b40e381c6399c8e445fda3ca0fb408c85ad1d9517ee2798e488b8b126c29f45c38d661ab403b45bf866a44c22d9c3931e9d168e35186530a9615aa270c1ff06d2098c12a8e2509c208b22d0c33323a2219a2c8c0fb2419163e6fc84b48ad712a4396454d8f0a37fc90e8e190e090e4624881050721152e2ec85d300ed150e38a846b08e61cc471382b2899b1e9c76443f987560fe47518f0a83cb133414184cf098607922a0c34725ce44b4723859700ed02062918e470aee0202292c5770a4a01da29fc489095d14ee43988770f0a1e540a98531a43a21c4856452b89560f6c2e983ee8a3f011c11482b1207d14763608d190d75005600a8eda81e700540794515802a465a286c0152649142e00a93068a1300549854507802a1992282c01525b1140600a92ce89fb005496d44e3802a492a26fc01524a1136600a91028977005468b4483802a3ec223fc0150b8511e600a90a688e3005491243f1802a3c221b7c01506dd0f8600a8f36876b00548a143af802a4732191c01522010c7600a8ff8858f00547d542b3802a210a150c01520f9084600a90a283db00547fb41e5802a43920edc0150b89076600a86a8837b005472941b3802a416a0cdc01520b105ae00a8fe2826f005479a40df802a3aca06bc0151d51031e00a8e8e8103005438b4077802a1362013c015004d017e25486a30e59017613582588087010c47e405583a63d22020c04100ed00f6245849d018d00e679e82e5035900de09a8456803b00dc02e803d003a000418a83231816314427181c700aa31d406f8ec3105e399401c8bef1c120adc64d81b302da27740178bb903b230e202ac01d0002302c62881c7006e017401e81610a620c5437786f70df20c8c159886509f613fc64a82b70336326c0d98ab513ba2acc55887010dd21aac33f8e851c9a2a345fd8d1f0586258c51b8211216d00de02e803d003a32840008c0b18a2319c06b80810ed220bc01b8e8517f6015402f40378002302c62881c709c600dc64e85090a85020600080811815035e0008c0b18a2071c2718c7501ae037e37d84790df211fc363884f006d035e761882f010339147b3405d807a0074650805d13ce319c1da805f80be2ee202ecca1003a00f4628805d0c6a066c00081611816071c04082b309f6325406b805f80be30e206bc0011816071c29d8bb907c200bc64b816d0a0e39a452d40818a6231d428587ef075612ec64180811cca20bc52d8c970b2230e2040cc750a621fbc00080d71815017602e8c5080bf1bdc37c854101bd017602e8bb902c200046058c9b038e017c52f89e70a5a0acc1f084f9192e325428385e50aea)) (q (ReplayFast.packedGroup 6 0x1e140a388011026201c0b286ff06c212fc1b184bd06be1714224930f0d2e21343bd884b0c9e3f54491892107d22312327c90d091a12fc1ae800b000e0d8c25c81070c9e10822e2c3610773249c4928737193d0596486849f091a0d741b183b9109e12bc1838815103e1e144008763028e03ec2e281650f0e23ac48e803508421b344634165921a12344278307093e12bc40a8785028e03ec7958119103e1d8c4008813100e0d8c1af8449261e19fc0b288e5118a4aa41a68f6111690596486848d06ba0d8c0b28899084222f445786cd8c6a0dca2e2c90d06c223e42e289268773241c486849f091a1124427830707723a2c45e43b9921a127c224848d109e0c1c665881f0ec6232440a8785028e03ec1af83631026201c9878f2b023220643f98063119e4aa433f890d06be0b9c3cb88d910ca0ee41fb8c7f0e7223c21dcc35d06be236443283b90d9a3122467c307121a123474588ae91930d8447c88d52552018c45d4361921a12341b183610de612743db4887a02a426c93690b70b5a221a461c5490365221e05881190cfe221a460c495018e1c4245bc5a31de2152a459c6a5201611d44528ec50cfa171c2e081b323ba01da452c28b2105200e90c90af0cc606cc35386e68f0f247421188b68a871bdc84390af068a198c236846b0b32164c2a182b3062e18cc39685c70365108e4868fd5020a1e1c4018422913b0c542cc85930d4e1a7403b489b881e4bba44cc3630721225e199917a91270d3435787348af3105489d44e38df21ccc18d830d09c6121c2bc8e4691230d1c35985c30336167c0be9114911f170423b488b87b6165c412485f8956217a001c4a70736000c22c902d1e51222665f8d4304e23d0a443d04f21a522161ce8f4e91071f4c738442386ba0d8c2448422910319fc93c487d8b8e1942438c7391d21217e39887350b9a1d22427c36306c2127c3db46cb8b8e017a2e2c92302cb126c1ae8363091214fc2e28847102a1b2c0b2484786c60d8425783c710260c1c234474d89161d343ef45c586c60d7c9878e410b89210e90485689083123c2df483f801e0e1241ecd1b02490e463238390906f0bd46fe413f84c604fa41ac33506ad20ce3518ec88c83190498f48318d6e1162405c0fb0f2f023c09e45fd872617f2224c36306be048c224880b0f2e43c2404c68d02462022417c3450cc64702416c26f02ea15640f841bf9b6633d40df8d5490570d2c0cf8257063e467a414cb8d174238b4564437385060dca32bcabf158a2e243258b9c8aa315440b88df30fce3e84101865700ed209e24e849f135d1136109844c8fff173420282710fdf167430e47e599ae06fc6a243c385060f0a360c7db0fa21f4c6fa849d09161b0427646fd89f215e403b43158dfa0c5209fc6fd027d1db637e87e48ea71bf43ff46658dfa1992292c6fd0a49152e37e854a8b871bf42e140818dfa02022a0c6fd0a81168e37e85a283cb1bf40f2409d8dfa027200ac6fd002903ce37e80f28a171bf428545098dfa1422283c6fd0a0d141637e85048a031bf428044fd8dfa13f226fc6fd09bd136637e84d889771bf425d44838dfa120a23fc6fd08fd11e637e847888e31bf423843f18dfa0fc21d7c6fd075d0c8e37e832289c71bf4271431d8dfa0c72159c6fd056507b637e81ec83b71bf40ed41d98dfa07620dec6fd037906ce37e81b283371bf40cd416b8dfa05aa063c6fd018d01de37e8076804f1bf40134723869e0d340d7447b85f23562107c20f06a50c6e18d847b0e651bf6485887d0f3a237a36dc0eb006614ea34cc643263d18262458e511f050ec66cb8db10762368a2cac119247d13b624585be87df401c6f783c0864f37e46fa926d1fae42da192c1751a3d03d613580f482c33d0c025c04b087503d607a85d10b2a129c0b080c1081e096419288510e463eca192c6ab06963b6412d84ed06220c9419383ee8b2b103c253839b00050fbe103928907c2141c2aa86e882c317440b08424818b0684062825881eb09a42b180f503d3101478d40f58ac609a407a85d10d3a07a406085950c120fbc3764595881e3c74833848287df174436d84050c3d03d613485630ba2129c76c8699062a1d4c37e85d70b2a0f6c1038c370dd61ba473a860925220d241f7819f049e03d419547538ea61a6613486988ea7103c25384530736158c28386e88e47214466d45ff9f8e409439645478c3e15dc31042d785b60b5c195454581d6016c3a5453b80b602543a944e185124082196c0710fdd0c5624a86610e7a45842cc85930e2a1b8c187854909d201da132c2651c490c06114821f0ed904d624e92c081af0d2c131905f03fe09540d4882706d216b409f8d0d0472035c09a893113f23fac4fe8ecb13f627f484489f5094a2234445811902420474172867f0e4621cc43b87850f2a42b490e909b012a3a4a09ac0d70696098c82f81ff06d216b409f8d0d026a0c047f58a31144a12346a343019fd6098c1a5905f03fe09541b485ff0352209c2d68d0d062a0b0476590151f1621dc3ee87830fa61e544438889215a4874433909b012a03ac019830100b63baa18ac26303fe34343ce8a26826b035c1a5826303fe09541b485ff1a1a24f413181ff1a1a24b41a5905f027e24fc12a81a9104e0da42d68feb12821f743909089094224da06bc34b04c6417c0ff82550352) (ReplayFast.packedGroup 6 0x1f7a47ec3450cda1c4a44ec89d22c123ee0b58e1e88ab127422a4667a432199c03b45259aee149247cccdd029107ae72681eb1e9d1f7e6ff87de91eb0d0425f4065a1aa05c48ba813b056a0a0c03247e59b52376a361c7e51ac9087610e817d0d851f7e7dd87de91b316dc6a341eb9c9a07aa45bcf1d0879070e1c98f3103850196032813911b1221673390cd045d070e1c984a72346070c3d388b68c33148442345f3835e3f1c2908618825b04b444245e18c3e18741f684f107260e6c2b745b3911a16ca2bbc43319e9146e2bb851b0be61782478ce470e26125482946b983561ae2418c86f23c604bc4184227881e089a475c31f01f2037a322c4a90c89239e1e983cd09ea218a472cdeb12651ae635c82e68803100495b44e782e2139c70f48e38fe2382438c48e1827a22140de487f894e3d3c22b839b0d6200523e6c31f04060b94358807689c305c443f41c387262172098c13109c1027606f809c838335646bd81c11a8106fe0df87cd19ca070c6a448df9bf22166409885891b705c48a08e1e91b3393475e84588063390c01848b7a0c617822b5c88f0b8601dc2e3856a844b123411244b984ba0c5c02f86a3097119462ec8650897344b445b84b88327064c43b4605892a18121c0c34321e501261c084ff0091235e1c9912491ab119429f48d3930a3f544b04681881e12541a386610d023e3c74348cf964a3f5455448c98b3a4582463cb25155238b45a148c5892a0f6c1ee80c7037a10e245fc7191e72211a445c347092a103c25386ad0d661c94423888b018e1c6211acf6d1fb608d2005c393240a46dc00583d28ecb127c3b2426f82e209bc6f948bd865e19da45dc813231a207a45ac6e90dce15843a248b1863e43823e6c7cd037d0ab600082ac8a9f153c2ad8076915f0e6c353845884c304bc7aa408584c205c4042903a911b04b444642658b3a0992455cb19161e3e0c54e489fa0ae2b62244c4891331226617b8fac911b04a4013487f89ce3edc15d484f82e2387c118870922811a161a38e3888ef17348d88ec7212611dc186869b056606cc97d4639a25a0aca313c65308fd103607f8759098218e420686850c4d213609287810019212e39b84b8908f167c2cb8076907b12742e2483ba3660f022a2c4e50a89208619c81488a8b151477447f782b20b423fac6cd0e9d1fce1a780448fbf1e1487c47cd839633323b5c75b0ed51e7e2b186e48f0f123c976477f8df639da3bdc17d00ed151641d8756800f001c2a2453b800e14ea3b5c0070f3d14c6003853082af001c0ab463b800e18ea3adc007251d05660038158801b001c0064759800e1d623a5c0070e951d5e00387cc8e9f001c3fb44c1800e130236dc0070fe91b3e00388208d9b001c3ab46c7800e1d3a360c5350dad0d4e19a83530faa1bc42c581f5053636aa35bc815103e384498b44538e76114a34bcdf523ad11e625584788c9f1cdc89684798e621a6c23c464d868605c414186c68b8b37c47f245418eb61f7a25fcf9f1c7a14fa25ec48d1d1912e6849854088a73b1c2e6869b212607b400a85550c2d11260be82b68847016c05983b98f0a0ee203fc81300fd0eee2db8ecb203221cc3c288770f2a426c05a80b30773001c1a08493243a052407580331eb90b363798df91bea0b343e5416183023e440b043638506467a1afd09b06be4cba1b0c6c11ce10d7e00386db1bd90d7618c8f8a86270c347c54309800e190c02d8e2122d621ac07581010ec204948568ed50efd0c1e3df87b3031a0c220b2c0a3211d02061a686b710bd001e43f890d091a001c427400b89ea152a003c6f1122a0594183840f092a001c1dc84a90012419c00587150cb202042b5865109c50206040852508a5002e254830d06261ccc831876c801312a420784950dee1c44723866b061a0c4c3b690610e65001e1dc88e102ca0c1c1ae835f000e37e43e992a9006a1ff40044007921a127c246835f000e12c41fa816509520c1c2078495096a054c08c80b11db21c9435686b706c2002c9544361881e1254486848d00120f04005c7d50f0a051c07d84390cd6120a004c4950c0a22aa003c307083a0594220890d091a002c00480071026205440f8df90f0a1d8c25a8147255200d441e810686bf1cdc488435d86660ce424a8605115d0c1e486848d06ba0c1c427435d921a123424f84af102a1e140a380fb103e1d8c7958119097205941b08737097e0d7447280352552231445a834d24650d76486848d109e313c486849f091a12bc40a880106c60d74210863508461e140a380fb06be0bfc17b88af06e622f21afc90d093e123425788150f0a051c07d811906be12f4446435f921a127c24684af102a20041b1835d08421b3c31a84230f0a051c07d881f0ec620643f981650882002c004800706be00d409287810ed641c41dd8449117e0dcc4584449902a1e144098df9089112fe486848d0d990d86486848d095e2054400836106ba0d8c47c8923108e108c21088bb0c6a0d147ee88d505e6227c25ec08d027912e6486848d193e213a224c90d096a37b408c880a87730d8448c416582ca24341b0848d109e0ee42e2841d121a12344278307093e12bc409880702ca1bfc1b084bf06c612f425c835f08924c3c34b884d1096193432786cd9d1623d2327c66119311716486848d109e0c1c24f84af102a))))) (q (q (q (ReplayFast.packedGroup 6 0x211e29d8152904b10a42d1476f894e0d1c3b783570fa6433c20a89e88feb062c7f0435d863e0d7215ac26d068e05c41418fb5056a196c084817e86df06443fa42c78aba05d40f840f3868e07fc1178e25069e1be4709817d058e176c2ea836f08e603ca3f6c7370c71191e19c8f950c8e38d23f3c49516a9112614183470d6a0c8c0cd84488f9f125438c87cf0eb3080c8dc44b98e6e12e22a8c26d011a15423a8c34d25a915462a890d48e4b195c81747118106009a36ed2ff05f6288a369d1451379168e13181ff0b4501ce05f80728737100c04783930da6239c359839a8da7100c04783930fda28da155c105055519f61a684ab092a1b4c33e45e5869a12ac24a85e50cfb1cd42ec85d30cf917966b285050e4a1b4c6ae85e51abd1b1e1a68e731ec2245c39a467d868e12543e788be8cbf1b1c83f410f8212043c01342cb9bf20b2a155c6470555168e04288fa8af3103c4fe44b9a0161a9433e847508d6176c2ea86dd00ee197c9808710844f1d6413f84c083f70d04378827901fa18fc151864906160b3c0fd815880cb12e47f58347094e09b404685a300ca3f7c42787e72412444c06e857911ae15a201bc4a7081e222c01b82268e5b488439685798ba612ec2a585c30af11cb632884a707361cb2004c3470012165c28546e384023ffa1cdc6ad1122211c8f94227894e1254207888b044e10e478f84ff0e1219641cd854b0dc601da387d1ad004d1b8e1ed88248c9f09b47d045a386320c5c1368fb884bb0974351805f0b460c343718f010e2518e689683472126193c42583170c721d4447187128c7311b42cb88470e1e18e431944e784da139a5acc4fb087500961a3826d00492d5e17a889696ab1f3c38c4a17942e0a0c1018fb896a70c8c79c4b5188160e425a6c34d09560dcc25d870b0da61cd2584c2ff13bd0bae20182ea82bb1df4083415b82b605743e546d3868e19fc28286d28e83128c3a042eb8a561f3c24a834d087210ec2088f330f4e152c786837909f6219438c830f05d52bce3aa800c95c70bfc7014ae185fe0d521e5c5b707951a862e78acd0d42448a0a5d1fb02952afe3a882b2956b1a9427e4835a59620d2559ce5f1d55093e6fa8df9257a4a0c38b824f203515361a0854c956302cc51c4aad8b0200aa548cdf91bea28e67fa8a38951b0a743e54a7785fe37f2217cfd505f210ba53ac46b08de400a229c40508a514f617682790a7a431a538c86f14df02c48ff44e1a54e4aea012c84f004a138252fc2631c49296e1338d0c947349b484d90b701d602d4344884c946f239c902483b8d1220ea515c4df243528a61a3871924d63d5a192c3470b3e0c9250ec70921fe211a481c0bb004d14c6075853091fb1ce444789030ccb130c33247cf8cb219ac280479f8d5e0c8c0d988fc8ccb171c3324693893a1e0c3c2878b1bea2054436901524fa12c2313c6f301221f3c34786931419151e44783a5074e44b431c846b14390846138862683b310142b182730c3e18842a3859903b21b9432982112521164e1a28663215e0a0c2cc8593247a07643cf4a1d8ca61cb42e3807694330304133819f2071285e141834d1f6a066c35a81a71ce528561a680449427167c38485970a0a3ce428049cf840a273a507d24712a50ae618f8311057128363aa86da8fd707fc3f548db82e2236c01282ba9413187c30d859d0e85281e2cc859303b1113637582e505c6158c2a49162875f4bc419a918f059a113484b4329875e0ca46fb4a0387ee12ca486c90d006928061fb8b0693ff09ac06085d107da3c6c196805c861338844308df924da0c2484d49fd892a419c00449f984d246721bec37d07a927d673f8fcd04b127a60ff8df5216e19fc80a85ad1bf2426c058926d023216542778851108e44bc192807693cf105484149dd904244e408080fd0a75172e13485cb24a5276e6fa8df924da1c5c08c91a0939f0d2c756493384d603044994963817a009a49ec30d108924de25485c30c1d24ce202901a925712c41fa89278182174480d45e18182174420285e0924b1eec3d7829b2011248e060813e92430c4481a47ef880a11fc30e4627874e44b431387ee923f1bcc981491d8726165248dc40324c52466852861a8b37166c888423f847e340a48bc52722c524560698d0491c7194c03b417f82d6211c11982310406037c0bf80768b2b37d46fc84a7209249b485b847d0b2922ce0cd913a8ad7267c1fb8992809b0134471430785e60c1a180c001060114967728524855f1ce42b542ad855e0ab231cc7370c7122c61a188b0914b0d0c7f6464f8956193a401c73d1005201639d88048fff1ce43ff4265868e099223bc73908ed150e39b85428d971cec36546dd8d3e2292300c739116517ee36e85fa865b427c19644eb869618020f2c34b03c900ee275803a84770bb411d41958de206522d1c7370b4524465a683f716f9243e19985c490af0d1c2ce87188b932d2c1fb8b78899b1724353839b10ad070e8d181c30a461332486cdef200d242e39c888f068a240c0cd846d0e2616640d985c32275241e2468333078d221e439878f110d24161c984a71bf237d40a98151016204648d187a70b5a47bc22e44e989d206ca481c34503361c522d1c65f0b451fbe39e87ee8efb1df400649018806468a25cc737097123fe8b683588097399c02547df8686) (q (ReplayFast.packedGroup 6 0x25dc4ae89a9047a1ee4155421b937a24e457189b0842f26f489e89b083ef0c5c18f8287054107863e3835682971f4c3ea87cb0f0a1ebc13b814a83a71cf42c941cf8e7a06ce8b08a071d75050e44787390285063e39c840509563b1c7998f1d07da14a427141438af20abc3b685c30cb2269a08fc273011a4b82063c88f0e722304063859916a606ca04cc739013103be2e18398813321f44854075911e1ce447e8ec50d6a1e7a032c037133a2c4c5b88b75066a019403a8b77094a047c5738099156e0d0c2e291f715062dac13180ef1069026608f8ae7094a083404c8b12823f2c4c08f9151156d047e5898335023e2a0c3f58a1105f22aca08fc4a516260cd42e2407580ca2c4c5ba86f900ea2b9c08f8ab70686050c1a782631c2620d42d182f31421050e5ba8065023e2adc249807515ce2c4c5418e71263e16fc3e987d50c6a16046fc878509561d64878921d215a2dac07d80a309ce28448f1818d05e6050c3c2921d01f60d0c8c086a324323ebc3748077062e48220a1c7491a91047e5ba806500ea2b9c0a18feb1505026613c82ed066a1bc448486bb22f21f4c3ea811f1bf21f2c1dc809902a5050e589820d0de20cd413c82ed06aa1f4c3e581f90faa242411d811f077101d6589833506b2124c3ea931f0f0a18d40a380fb00ea0f0c55b4075866a051c07d86991faa2dcc5b286a51e721ba493b84fc80cb2c4c5b88b750f32296201bc99d16262dc401b8b77094a0ccc2e28a8300ca2964131892315ce47dc5b5807501df0bb41798ab7104a284203acae723ee2dac25285c50ede2a0a032c4a50666171492387d30faa37e46fa878502a2054c80a811900b616bc6fa90b70cfe2a0c25286f300ca2b9c7cd82cd16d607dc25380b71db2433c3ba8b6508121ed4248846880cb37d480a85ad216e19fc0608f5504be2adc0d4928306ba3f5407380db1ffe2d941f681bd24f21e5c432403780ea2c4c7f580ef15ce00dc032863916e50196199803516ae1f545b587850ca200245b284911faa05240a38ab7014603ec396403781de2b9c5b88a8306661cdc1ac8b730faa1f5c5ab87850eba2dac01b8b6509223f540a48147156e028c07d8065073628448f1802d009215c40c68d4b083e46ea077cb71066603bc1ac83470faa1e1423884c50b3e48843f392ae81df0ccc39b835916e61f543eb87850eba03bc508853705fe19f45b284911faa051c55b80fb169903be39b8b7304da285c55b82fb1faa17945b2407580ea393c03a8b1316e2296492387d70eba1f4c3df8df90e6e2dcc0a18ae705ea063c5b88b73142214dc5898ae705ea03ba0c7d0f116d6099c254834f0182177c78189f504b61acc3568279040e0ed455b819b02f245020a1c73716e6491c3eb875d1432284429b82ff01df3c0c33f86d680eb2c4c52c92470fa637e43ea833112122a0c0fa84ab00ea03bc57390f105962dac05a80b304ba2dcc17a8143142209d42ff910a828706dc0468d6519ca317c06d830b19fe09f4053865e81df296454181f51626491c3e987b31bf21f541a683e91d2245fc5b98b6b0b5a128c12181510316046490982e1156e09dc17d8c5f25d101d652c8a8303ea1f643d487d30f6637e45b88b1306621cdc5b98143142209d429b82ff01de2b9c0c690f1059640740e781cd16d602c42d6807502ce478c4808571197503be39b8b7305fe14dc0fa87d90f521f543d787d31bf20cc4484818f08be118c248815302a20c2c5b280b5016603bc0318ab702d2249413d8217039a16242c280a706dd063e1a6873716e60bfc29b81f50fb21ea43ea87bb0f0a1f4c19889090292051c05280fb03a616242c28215039a062c0c7819103c22adc1a282831fba491425d8eb683c31d6c260863b04f60aa20e9c1f50f5e0a6493741438e6e2dcc3e98df914b2023410d85890b0a050c57390f116d61c3419881f50fa60b2c05980b505ea16040db87d50f0a1efc4848149028e029c10a81e1156e49ac5b280ff0cbe2ec465e8ccf0616074c13f8159198d078617a853d04f203f43ad86f50fee1a2c260414394b2086c2c2858903ea1f543c287d30f6637e41988909069a078422f84630922054c0a8830b16ca02d4059811904ee03bc03182e1156e062c13d82430b6a1d3c26086cd0eb6029c0a141e1811a29643ea87850fa637e4198814701f6078480b8b6b09464b720f0c7d50f0a2964198814701f6086c0a48215014e02942c4808d036e1cdc5b987d31bf2242455b82fb1faa03f45b287fd16d6128c87b8151016202d408c800705d6197c3f08b47197a333c1bb85351d6a0784674421b811a1cdc5b981f50faa1ebc3c287d31bf20cc410d926f014a029c14d8ae721e20b2c5b580b1016a19b40a3870d88c6124429e8b650c0a2ada336c73716e60bd404681b712121c3431a8709117e2adc25d866d0cb635840738482917f14f407e865f177d1c3607d8167036e242438682bb156d1c3629e82a501fa197c5e2429b8faa1ebc10d80a7014a07d493781b70f0a1f4c6fc833112120a640a3845f08c612440a9815106162d9405a80ef00c6197c55b82fb053633843848ce28533059c07d88bf0e1a1c2479f8ab705f60a6462b92e8917f03ec1b98ab705f60a641528c5925d1224605f80268213168c08488a4909f0ccc571484b8dd239f467e46978d2e276a217c333085d) (ReplayFast.packedGroup 6 0x287a00cc0cb006200dc2d38273201a182c303826b0bee04542c081a500321c8c078401986361ccc397847508d6006404780870fe2031c21e40cb806e169c13585f704e60454065917d05de06bc06784f9208216a2067c0370b4e09cc806860b0c0e183491b8e6b019e03c60708cbe819f28944ef8a1b140a192c1d840cb806e169c139860b0b56033c1a680ca819f00dc2c085a704e609ac0d2860b0bee0c6c303872f01c2006680686f9197e47b479e82d900320d248df832a806300dc2d3860b0bee0c6c303826b04e6045437c80310692033c3a986eb0dda390c07884310a0e10ac37e857b090e1cac19540cf806e169c139900d0c0e04542c081a5034e0c643918cbf0106033c0de80a107be11f423785bc834f19d42d340c789f23afa018d00d006e00c4063872e834b28944fb89df1c1e288a063c0c700363cf2018c34d034a132c27c8030834b1bb4065c2ef0cae36ea063c13b197e2842049c0ad220900e601c82e080e748841368171068e391c38990b5217a11ac239865b23261ccc398852300ed01be37b82631bed011e0d180c109be096201bc093006e16740238b1300de06940d38333012600dc0bd91d522ba031c4bb821b019602b4039417b84e21674137808d04be42ca065c0c7012600dc8ea89bd0d122574138859d068e08c411980cb02f6086c49c842901be0d5404187d322d202c484a41a7834a024c01b806f23aa031c5b9883b15cd06960638037012601bc42491d504e2167413f899d12122dcc5418b6514220ccc570849105fe1f4c84785a1211637e46fa8033156101be049803704e216741218093006e1674037804787060994023840513fd01be049803704e2167406386f300de069c0d2820f03e6079c5998a7d15422b4c4fb83390d1209e422f41e7806e024c0d2859d04e201bc10781f3034e031c38d833306b9069e4ce81a5012600dc2ce827100de125442b866b0c6a085c06381a716662a844fb92ff080a12ec231847f10ea186c3ae91a8834f069403780c70e360a6c364888109b90696589806f156e10bc5b2414b825608ba04ec07707c64b4a037c037012602741d38271080a16743108559068e23c40d38f7100ee18b431480c70e364a841d2847308da187403783510f8a08040d280a302950696046871b046203a40b983e704761372037c1e7015a032442e806f217a0694172822f824e05aa0f3c231046605cc74b8f20834f167424a821710ae19ac0f3414ba54a052a04ec1a7254a024c01b8271080a02342ce882d03ce085c04e80a30297052c8e9908e813b024c01b859d04e21014046882d03ce133c0d392a5018e1c6c1a386f7186e08c411986e301d205cc18f80b1017e027420c822f0e164a741f2823b15da358a11dc4a7111a1172117c093006e085c06386330cfe3e944c489bd0476259a0d3c037080a023404982710b3a20b40f381a7042f125432c885683cf005423f9166834f024c1a380370b3a09c40468405105a085c06481a7043e079c056899d20a619e43158629045e16b40498037018e1c6c765811910fe1372117c61b07da1594037ce9705ce04bc03741e78e3211b42398f1d08fe17e4145877f0c660b740f741a7811a20b4138822f217a079c0f881a5034e1594908816b10ca049c3e64217806e024c046882d04e210142ce80c7068e08c411980e902e60c7c18c80b1017e027409382e505c219fc0d38fa50f9a262410b896680e710a4039808302d501ce0558429111a478c039816a841f125451441d9811a4a1a063c0c7006e2cdc3ff809282972ccc5698b1d254a102455040c7818e024c01b873d0a8e2dda063c0c716ee00dc0498739074e0e9431a8495133a2dcc5738b650e7e184c5b58099156d031e06380370c022dda063c0c7006e21c45bb40c7806e2ddc063807507022ada049ca5903b20194049814b03a61cf45738803068a38e44ce8b6516d6048c34a8fc083b3052c04980650a862dda0c7c5cd031d052e5898b73133a052c57382f525922dcc0498065235e2ddc407809916ca1cfc5b5414b812624245b98331068a0194031807516ca2ddc24886f303b20bfc5088363150607d48ad92470296051c3e980a7014a2a420ecc4a512120cc41ab908f0b421b248bc87d3014e029433f81191bf237d451c8f55150506ce13585d10849024e52c8ab70126076403283150cfe1cf40d9889d162626745b5867315cd076658981d907861bcc19b8ae716ca0bb413c8491041e4b420eccb1303b22d92217c42f1421076603280930e7a10bc0ec8a1087870194049847716ed024e52c8ab71626024c1e1806515ce2dcc4ce84e104962ddc0a18b6a8a7b42e405781bd234d14a605c905c89fb05a468e409396e6024c17d8b1281270f0c0498b1289c70a240858fc2897719fc3439279164d118e7fa90b711022c9a049c065018e2ddc86387d30126226c4ce445f86161f0444c440984f2191a1e1cab716262dcc3d18b6487032dcc5b28b5116d50dde29e8a82818f1ce44478665018d0dbe4ef827913d50d7655b899d16ee2b9c5b984a50c610bae31a8196820703ac081853a859b129494f42af878a2bea155c0ff10990aa620d815085371b745848ac485331c5472384f908e109fe1378171070209ee0d28201021d097e86a82030cb60f8a121c73d225a0e9c11ec6530fdd08ee14892a5065e))) (q (q (ReplayFast.packedGroup 6 0x160431a80a30876001c4a3834304e2024c2cd8233070a080c07780de800f0cd401a87d50f0a487401982f5246a18dc01584e50fa61efc3d981f50302161c052827d020e05643bc8241000e1b3c34582d486370c44164932b134219044cc431193460b2604c82c59bae0a5e24e89a480bf1cec02f4025804a2db4012899b16220ccc1628da506b20fdc07d87d3052e2d12012c025162a267c164848d093e10a495c87d30fb637e43e88153096a12c4058811907ea47941ce816b1b4a1b8c07d838c8593009458a899f0666123424f842925720e1c3e987d507ea37e43c28153096a02c408c91e5073a36940a480fb014604f40468087004e3ffc18f831124ad05166fc80e581ca04f205fc2c91b2500960128073017e1e740a241c386b6038a0a2c1c3066636941ac80fb0fa61f543ed8df50fa2116c4d28dff094e4864351800b028a0d0c8c0854b0e6a0c5c7d78a031329070e331831b0c0a0db495c87d30fb637d43e8845b1406265a0a2ca03128a20344ca40bf804a01cc4c18381264e05143a2836f16360f24500835b094e10a490c83930806070c047836d07a602fc8db8f2f0a9e05ac7bb8f1521c50dbe1b783930806070c04783d3017e159c83682750d8627ca0a2d3270852127c90c86a3001628042588813103237e43af8151023222bc22c839d028a05ac371810f071b009c043813c828b1a8c2d3838d0b5a174c33381450dd10e3635184a724321cd418b830d063244bc3338077090a1ba21c0c6630c0a0c6c317836d06df28041e48b1a86db0e4c20181c3011e0f3405f80bb1eee043c15d436b90c221ac6fc876102a2481c90e43638b160cfc1e5400b9066100c23e800a86371cdc8544025863600941a8c79d1621055e246849f1e564134257805b016620546ff8156804b0c6c012879d06a10d763cc803086a3127c1a88b3b16720d0425f8341091623bc18ac49f1e564134257831510290d6e20784a70726100c04783cd06f616cc1ee80bb07d50d463a4848d1e56413408c80b112362804113cdd901ce360a0abc80d0771009618d879d162a0c6c0398b170c0a123482680b11e56046448d8a01093e12bc40b875d10321d7c3d488150166016c46c8b0f1636405c08c891b0f0a181411380250092478c2b88533160e2b3c4f9853502360bdc0c68e2320aa07346a585b102ad089e2998b070a6a17c42f785b10f0a23745678a4902360cf488780a70b12089c0a3431b93360c6c4c187492656129c1998da506b203ec3ea87db1bfe1f4425983f51342268c2b5931f21620e4c31a89991b0637ec1c6431b80e6260c18d899e86930ccc41e4337935e209c487431b8636181424488d9134a181424483331b4a0d6407d87d50fb61e143e88025265e12cc051839b0ad50c6e4cf8605068a122446c8337141e405c18d433789121f4c3ea87db10021f4425984af07ea11942338947066615ac4cc81f51b4a023c8db87cb01f60db47bb82772252108218dd24712860d6a113c22708190c563c2829285c3127c081853e85bb06d483542d98e760a0c352834d08990b4e26b83708207123424f881302062052005c08f0015036e2b080da80bf1b2c854805f0b82199a155c6ab025e4a040468563242a4002081cdf90f0a369425a815302064cba14bcdf901ca1e5a149c05b0a62051a0aec03302b90a3e19e910f014a051c01982aa851711247b0427f89561b1a039c957093e375c53d4025811a009413688db1fc24354039865b0c3109be019853a83330664122426595b23e74568425f8e72203a12cc5390bdd090e35286c68477116c7cd8ad4845f127424684af102a37fc6a386f3068200f4382815f0a89086e37981f5067a12345eb8d47012200f44098815103e16e434a858d0f961e140af862701da051a10cc2f5151d084639e821083930d0c0e4420b84e64be2100c6870121079e19984bc839319a497991950dda1b9c1438fca837f126c6eb4195a4f64c7a00cc3370031031e13c83370faa031c3dd92c48307101c1ea418189261bc4978802b2546423a06dc40707a5031e37887d30faa1f2c6ff926680cb0d3435281272555016625180319ce21f4c3ea8df902a6108c0a8401983ea162c3788019052606547c240198de21eb414b87b10431004e0328273142209c413980131992184400c80c7156d004e07082730026284400ccb1305f22ada009c26b04e609c455b8a110062004c30a81bf197234b2009c01904e209cc1358037156e2844018870300b23ad40c181811972131c26184c50022004c5d481bf04161d0c06d800f25020f541d0836b168d036e1a8828f01b50166139826b197e21bc2f18d29197a34c4692805907f1069e03483ec834b004c007813281e306343f440db86920caa067c0cf01b607140e38cf281b733840e48dae819f34ac69b81cb1981006606d801881971cec29582b31d8d006600c80648053447c676401984e209cc0148611199200645088ab725fe031e696803182d2296200cc0290c2200642aa8abf1d8d00a6073826b04e609c42f18019006e173430b873b142200c455b92ff01e23ad47c881811f1a00a4063865701a23ccc45b40c79b6a368c1d883ff1b2d00c643788e507d9006600c827100c9006601b85a704e64034305860704d617dc08a80cb00321d4c02f82ef035e1bac33f80e1197e24e44f5836f05a6) (ReplayFast.packedGroup 6 0xd2c07f8813102a3e2c6ff836d013103fe24687490226274452980ff14a214dc8fe8dde80cf0a84212848d00ce103415ecccb1621019e01a880f0e8e49ac3378345092a0a840728113087610e47a184810822019c15e851d1e050a860728291006a08e430280a1054210cc20c4443870a122c24f92f1087b08142c7438582261e2c4368385265110ce20e80b688330ccc2468423096a046c24f841d1ce20ffe3e987d504df1e14102411b893e108c0a984b5091a291445489d505e6046c847826f1b490286214811305060d2c7fe812f04c21ae48aa813d0d6219c406a808701c203341da8077004e096c2be80a0854300d4302841d14922c6419f83df10c221ac3b08291091a127c6fc829382a208166fc86f102a6056c14940e5806a044c0468419054202e41ff820501c9106e08c841b0969081692381450fa5039621180e48173099c141819f25263ff497c80270172081452d43ff891a127c212840d027a046421883ff07bd10c66658b2c881b204c40a840d1bf237fc2158061085f2b548788b2888572cb40918ad8884b294c51f838114990a8613381130cde203c93590c9057e471c15c8747062e0a1c142817909b20a8429489628833023401a81130c0a067409e8119083212d46fc92f1084737e43e9918b084329ac1e08a44883300d4302840d093e044c24684b11492106419f8421238e10ec1ad8e66884318d438283ff87fe218220cc35b0375103624f878c87ff37e40a843e194d60e045224311a66a2b6a17bcb4306222d0215dc89f167d026659e8061168500d601a8099128d03fe5298a570402293204cc49f091a0efc5248035806a03fc2468099130605060a0854307f219fc04889a482831fcc15d814113422694100899a82830d1437b81411fba196c1419241069604bc35c826b186e0f8215dc33d134a26844868972806b03fc04c803507fe0aec162403587fe03fc16283ff01fe123401a8973202e268417b84099996266a17bc813103e201c3b1899b13320bdc26d8934806b268419e803505ea1f6c48387d1093612cc4cd83f50ad6177c06091a287ff03fc4c143f9868a1cf4331871508da1c4c372913b118502de246849f248e36943e987d51bf21e1425a8153221e016c07580a7014a041c05b87730ef10ec65d18a2d05ea4a5458042c38a9e1ba20cec34b076103fe07f833d033903fe07f8b0e85770d3c39b8663210e0aec23591c50e6503fe24f853f091a20543c28de901fe443c05388131bf2127c11c88dd108e054204cc0990586251a1f1c0ff07350b0e3ce82c282070d04378849f095e413479588150f0a057c08182928587292404cc09905860f8c1fc84c913490fe604c898287c71fcc04c82c313060f8c94b8dff00c213244e343e381320b0c24683e3093643044cd43e3895e20546ff8061133d0b0e04c89a28347173c39d861c81330f8c246849f095e20546ff8785102637e4148833d221e37a407d83f922321c1c31a8581042619dc135809905720ffc1618b1b0122351c93680eb0345100624f84af102a204c795904d02be1f2c02d8af285870cf424f84af102a1e146ff8707221e084c37888131e561f2c1618d5887ff0d3c2e7873b200a27e43504099891a0cf433b809887c70f8c1fcc48d093e12bc40f8763248e2c621f3d2190d463c4c2ed85d509b2199c93286e887c7123419f849f095e20546ff867707bf018458a43d98ac2023c20043cd811e22d41b58ff287970a4c93643c38d5609821d8c19f09a9037e24f84af102a1bc41a084bf02be037a1d2c36d12a50bde14184eb05ee35e21cdd26d0a76426a1c6c9851f3a26321c2c63522a90e06091880908c23caa1b7c36f0aee33921b7c36f1e8e34b21b7c1c5086634e20a0c2831ffa0504087436d8fe642fa0a0c141139d0d4658d8f9b159d0c6e089866f22a9026e25788131bf220546a38091213649b40af85750a1e1a3c22187570f6e026c1ec43158ba224ca188ca57088a2c92182cadb04be2b6217bc11909a1068e2878dff1c16188c6ff86f10682425c705815f0f9613942ba8a0c821b1234086408983de068461b808903de009c28a850d03463bbc1da841911650b564e3897920ae270a164d1cf10290aee39b90ae84470eb46e440898112088a15ac33d091a051a155c1a30aa607ba147c26303fe0d0c83d427d891614dc24d868d05ee1b5c429885510b61ecc3df8dff0fa2441c7d684ad0bce0c143834241898e130c362422f8b8e15ba101c56703e106ee58583f71675064e149815082b3021c38840bf9392273482b897c8127173430f4007800e0d444cd4007804a01cc00380930f3a02fa077c66901c6044c2b0808f080e1e5c8c4845107a502fe02f89a5093a200c4d180930bc60aac4b9819303761bbc38f92470b7616e4348822e8127017c4018983264e2c648228b1b05562b3c1a08405110e1e146ff81471c1603ec31a82bb03862c3c7bb819311be107c38f80bf02a1001e003879d0126001c3029327083a2c6446e80df86820c52049c073000e00940498099962e127c47a8b0e81272c5c317849f1632237458780990a7e2c6c8268f2b1026205482b80911a8e02c405a81190f0a2b3c33f85ad051e101419384ef1492410c15a81b0800f01cc01289830636044c20e831105924cac21489a110f6113c4d2901712e60bd40159235211e)) (q (ReplayFast.packedGroup 6 0x56c1cd4147825604f20a0c05b130504e68bc81190f41016e07b848d00b6041e4a392470fb61f445eb84b313360d6c2b5405b883a127c257881f0ec620543c28f2b209a491c45e805b006a22846f6932f006603ac08380950ef904ce07780bc823b2a6c54f8905155103de07b848d006a260c24f84af102a1e1408e40f78f3a03da050c33304f2028207bc11b058a03dc5eb89991faa38b404c878513461f5435d89a107d21cdc12e8974820b369408289ab066e256208ec11d14963f5451a411d856a2c3c0828a9c823700d44b240f7902a207c3c287631faa491c4a440efa002158c48c40bd811a09cc07440b98e6e19842848b5908f10296178868d0d8102861768180813702445eb40999faa1e1440a88d50721024617d931880ff3e6c6f786ba80f3069485c8e55015d011e1338569099e011a033c33115c1018e71d844a806b1234148806300ce00d40504067891a01fc0488291006a01e4003849b1e5612bc08c8123103e0dc4033407f812201fc148803500e6001c05c82c1013100f601e858d0135026624d84af103e1d8c92388151bfe1e144098f2b023a413405a80b303ea337447c80a5014e02645a186f11c1618f420040999e56047482680b3013102e61488035000e01cc03f809109363cac2578123103e1d8c9238adb04362b62048c07901220b4c048807f052200d4003849b095e0efc40a88130506295452b80b78626452a048c07f052200d4003849b1e5612bc091881f148a432c51f407f891a0a4401a800700f201fc24d8f2b095e048c40a881f0f0a1d8c9238de901f60e3c567407f852200d403c80071e56048c03f854307f2074c33f8091148d01fe1488035000e126c25788150f0a01cc795812300f22904417838f01f637b452888d9163501e603f8291006a01e424680a1800e332c044c81f0ec6022203fc94700f312341488035000e126c257881f0ec620543c280731e560474409904d016a02cc03f8079083a028492380a599ba08146f4910f11ee0572050c29119ba08140a381491152057203cc291006a001c03c8bd7103e1d8c4a38089a48e260a03cc063052200d403981f500fe12340038bd71e56204c40a881f0232048c3d98dff0ec6491c04480a105ee0d3403c804503161d24874917e81432f5c40f8763248e204c6fa8ff504362cfa044c26515ad01fe03f82c100c60cf4148803500e607d42468007209a2f5c79580b3102a207c08e87850ec6443c92380a7011201d458d80998de60244347840081130d14148807f00c6123401a800717ae20543c28de901f60dcc32d8283248211040398f2b0232207c3b19247102637d482680b101122c6c1a6807905ca0c8c255854b0a560f6c201886507e5022646c8ff5167101fe0318291006a12340038bd71e56207c09180678ec6491c5674063852200d4003849b1bae292201ac03500ce44348e48179022619a46fd82b91f9e018c0718567234a39d480187450b4e0acc34d84d90afd018e886811300c618141ba80ff00fe03da033c067134200d404c80a101721234044806713360e1449a40998112019c04c89a112e612341e087db0fa2102204cc067134200d420780990112123403380a512e60f043ea89a314ea1532052c0a5013202240338749016e25ec04c8089014a019c4d18777133d02de2468267230e25f47e88978814b0264044806712a2253c22783a48133019c044803500c61814052848d028200d40318605013102964a589430936241a044c98300cf00d424f80670cd2443415f80ff0272099c05c811900fe12d46fc8813011204cc01080af091a12c41fa9084811319a4089860501de0f9c0718745234901fe13381130cd20ae405e81a11f7e095418b92f280cf019c05b8333052200d420e811b014a00d405b806702360c6a033c07f016e00d4033806301720db2033c07f016e00d4033836d063600d2033c07f016e1234033803504720a44044810307c2298a03fc0b706660a4401a841d0c0a028403f811b014b110c246849f248e1f4c3ea8df90f0a12d40a98ded265e016c07580a7014a041c3bc89130e95046e20d80fe81430674050407f80ce0a4401a80b7093e181403f84b5023203fc135848d083a046c49540ff811a41aa03fcdf90fa601fc21040b7806a03fc24680b70142019c12f82bd05060d2c40a89211f5d097e0318b1881ff097c07f426f86a22c4212fc48d016e019c1358291093e00d4302826f04be24aa149c86110d637e43b0829284bf337420e825f102509be3028b1884bf2054137878c81ff2b3c58b8381162103965968b3f07022b62044c0b9011a09ac37b8345101e49ac12f90c90bea180c2cc86bf062e14a404440b7891a00d4046849f022604f408c8d3280cf00d414880e50542019c07f806306da107411c80b6870b136c7448cca86db1234199849f0522044c20e811b22aa18d41b68705070a10f4430436d9996298a08dc48d0666204c40a881f1bf21e143b184b506da219c53582ff13a903fe0338291006a107411c80b700ce0a4401a80ff0666039420e8239091a046c21184b5070a0db624f820500fd03fe15080350133044c24a866f101e49ac3a3834f087610e427d84750822136439a925f0b49019e15080e5006a019c14180630696123407f809908620f7c4308f8b06da2c6a04cc03501ca0a84033828300c6) (ReplayFast.packedGroup 6 0x10e40268434800f0104003891109660b2640f876325722c6a003c041091a001c2e4807307922ce43ce89c2800f1274020848d095e204c40a8df50f0a001c795904d1fea073c02e80730f3a01ee46c8aa280bb37d46fc86f3091a0ce4410913902b6025401980fd05c9001e24e84af103e1d8c4098df505924aec03d800700b90b264c588d912a903e64c083ef12e102fe4c0844f132901060068271091a101402081ff0ba206cc060903514120fb47998317061a0d2c0ee8865073a2144074816b03ae028c0948d1f070603e42c080fb215602fc24f810c808301040a48b8105921e7458b42c9893a057e4c683d1139105260af80410e8600342028271091a0c0c164849f209a037c25780b11686205419989070f0a052417f80a3017a28c2164c96d0592126c0e74303891a12746a384af040216b440a81cf0c3a37fc2c09097154e1e744b5415f80820034202827102be2e043a18b17091a0c0c2d6861d0b0216fc5bf4303826a2dfa020c041162e2e043ce849d1bae2632020c041001a16741a38405091a0c0c4d2849f1e56413425781190162205440f87850ec62c6c13884db265e0f040518233017a03a418f831913e2020c01c4303891a127410081cf05ef375c54e404182be2e04202815f1342010440a888717ae2dba020c6f3067200342ce8347080a09c42468785104244e40518233046207cc1858295162e127419c8291001a09c492e87010b5a0104504415f891a057c4d2849f095e207c3b192bb1635057e19c848d0de612742578813102a207c6fc8df50f0a1d8c4109139257600cc07e8983213649b40af809505cb28e429d4103847212341e08103160a37dc56542d3939a3d4c4b642cd859a263c7a98960859b01ec6d3844f136e19fc4b58261017d0aee71082bb25762d0a15dc00d091a4aec15d8e5f131d0b264c883d113990aee95d82ba85434aec7069022845f0d1c2ce87390e26188430e84f3045d03be047840504e21744060836901d20d2c15090d70aca03bc504413386960a8480081710265043e08788a4841f1674107404981c6012211ec271068e167439e912d047a1c4a161c0ab11210afe35287510ba617642838f390585087610e817e857b0d340fb8f6085330dc4121812b0296043c273428f868e125414c8a13068e1f3a0fbc5050eb21122079c6f904c60d3c1478e1301e60fc42cf81f724510ae6141924108e10ad60b8864e854309ac493428f815a0a3a12fc441000d097624f82cc843b1a744f3421b80e629b20e9c20d0019073e1488006815702ac37141a180020872001c6a7000506762478640831f06dc44441839f460c22052c3f709363fbc0524181893e0b2425741639596415c54b415da57a1fea0a1d32713062a7458b8b19093e15020a0c08f026f15840c1412786222cba005c4a907264bac005412585f20bb4497411b89362072083d32b12ca1a644d140cb8ac23c6a050caa5153e0e0454540899646026459f4011964a02645a0400d801a00444c180b1091a413202dc961130a38b44c74035891a1d92008c333001a02c44da8947006a046c02d80110112268495a89a28113046c008848d0112268404c8ccb1332050c4cd401188ee00443a989730142268a01ac947006a259492387d50f0a3f54083899880234a5c1998785019637b47ea89ad00221b5207bc12709c5032e3c28e111faa26b202ec96912da116c0394021a02a16b44154011853a0602006c0f7001a008400880cb080a063c02e849f091a00d474f8dff162e2a748118b18819700844c14011804203dc8228983091a2c6c00880b9962e0804588803d91361fea008c0f7001a00840088983163629242028035153a29ec01e8b111036221c48f8ace807b0cf4246904523ee2b3c0e7803d1631018644489f2807b1bcc01e40218f3a008202ec5cd1e3a3ccc39d80cb0aaa419c30b4021801a008402e8333091a00d44ab8965128e07d49238da50fa61f546ff818f13461bc4546870480bb1e7402dc48d128e269404490c28043003407b826b00220d3c2e7838b20ba017410384051e663c74010808f0a7a03a2010c34f20ba0fb403881bd1e3a3ccc7818e8510ca04dc2e1837f086d0046006826b01ee00d402d808f080e03a42e8835b24363ccc78e853d002200842948163062e249c2b290d901de3c6c3a186bf0e1213a202dc00d04d603dc20281b30ba20fb47998f1d0a5a219403880f521a60f74462853d0e8602f42f0400d80b62c54030814100b603dc0ce8a49093e29ec46e8035153a12340ab904d1e5612bc58c80b50166046440988151032205c24a8df90f0a1d7c3ae82b5221e03ec01980fd0eb600343c080b9162e05e4092879711ba280458385350a66057205cc7c9061a02e20ceca49091a29ec58d85b708b60f247658873140204643c2880b056905762f785f10b62162431d84c10d061b42053cf330a4a1e9a030c05b162a029c0a0805b01ee00d4524848d093e12bc40b875d102a37fc3c288131bf20ad40308a9d01f62c6424a815d162e05e45678f03143219fc4f9853705fa1b5a0bcd0f105e205445888119081e12a421c830308ad057641184b9217503ae8788ace814f12340a0849f095e20543c288131bf208e402d8035163649b484d80a71146277451a40a7902637e493688150f0a123419e82b5221e029c0758df90de6)))) (q (q (q (ReplayFast.packedGroup 6 0x73c66588150f0a028c99780b1017314ac0068acf069a0a2a012c4030e361ffc012830504c9029604e809b014902ce003808f06660d646d287d301f60512052c49f05ed027604d8983037e073c4b2409b8022001c19c808f012312340c092071e5501ee587835b162100962e684ab063a224c3ac861b0aae140200ec86110d637e43b0815306ca2082008c0991332001c008835b1335004619c848d0236260a004c149091a00240088073003a073c3ce807b1551007624682010592332a008c009000e0074012809100220d6c59740918012009404c849f091a02e45874089963e0d6c59440258672127c003808f05f604e200ec48d0136080458d400982920024039805b003a009202dc96912c20d244b6401d801212340df801c801302640a48339000e016c0048075093a02242e28982811326ac1ad89b280eb26e41ad89ae80b70ce4246820102362642023c48d001a08040239047236e221c0448f7721cd011e59688e90305011617d8700808325ac227896c803b26444b08201039d00264ac835b12b5001e00480070f3a2c1a004c993000f001c0068feb000e1234006801d008a01040048291004a01cc795811902461e7459c88f315ae055c1a68f6103ee2cfa004c041093e011400e8007091a00340e9804714fe2ce44798aa507ee1d9411284b1095602d40598b21102620546fc815102320ee459f828f15ae43c45958ed90d66222c00440478f3a0102022c01d000e00341388045039e01cc24d8bd7102620546fc804702be43c43ef8a151605011e03a80be808b007458b801d1576001c00e8041008a001c24f8333001a09c4246904d095e0f1c20284ab0b9a02c435b82f905da14ac5178b03011a20b4449809c8083268400ec007091a003400e8041052200940398bd7102a207c3c28dff0ec6011c3a4805b0702037c3ce8b3b15b214d423882832402377a02dc00d0686016c95c838d215a382c4c58113014618d42739195126209f44b74047800e1234006804707023cac08c879d012214d45678343069a0a0c7b086b5089213148c985691921024615e8ad4808f2f5c40f87632572260a020c01d00821d24023879d012201cc55188ad02ae2a9a048c48d093e12bc40a8dff1c4206ec1134047808e12cc1fb898b138a0a844b44047902a37fc02389611c42263a023c81f0ec60244738896a8083011c3ce8a9d0082011c3ce848d093e12bc40b875d102a1e144098df9000e026489c80fb159e2c3c24a8178808f01040068347003a12340238815102e207c3c2875d0ec64ae44b0898b11a625bc29a82f1014a1b644c38635081e0132023c4b307ee267a020c00700821e7454e800d01320a3c5874041801a001c00e804112c20264147898480830ccc020896907ee23fa020c007001a026414789ab07ee33e200ec007091a00341388041008e0a440e7825f00e62f5c40a881f0f0a1d8c05f80e50702413479580df016210ac199932f080a007405180bc81cb2f5c40f8763102a1e1400687df00b502fe138859d111e1ce41d3817b033608bc2f985c71229011e0208007001a09c4246804501f2011c05f848d093e12bc40a8dff013238840728b23150212a420785cd209a07ac75b40f9800e01140838142808b1ffc0064041800e0d34022804080b712344c783331bda4cbc57080fb0146139c49f4041800e00343ff8041001a001c3ff848d093e12bc40a8785008e016c05fc0df154d016e003834d001a09c42468821014610142e6831d0eb2217c30d823109ee0c8a023c48d093e12bc40f8763102a1e14199904d06ae4cbc05882fb05fe028c06f89e1080a02f2020c107131e258402d874d0ffa261a00ecad915c227ba003c00d000e098c02380410e8e00745868b61132e02fc04687eb0e020bd457240bf96be2d842b89013141500760238b4b0082011c0068007169202fc00e848d15ba20ec3448a011d05007600680bf04c600741a587eb1cbe15cc3e981ab035230dc7be8b0725762aaa05fc0f9124602fa023c047008212340818b411746272c19983f7070d040e0208047001a001c131816307ee12cc40a881f0f0a1d8c08182bb07822c6a15dc48d15b64cbc6f684db2576028c07d89f109ce2a62081c041000e0034131804702c60fdc16684b3103e1d8c40a8dff102614d43a3801d0fd6248c2b882bb1956040c70a8aa8859b00344c884b3103e1d8c26d83c112821fac4bf4163891a2cf44e3904d093e3cac058890702320bfc1d8415d893a1234213405d893a12340ae4047893a0034003823900821234023805d07ee12c44098815103e37e43c2876302c63a0c72f82cd218a219c6fa800d04c637e438b8e5f088e165444d8851164220947ea8aa4859b49b42468ad711a20d7a0b1c48d1d02263202ec00d093a123459c89c3066601742e484b080bb204c45d8e5f15f9011e24e800d000e098c020848d00ba0fdc29a8455095a204c40a881f1bea37fc3b1804705760b3472f8ff501be058c57888250d2d0b3624682cd0019011e0208747001a377c2b88325008d017624e800d091a415c2578813102a207c6ff876300ba0aec16a8e5f01be2bfa16ac98b089e271202ec48d093a0034257881f0ec620543c288131bea37e482b823905aa397c9368ff52136233456a805d15de0b8454a860515d50b564c582d5257601bc4b4404d892a) (ReplayFast.packedGroup 6 0x17624f84b10eca20e440980b10b5a3f14193404d81c6127c246800d068e1fb474386610d022324026847508fa017450084b10eca204c40a80b11bf21e140538151023201bc554913901f610ec846813c80df127c24684b1102637d480c807280bb2cf45948bd723ee204c56a904910ca0c9a02dc79d0011011e25582be808b0b1c1018e3702e60e22004c983001a0024131826d04e2001c16287ed008a011c4d14045801a001c3f68333091a016c02289570ad6268c3788e7109da4c7c6d287d30faa1f642c0863501f6056c3d487590876267c49a83790bd6160c159805712ca27942a78e7480af1bc4708829d054a0c2c0e681d103f2015c0c8876a80b7001c0e192810cf604644b28957126a03c44b94045891a016c6804025868e3a1c3308495087610e41bd84130586029a004c009130500760ff8347004a198434284951d0e22140de804d143a0e7c2ee8f28801300740048045091a023c060840301d2028c997878b10da1e1440a87d5001a07fc02e89a325da2664716858117ae25946f98f77236e266a02ec48d011e0034491809b12e61aec1798965021224d2022c00d00123fac14b8009001a001c020856b03cd010606081ff080a40d42e88132803b00340048feb000e1074020849b093a41d403a881b0d02070c4bf89cd12da00748ab4041801a001c004804501823fac2468041011e100c1ad80e901464cbc3c2878b0faa205443684b100ba1d144d190ab1c1618d48d2806f03922592037c06f0bce04d44d2406f83c624ea02ec48d011e030420180e901464cbc3c18df5001a3fac00383471246026c743822b2392080c80d81250b5a1bbc4b64041801a07fc003848d01c615ac2588815103e1e1400e87631bda03ec0128040808b03047f584050366174407a80ef1f8900264c18009008a011e1e8849b039e26647168964808b0024022835b008e016e24d899a808f001c0068009008a011c02d8e7112ca1f7c3ea405b891a00341488e711b4a4c7c27687d501f618d42c090e708761d643de837905664532023c009008e255c4d283330b8a267a023c41d001a001c22980470936127483a81cf00ea206c4b6801d22ae25fa023c007001a114c0558045011e04dc2b080db06f20dec1ca8397002a009c32a828d01ee449c726867f023e011c02d8187197624b202dc34325e5011e14887dd030e1c7c354897e808b0ccc00e91988013268c0228047001a001c3f68dd70936073c0828008808f003400384050422268a022c0451346001c199800d0cc21254023915b0806023c246932f1bda028c07d80e9087610e41bd84130585011e00680070fda12340718681001241d4023856b0961011e00683471d0e19841998813102a207c3c287631bda0d5c07d829f052a0a8c01281f3044230343e54045801a001c46489a2808301044b5401d801a1e146ff90e7003a37b2020c00d0d7625f43f581e3127d00961a38661110a10ea00ece0b1cce43ea008cb3b0c122c7a004c05b00e5001e246800d000e023c00482630022100c06080e901461e2458b4011801a00247f5804100ba00940228b1b001a0024131801d0212017400384030182406c2d68343008200940228011010a3b2c4398119108a246c215401d8082017401280450022127c006800904c6001c047848d08060264023801c808b0044006800904c6001c04780450e020bd417f806f021227b44f7836113e102168038ace803b2d0c00e8e2080df2a5c2278a9880bb0104008800d001207fc1318007011e0d2c3f580bd00de017407b808507ea0272042c49f091a12c40ae8815155238a45a1405d80ba231a037c0450e020bfc4f1844f13c1010600680091fd6003400481ff04c60d1c003808f00de01040128747010a0264910922b0212100c060901b10c6008a04cc011001a00241318007011e100c0608099155217f4050409984321c02042c011001a0024246813f01624132020c06f001a0d1c008800904c6001c0478495016612dc3a38e470b2e142c020808506b60282042c70105ea0bfc15589d880df003400482630022001c0478099008a2c3c003800d00120d1c24a80b30e8e391c38a859f0b2e19642858403018228aa020c1ff04c6023c1a587eb027e06ac73180d311ce095a008c9a1001a00247f5800d00120104037898f002225841a182630e862644042896f200e2114439408584c631146fb406f801a0024008804112c203cc0379045132225bc80388770fa212dc29f8984808300340048feb010a0044006800904c601041a180b9017b0d0c0ff82631bee0004116807c810b00340048feb066600440068009000e023c2468923017a02ac04d897b010a043c2d140bd92da24344af40b981720f044bf844f12f902e63e987d51bea2114169900712f902ce0ff8263080e0e0c10b820f02ea15940ed8a08814b40ac2ea876c813b03040748255035205aa04dc263080603040b280e8804b003400480ef000d00260048b1701662684004c09b013a127c0048007011e123400680a50686073c12f838101be413479580b102320094138826d1bae02e43a4842b13f611c4141817d090a0dba05cc40301710096246809d014a073c66588151bfe1e1404d8f2b0232413405880df0702097c0068343000e100c24f8009011e03a4051932f021a03ec01280bd0e920ae421540bd891a)) (q (ReplayFast.packedGroup 6 0x26c44e091e712b901d600182af172d01760018037013601d40538b9517361cec4df914700061cec01b8ac700ba2be497b8279024643c433f8791159a1f0c167818b023e46aa053c00300ea004c04d80b317222b0c4dd83c515ea1a9405384ab0ea2174c2ec85070dd23ce455a855d08f62882053c003014e2b0a059c003156e01d4001809b0e761bc422991471c9e29641bb8ae6814f38b45c3407f800638b45a74075800600dc5ba800316e2000c0538b7701360244001840516d62674250807f15ce02cc03a40a78006004c5b58ab7133a029c5bb40b980062b1c02e87a515f101d600184050fba1c7c33f8037079a001c03a89d70fa6078a059c2391ce2011602287d2814f0234250833306d6456c705921d05463562050c0031582259c8fb8a928137026c04ec00316e5026e04892b50133000c01b8b748123000c55b40898f322af2042c4930666219c1ff917880f7000c01b40738fca18d44088da91bb901be254834f0c1e095c10385c2805300a40378dd307663702037c3b714f10196001829b16662a8417e89f680c339340d38e5680bb000c958405b80062c4a02bc0030e4901362478fd0808f1a7c3f1403d80062842012c025138100d619d80c706a9009603f8976803b000c5698b330496262200dc00324e100461a18fe70485003619c829102ce1ef48778009854e44e2003c5d1036603047e24003801a001c0088263008203047f5805b0012127c24680031636006c047840301d2028c35e8b188037003404d801d1631000e006801104c603047f580ab03fe016c004849f091a248c00183a3011e100c07480a3015a009409384af1a8e204c00d85ad0212093a012c88d24c5006e24f848d102620543c2882115164cd408e4003801a0044003826300823fac02d809b00062c6c0038663001a0044004849f091a12c44098df51bf2098c02081ff1b4e057438b867f1095000e004849f091a016c00680070022098c020809b096220543c288131bf2248c1a38feb003607fc4678da71072057433f85ad062e2c3c1128a8b266a2a7c00190370b2a0e7410e401d83fe127c24684b102ba24f440a401b801a0044131805b0012001c246841d1fd60304020801b011e100c07480a3003a0d048568b1b0f061a4c6fc8e5f00c1007602d8b19001a00447f5805b1636003400889230036107402d804d0011006e00680070022098c02080c11fd602ac0ff805b0012127c246809b003a12c458d8813102a057472f8df911360c344228d4e8023002424f848d095e00340038011004a002402d808f00ae00d402e801b0016204c6fc80471a9d006e25584030156023c35280650ea20a6401e85d30bb2006c0959163004e35fc280854f06f9006e1738797003606c202ecb43008f0d0404840358022016c004849f091a011c0128011011e001c09b856101b63ddc1ca8397200206c401a4057801a001c02d87ed16360034003823d0022016c004849f091a011e02384af102637d448e901500e616dc02e4047804a00442018007011e002424f848d001a00f43fd80459bf237d4193909b14e2405201ec26d00890096003801100b6002424f848d001a107401e8099004a2c6c023807b09622c641a0806f0f1e1e4c3c28dff0f524874705870714f62c5446e80fb0c6a16042c185eb08761d641bc82b30dd2159c2a789f3082244ec02b8a9c80f7204c6fc806f81d601ea030c08921e22b52012c7ed004900f6008805b000e003438d8025007a2c62026c07b23ee2b3a01ec0090e36001c24f83cd0cfe3b3485b811910e616443cb4025880602ac04783471d0e23242cb80250222042c0de82c3072e0fb48f583d2806b001c08f805b00c1004602d8009093e001c246800d007a00d402680110882073c4638453013612c40508814802300d402d8007001a0044042809a8023002424f805b009a21646fc8035000e123400681510022049c2158453013a10ba008c04d006a00f400680ab00b6002424f8007002202745918b43044a12ac14c8aa680230034003800900b6127c24684b1102a01bc0558b3d002212ac14c8aa280df09c42298b430fbe231a026c03500b6001c00687ed163500d601e805b001201340378441039e00d41fa8887014337fc45540358882073c253849f091a12c401a8839102602c42d690cf1e6601cc20283c900222a8a037c71b00b6002424f806f07ea21646fa807504dd01be004805b091a003401a8839016201cc0378b150b5a09c42028fc5047d0136004805b093e001c246800d068e08f404d84b1006a369c41c804d102602c433f85ad094e16548678df9206e000c1ce84151e66039c0bf409b94022c52026c00d000e08f402d8009093e123425888131bea01cc037804d00bb08ec594404d8012123402d805d080a2c5201ec05b0012001c246803d140201bc0268b1b049219ea026c00900b6001c01e8a0100de127c24684b1102637e402680e3013a2cb404d90f115b1027653d88dd02ad026e0038009093e123425888190ebe016c5538b0b16860ce42558751012216b4046825913f500f602d803d162a026602d8007001a02162298b1a807b016c58a80070012016c026849f091a1014042803d093e12342578813102a37e46fa815302a24054058842b0b5a3c74799854c810b127c246881b0ff601d66fc8df5064e054c80a886514dd) (ReplayFast.packedGroup 6 0xccc1a18faf0faa3ed40e6835680370054006807b05060d3442f86af0d6a06641a18e0b212e18d42c082b70eb21dea00ac00d06860a44055807b002a006c0a28153012e02f409f84930682129402081831f321a2443988771f4a1e146ff87951f3a0f2a020c2831f5e21cc3c790b7202a3fd4936909b0cfe16b40b18119016209841738f11085221bc038870e803701ec0cc805901720054006804109260ccc03d874306860a442529165063e0a0c02581cd06ae48d484785a10d9202143e98635083e028c00d841d123a45bc11a8d98809702ac142815905060c7c13690d51fbe387c85a852101ba146c0304041801a0d0c13180c1021220d40e6807d1bed005603d819900b602e402c8333001a005413887df233100562528333002a17140154015801a0d0c0f380fb03fa46042498291002a160401b855104c6030452f832909be037480d4015894a1bc419992ed2156218414980331bf2056c1f1400d80b60054020807b002a031409980ab00060084043800d080a103c101812d023204bc094816b02fe03a435d80b122bd010603d813306721eac0b940158156000c0108087001a01ec2498335002a01040f091df10da1d8c02591db00ad012e0e783568083008400a83350926003420280030156080c08c812f111a073c056835701d21f4c3ea80b11bf237fc0a791df02ae190c0a44015866a0084253800d080a000c0558041099a0054207881b03b207ac101808b023222340e980ad06ae03a43e980b11bf2053c0d5815d060e03f200ac003001a1014010807b092e012c22981db066a02ac00a81ed0aaa186c2d6807f0cfe1aac38e88790ec60d5c0e981d9058d01fe2aa840500f640dc374815909fe04dc014807e8097129c05586fb0d3a10549759037025a05640b58c3707ca03a2006c025001a01ec0d3814315724ad40638493000602ac0f38e2d01f6035c1ad881b03b2034c09e87690d52223431a804a801b02642498059041a016c04881e7001a0a8c98f408b81560234045888d0407103c4704201815a35f205fc0df031a060a053c61b0c4217343a1407f817e01fc05341d98156021e0ac8087111a105c04380830276035481088eb04020c3c0ec823284030c3c90141ff866a3f4a0fec287201d07ee0c382f3007907e608082ff021907de041808d036107ce02d81e795be0262009c40505d1000e001801283c7000c36941e18006195a0edc003105100b6001802c83a7000c17741d1800644d20e7c00325490736001915c8393000c8d541c38006392a0dfc003119506ee00188a68367000c51941ab800625720d4c003150d069e0018b9a8337000c5ce419980062dd20cac003170506460018a72830f000c573418380062b4a0c0c00315ed05fe0018af882fb000c5b2417b800626a20bcc00315d105d60018b1c82e7000c5c5417180062e320b3c00314c105960018b6a82c7000c593415f80062e520aec00312ed055e001896682a7000c4c44149800626f20a2c00311d9050e0018b30827f000c5994139800628ea09ac003154104ce0018ac68257000c56441278006290a092c00314cd0476001894c8237000c52c41118006293a087c00314b904360018a648217000c44a41078006287a082c00313bd040e00189d68203000c4e940fd800624e207cc00313d503ce00189f681e3000c51240ef8006289a075c003143503960018a2281c7000c1fe40df800629f206bc003170d034e0018af4818f000c5cc40c5800626fa05fc00316b902f60018b368173000c5bb40b580062e82059c003173d02a60018b46814f000c55740a18d66470a04dc1db076a096a04bc0031669015e3a1805680eb05c41a18e1f04f63cfa01bc003150500ae0018b70804b016c010c0990013000c55b8037004201740048feb000600941768799148500960018777001a2532004c03700ba0094001820d002600248f0800d89260cd43788867211e48d401587d30faa18fc32485830f66056c3c2921d01fa040414e87cb012e02a43b8874b03fa1b3c05a85b5033100260018e2d09260cd4378895d12ee26a473882ed04f21aa43b487d30faa423c0b386350f7e3e5c04b8009001a03ec08081fb011a454a01bc00300ba008401b88b91582259c2518799006228ec7f5821a806f000c010809b00ba178c009803722e6009425587510b5a0d34352805923c2124c10683350de2219c847923500561f4c3ea80a30b02160c3d9815b0f0a487407e8101053a1f2c0f98097046602a4187877105c61d2c0fe818b016a091202cc0031339009600184931fa225345308a33114e0162010c00300ba004c01b8021158e2e545d0832f094226fc2e280b9150e078494182f90fa6289492387eb14cd0086001805d066a00845648ac112ce12843cc80a10b8a28ec10d8e5f11050086001809b00ba0cd4009802109261f747168fd1014e0304012825d00ea405438f85ad016602ac1b4830d106a211417782ed0f1e02340628ae902a206f48a940b38006290c34a8a60804b000c01289b0814f000c053825d00ea171438f8a850d2a29ca010c0030bc600dc3a28003066a124c3ee8fd1016603041a580bd004229a493980d68043000c0f0802105f2035c4e940bd800626c44e0894d09421c842d683688167000c2498fd1014e0974059892900622a22059c4930e3e19fc0ca40a78006))) (q (q (ReplayFast.packedGroup 6 0xccc1ac87990faa02543ef816680930ccc062874102bd01162d3804383a2363201bc11f200200d603e8001005100b63218034804735ac6b8807319ad007600e8134800701ec001819880330114923400380b600b403d800b000600dc0e88273007a29dc04e40038006006402d8283005a107403d800b009209ac1338ffd03ca0f0c01581d1008600f4011886901020e843af85f10bda0fd42d683fa8093000c00c805b00f6002c01b81d105b2016402480b8806f016c420802c8033006402c4031824e0bcc0804019805a019c00c805b00f60664026802a8033019c018802d04e6016c0fd8099091e08e416f803d030e02740c68405203e352439d8019017100c6018826b006d019e005811a805b00b41398031805601ec00581d1006204448998040806301ec0cc84931fa2016a016c17d001600c4016803d04d601d4207807b013a066402d8333006e016408d82ff00ce07d406987d50172009c20291db0b9a3c740c380b1018d01d60058031007a02d403a809d00b602e44278164816b026404dc0ad013502a6088812702ce225c08e40898222059c8da811c80eb03840018113001600f48aa8003022600b4135800b0ce2197403a840701a214ac28040758ce20a0c03a808924ae003c25586c706461ad42e0856f07420d9c30a80dc80eb19c41a68283056201d405482e31ec221bc036906d06de185403e40a98e4e1ad42b7836e80eb1b1c8ec83230d6a17042b78367197e185479e883f01b900b6005807b000600ac0508749022600b404780e700ea3d0c1bc81d10b4e0dbc90f8d3a805b01ec01580a10e9215c40168db30152025c088858b0b4e379a054c2ff03f21e640cd40a1820203c43cc80f281130a0c7a18f3b1e7d00c601880030016003403d8121221a05cc0ba810f02f205ec00c81708063000c018807b00160284015910d02e61e640874031800601ec005826b0112028416c8333221a0d640b98171006205ea044c00b00060224050d10d02e9022604c80ad221a05ec0bc80eb0112065204dc03d00b6061c02c81650113128c091917703bd020629c80a880f30ecc0544077875a02a2039c3a9015101c6134809a80df173c0374055801a0202003c405000d013e25480a0804f124c2a6401989260eba006d031004e0034819804f01be0444013813500f6025c001802b00323562027c03700f6013c09281f500aa05fc21f8645031616b486d9246809f009c001804f027201c46ac82ed024d01c63fe8e2d021d013e027805f0e7640f202fc79900550156013807b000635641769033011200aa027c07b004e4a040e9804f147a017c0d4849303663f4c2c5805480bf009c03d804f147a4a044188071012207d4940802703a60d543e9883100f6000c02f81c902fe30447cb4071800604048a4812680bf0d4c02ad0330055013e940883100f6009c0018097030603cc06f8111026a02fc13c8d45017a02d2021c1d10f0e05f2013c05b00be002c015807b02361e640cc4023811e008c2b0814101b609ac437818f0079008e03d800b011e169c0e8803d004e033c7bb8022804f01ec00581d10b4e09d42ad8de102521d12002c4f7226d0006027850300e2427c02a8e6700860ef409980791c9a03a41c4800101ee05aa000c0791c9a3ad41418503009e0e2403b81330002427c73383bd00860154074800500e20cb407b80ff004e0b6c0da8209065639d428f8073013901de027909f1cce0ef402a81330a0614b402180e900f2393403b804f0a060e240968eb505ba2792096c503009e0e242088001043e0c0411487e305ae3cbc3cb40798a06013c84f80551cce0ef4099812d000a010c07490a504560e4c1de804301d20e240cf807920d504b6281804f025a002c0c4412d8a06013c84f8043000a399c19680550266067c0968251049a0ef486a82ad027a03a41c98078825b0ef4055c61b005635d409680aa82673ddc060804f00e2393407b8902825b35d42f485eb1b1500a601483d5015104a678185a70bae0aca090c3c325010426120914e80fb0f4c03e80a881bb0f3c89080a881af002c08e404b86b21f4c378815b09264ad43ea87851bf2012c8da40d3866a0d5c3e984a522f21f543c28dfd09264ad410240c785ea0b2c755409589460cd437891b506b21f4c3ea8df902b61e140a890ad024202541dc409b8b96026a05ec33b0de207d40b49308816f124c1b183ba816b1cec01540ad866a0cfc088407f8246057a03ecfc900fa01fc67540ab9b0a179c6c340a39aba34840e38d84811739b426940878de61bc405a4085826a05d47168096803f04d40c1801f02e901fe1d58cee80fb0edc1114075887646f473c83d480af00c41ac404b8946064a024c0311ce1010603d812480630a0c3e980b70fa9006e261924c802b052c03a401180f61d22005c00d00f6083400a84ab1fd6006c0f980fb0022002c02d80590f36059425190f102fe06fc0188190801702ac214800b02b2012409e82011119006e02d833321ea016c006801b0096026470586350081012e00d805b002a3fac00680ab00f609dc18b828510be056433f804b033606a40bf83c105ea1f4c3df8fad05a21fd4078404b802a01ec18b885f001a0a1c14283210036016c19984ab0686124c70590970c6a160415a81cd06ae423c3ea80a30fbe22c4871827103421d242a587328083) (ReplayFast.packedGroup 6 0x395c1cc8cd71aca014c0368d1d1f6617ec0178d8e800f002c01d80090002000c03d8f930092003400380110085012604d8026808f00b40884031800200ac02387990061011e000802b0eee02a2009c001001a0044009400980160022020c00100f600543a24009801202340048f890006000468e802b00f6015405040098012000400a8062806700040194009801600040048033802200a6001807b00890026004803b001a007600e8033001600a2019c07b018a01fc0bf402980f6337400e803b001a0004015802d01ae02240d98111037605341ae401d80760034000802b003a00b406b800b036604440dd816709460d7200ec07b0092025a004c03b005200247f5801d004e00b4054810d02220bd4093401d9fd60004008834f0056000c03d84a9002602142af84f7245a0282004c0010052004401d8003003a004c03984f7245a002200ec021003900a601d800d004e00a4016c001005620344308df9005a42ec0a9402d8002017a014c03b1fd6046a013c03b00f6031404b817f02be128c0918feb0552010200cc001005603f40858103016e03ba009c34f014900260728001002201ec078810500ca49fc93a4007800201ec9274001801600640008007001210140018013004e07047a185611f1200ca013cf4310de009c06e8f4d001e41b2013c52f1f0d004e00c800700121014001807b1a3a00a40e381c5004e004c66a8d570a4e04540554013800e0024013886f000634740148019038a000420285610026013466840278006347401480190372071401f80131989006600380270076002420280f301fa040400c80ee8027002400380130002009c01d85491aae00b401bc0031b0500b636f86e1046d00a60018d58804f004c000880500b9004e000807d0012001c01d800125020092003c007000600042028013034600ec01485550ba203047998027008e120a014c003002607a2003c0010026101400180cb000d009e00084050006187437080aa8027002418a80990b02425c4308001200a000c05c928300b1002601b800180b6002c00481b70002004c00a83148027018405c400980c202e400a80010006173c1a78529080a017404c8013007a00240468027034a03fa013c0af2109004e000801300020d3c2e792590d5a013c202805d000614a404c803d011a009c016802900de24dc03883b500d206f46fd8aad0afd00a620280030ab202ac27d8028805b000c03d8ebf0a3213e4055402781fe2234175923480270d3c2e792590d5a017420780030a5202640f181cd039e023408980ff00ea0464446807102ee065c05880c900a210b40a780270f1d0006030809900f6004c01d80b3256a00040954013802a004c04e82f5030d004e25585cd0132101402e802d0226124c00a85e3000601ec12381ff0c6a160400980a70096103c0f5835b087210ec04f8ed104163ac2016c099002a073c033809d030e00b4048406180c201ec38d803b0132000400440618e3600e401d404d99a601dc6b74037880a02342b180368077013404c800b015a016c02c809d017200ec0c3404d809a018a02bc07b080621942d381d11cce015a026c003080a013403092e12002158c01a4061809a10140308003062a407c041806b01fa03e407791f7020d020e202800b009a000c7a18141006501360058061011a00f418a8405203e000c045808d0099018603183d9080a1334253800b0106021c0308e4d04a61e9c0f54087880a000c08f803d010e022c7c481c08117015468e40878066399c035408387b2101400183150ba203d40468563011600a2031c00b000601ec04940559ab206e46a0401d803a058a01cc12f010e01ec0018083011a015409d80d5019a04c40ac80c320220c6401c4055811a002c02a84a7063e0a0c144815907ba02ec7ff80d907d6024c801886f00c5024e3a28044810f04bc09e80fb03e5021642180730ae1018e00a843f00ca1d0c6b2405d810e026437f800b00ba024c0428063016a3b1a042c0990dfe002c02e809300c6021c04a8084816b178c025409581321bfc005805d0126000c043834d0e52497c88b85a90025024e001873b1d8e46c40498013062e0c342b185fb2479018e043816302ea054c04c813f002a3e74031818280bb021c2f1801500ba060c0a9817502c6045c09a4093800610140494087813205f40068087002a060c0ce8180810f003402d8837013901e60b084fc805f00bc7bd816c80e701cc2ac802a80e7000c04c86ff09e215642ae80670e92437202bccf71ba201cc6e2403b894a00ea026cf051f1204247c3403b85ea1a2481440339ad235cc03c8cd2800300540058199017210142f180030522021c19982c10002015c08e400186664bc40ad8df509260d6498f85bf0faa13942c38785243a42b40198215042634743e580ed0c4a0a043aa87670fc21fe436d803b01c6145c6b38d3f1e86075400081b719a241bc6b6401580b601ec02a8015069a002c001804d010b178c02591b080eb1564875404b813a012c0ce81c280970ccc0e1805900960592026c74900890056026807500fa00ac0a990fd06e200340b184a300f6025c352827f02a6000c046801502220dac406407d801a009203ac04d00f640143a982d901090136006804d200a0b64010404d80f600340128371023201240158025000601343cc80d6809b)) (q (ReplayFast.packedGroup 4 0x2c0194001800a0004001800700824ab40058009011a07bc0f880570069002600280010056000c03d80a11aca362404081cb011e335a003c009003a009400380270006023400290d5008e000c046800521aa000401587990235001e0078001005601ec01d80270de2124c0088007221a0284018817502a6060c0b181110816048c251880d0b1621840068df908d221440aa83d70162177c24c4011801e009c001802103a604d4079801f001601e4054400f8016000403d803d03a20014000800300f600340d781ad0986006c00781850145003600280010056000c01f8d43011e14440408d848013003401d400780060ca47f5803a800b00040028011006d001600380090a42000c02080150132004c01c81f7004a005c2b381b10032051c6b28cd700160014289401781320024000800300f6219400b864d0089005e00485210002000c2b684f50045004e003804100121484000819f002615b40b784f30dcd004e0038009033e0104000802b000601ec047800b0182100c05080e91aca335c88e8512800f00ec0038e4f000e00ec00080110dbe3c0a003c0070012002c2908001000601ec7268e5700da004c00886df002e057c01681668027000401440078012001c0eb8073036e00ec0ee85210002000c03d800d0952004c2b480111c9a) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27151 : (runProg 6 (evenMask 217) (s27151,get4 s27151 0) p27151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 53] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h38 h44 h64 h72 h76 h80 h92 h96 h102 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s27151 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),Z5375,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2062 103),Z6288,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2876⟩,⟨⟨(R (R Z167 u8 8) u12 12),(R (R (R Z4220 u38 38) u79 79) u102 102),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1278,(R Z5540 u96 96),Z1278,Z1278⟩,⟨(R u109 Z2324 109),(R Z6600 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3000⟩,⟨⟨(R u14 Z476 14),Z4568,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1437 u12 12),Z5704,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2557 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3176⟩,⟨⟨Z930,(R (R Z5258 u79 79) u96 96),Z930,Z930⟩,⟨(R Z1759 u102 102),(R (R Z5815 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2734,(R (R (R Z7671 u24 24) u44 44) u108 108),Z2734,Z2734⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,(R Z5408 u112 112),Z1128,Z1128⟩,⟨(R Z2157 u44 44),Z6426,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2892⟩,⟨⟨Z244,Z4317,Z244,Z244⟩,⟨Z1322,(R (R Z5603 u96 96) u112 112),Z1322,Z1322⟩,⟨(R u45 Z2394 45),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3030⟩,⟨⟨Z530,Z4663,Z530,Z530⟩,⟨(R u93 Z1494 93),(R Z5735 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2605 113),(R Z7507 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z968,(R (R (R Z5282 u38 38) u79 79) u102 102),Z968,Z968⟩,⟨Z1815,(R Z5868 u112 112),Z1815,Z1815⟩,⟨(R Z2781 u102 102),(R (R (R Z7705 u44 44) u92 92) u108 108),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1169 u24 24) u31 31),(R (R Z5445 u38 38) u102 102),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z2189,(R Z6484 u24 24),Z2189,Z2189⟩,Z2958⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4476,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1360,(R Z5638 u112 112),Z1360,Z1360⟩,⟨(R u49 Z2505 49),Z6801,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3049⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5207 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5751 u96 96),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2651,(R (R (R Z7571 u24 24) u44 44) u108 108),Z2651,Z2651⟩,(R Z3312 u96 96)⟩,⟨⟨Z998,(R (R Z5306 u79 79) u112 112),Z998,Z998⟩,⟨Z1848,Z6012,Z1848,Z1848⟩,⟨Z2815,(R (R Z7748 u44 44) u108 108),Z2815,Z2815⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1228,(R Z5494 u112 112),Z1228,Z1228⟩,⟨(R u45 Z2298 45),(R (R Z6532 u64 64) u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2984⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R Z1407 u92 92),Z5668,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2525 49),(R Z6834 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3089⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5236 u79 79) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5787,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2671,(R (R Z7640 u24 24) u92 92),Z2671,Z2671⟩,Z3337⟩,⟨⟨Z1028,Z5350,Z1028,Z1028⟩,⟨(R u103 Z2009 103),Z6120,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2835,(R (R (R Z7826 u44 44) u64 64) u108 108),Z2835,Z2835⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1088 93),Z5380,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2083,(R Z6360 u92 92),Z2083,Z2083⟩,Z2880⟩,⟨⟨(R u72 Z179 72),Z4263,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u93 Z1292 93),(R Z5580 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2330 45),Z6616,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3006⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4601 u38 38) u102 102) u112 112),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1477 29),(R Z5713 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2577 49),(R (R Z7258 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3195⟩,⟨⟨Z934,(R (R (R Z5263 u79 79) u96 96) u112 112),Z934,Z934⟩,⟨(R Z1763 u102 102),(R Z5844 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2747,(R (R Z7677 u24 24) u64 64),Z2747,Z2747⟩,Z3456⟩⟩,⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨Z1138,Z5412,Z1138,Z1138⟩,⟨Z2171,Z6440,Z2171,Z2171⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4361,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1329,(R Z5607 u96 96),Z1329,Z1329⟩,⟨(R u109 Z2420 109),Z6668,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3034⟩,⟨⟨(R u76 Z542 76),(R Z4705 u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1498 93),(R Z5739 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2615 113),(R Z7516 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3244⟩,⟨⟨Z979,(R (R Z5293 u79 79) u112 112),Z979,Z979⟩,⟨Z1822,Z5978,Z1822,Z1822⟩,⟨(R Z2785 u102 102),(R (R (R Z7715 u44 44) u92 92) u108 108),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1181,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1181,Z1181⟩,⟨(R Z2211 u44 44),(R Z6499 u92 92),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z2964⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4492,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1370,(R Z5646 u112 112),Z1370,Z1370⟩,⟨(R u113 Z2509 113),Z6809,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3054⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z5215 u79 79),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5757 u38 38) u102 102),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2659,(R (R Z7587 u64 64) u92 92),Z2659,Z2659⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z1005,(R Z5310 u79 79),Z1005,Z1005⟩,⟨Z1863,(R Z6028 u64 64),Z1863,Z1863⟩,⟨(R u103 Z2819 103),(R (R Z7776 u44 44) u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1234,(R Z5502 u112 112),Z1234,Z1234⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6548,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z2988⟩,⟨⟨(R u72 Z402 72),(R Z4529 u96 96),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R Z1411 u92 92),(R Z5688 u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2529 49),Z6842,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z894,(R Z5243 u79 79),Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5800 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2675,(R (R (R Z7645 u24 24) u44 44) u108 108),Z2675,Z2675⟩,Z3352⟩,⟨⟨(R Z1037 u92 92),(R (R Z5354 u38 38) u102 102),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u103 Z2024 103),(R Z6168 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2846,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1102,(R (R (R Z5385 u38 38) u102 102) u112 112),Z1102,Z1102⟩,⟨(R u109 Z2115 109),(R Z6403 u24 24),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2884⟩,⟨⟨(R u72 Z186 72),(R (R Z4277 u38 38) u102 102),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1307,Z5591,Z1307,Z1307⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6630 u44 44) u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3012⟩,⟨⟨(R u76 Z500 76),(R (R Z4611 u38 38) u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1486 93),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2587 49),(R (R Z7342 u24 24) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3205⟩,⟨⟨Z943,(R (R Z5267 u79 79) u96 96),Z943,Z943⟩,⟨(R Z1791 u39 39),(R Z5853 u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2757 u38 38),(R Z7688 u92 92),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3795,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1144,Z5417,Z1144,Z1144⟩,⟨Z2181,(R Z6456 u24 24),Z2181,Z2181⟩,(R u113 Z2934 113)⟩,⟨⟨Z300,Z4431,Z300,Z300⟩,⟨Z1351,Z5614,Z1351,Z1351⟩,⟨(R (R Z2459 u16 16) u64 64),Z6696,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3041⟩,⟨⟨Z554,(R (R Z5197 u79 79) u96 96),Z554,Z554⟩,⟨(R u29 Z1502 29),(R (R Z5743 u96 96) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2628,(R (R Z7539 u44 44) u108 108),Z2628,Z2628⟩,Z3260⟩,⟨⟨Z985,(R (R Z5298 u79 79) u112 112),Z985,Z985⟩,⟨Z1830,(R Z5987 u92 92),Z1830,Z1830⟩,⟨Z2791,(R Z7720 u92 92),Z2791,Z2791⟩,Z3531⟩⟩,⟨⟨⟨Z87,Z3857,Z87,Z87⟩,⟨Z1192,(R Z5460 u96 96),Z1192,Z1192⟩,⟨Z2235,(R (R (R Z6508 u44 44) u92 92) u108 108),Z2235,Z2235⟩,Z2970⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4501,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R Z1382 u31 31),(R Z5656 u96 96),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u113 Z2513 113),(R Z6821 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R Z5220 u79 79),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5772,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2663,(R (R Z7612 u44 44) u108 108),Z2663,Z2663⟩,Z3320⟩,⟨⟨(R Z1015 u24 24),(R Z5316 u96 96),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1868 u108 108),Z6068,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u103 Z2823 103),(R Z7790 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u72 Z1243 72),Z5526,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2316 109),Z6564,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2992⟩,⟨⟨(R u65 Z440 65),(R Z4539 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1417,Z5696,Z1417,Z1417⟩,⟨(R u113 Z2549 113),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z920,(R Z5248 u79 79),Z920,Z920⟩,⟨(R Z1733 u38 38),(R (R (R Z5807 u38 38) u102 102) u112 112),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2679,(R (R Z7659 u24 24) u64 64),Z2679,Z2679⟩,Z3372⟩,⟨⟨(R Z1041 u92 92),Z5362,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u103 Z2028 103),Z6224,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R (R Z2866 u24 24) u64 64),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1117 u24 24),(R (R Z5389 u38 38) u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2128 109),Z6412,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2888⟩,⟨⟨(R u1 Z206 1),Z4299,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1315,Z5597,Z1315,Z1315⟩,⟨Z2382,(R (R Z6643 u44 44) u108 108),Z2382,Z2382⟩,Z3023⟩,⟨⟨Z512,(R (R Z4619 u38 38) u102 102),Z512,Z512⟩,⟨(R u93 Z1490 93),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2591 49),(R (R Z7494 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3209⟩,⟨⟨Z955,(R (R (R Z5278 u38 38) u79 79) u102 102),Z955,Z955⟩,⟨Z1800,(R Z5863 u112 112),Z1800,Z1800⟩,⟨Z2771,(R (R Z7696 u64 64) u92 92),Z2771,Z2771⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3811,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,(R (R Z5434 u38 38) u102 102),Z1148,Z1148⟩,⟨(R Z2185 u108 108),(R (R (R Z6468 u24 24) u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2949⟩,⟨⟨(R u72 Z329 72),(R Z4449 u112 112),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1356 u92 92),(R (R Z5621 u38 38) u102 102),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u49 Z2493 49),Z6770,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3045⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5203 u79 79) u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5747 u96 96),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2647,(R Z7556 u64 64),Z2647,Z2647⟩,Z3292⟩,⟨⟨Z991,(R Z5302 u79 79),Z991,Z991⟩,⟨(R Z1839 u44 44),(R (R Z6004 u44 44) u108 108),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2802,(R (R Z7729 u64 64) u92 92),Z2802,Z2802⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1197,(R (R (R Z5476 u38 38) u102 102) u112 112),Z1197,Z1197⟩,⟨(R Z2239 u108 108),(R Z6523 u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z2978⟩,⟨⟨(R u72 Z392 72),(R Z4515 u96 96),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1401,(R Z5661 u96 96),Z1401,Z1401⟩,⟨(R u113 Z2521 113),(R Z6829 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5228 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R Z5779 u112 112),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨Z2667,(R (R (R (R Z7636 u24 24) u44 44) u92 92) u108 108),Z2667,Z2667⟩,Z3327⟩,⟨⟨Z1021,Z5340,Z1021,Z1021⟩,⟨(R (R Z1894 u38 38) u39 39),Z6080,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u103 Z2830 103),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3886,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u29 Z1255 29),(R Z5532 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2320 109),Z6584,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z2996⟩,⟨⟨Z455,(R Z4551 u96 96),Z455,Z455⟩,⟨Z1424,(R Z5700 u112 112),Z1424,Z1424⟩,⟨(R u113 Z2553 113),(R (R (R Z6975 u24 24) u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z924,(R Z5254 u79 79),Z924,Z924⟩,⟨Z1752,(R (R Z5811 u38 38) u102 102),Z1752,Z1752⟩,⟨(R u113 Z2713 113),(R Z7663 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3412⟩,⟨⟨(R u29 Z1056 29),(R Z5370 u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z2051 u38 38) u39 39),Z6260,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,Z2871,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1077 93),Z5376,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R u72 Z2063 72) 103),(R Z6292 u64 64),(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,Z2877⟩,⟨⟨(R u76 (R u72 Z172 72) 76),(R Z4232 u79 79),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u93 Z1281 93),(R (R (R Z5554 u38 38) u102 102) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2325 109),(R (R Z6604 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3002⟩,⟨⟨(R u14 Z477 14),Z4588,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1438 u12 12),Z5705,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u113 Z2558 113),(R Z7110 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3180 u64 64)⟩,⟨⟨Z931,(R (R (R (R Z5259 u38 38) u79 79) u96 96) u102 102),Z931,Z931⟩,⟨(R Z1760 u102 102),(R Z5838 u112 112),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2736,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),Z2736,Z2736⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3767,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1131,(R Z5409 u112 112),Z1131,Z1131⟩,⟨(R Z2158 u44 44),Z6428,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u49 Z2895 49)⟩,⟨⟨Z247,(R Z4325 u96 96),Z247,Z247⟩,⟨Z1323,(R Z5604 u96 96),Z1323,Z1323⟩,⟨(R u45 Z2395 45),Z6656,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3031⟩,⟨⟨Z531,Z4671,Z531,Z531⟩,⟨(R u93 Z1495 93),(R Z5736 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2612 113),(R (R Z7511 u24 24) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z3237 u31 31)⟩,⟨⟨Z969,(R (R (R Z5283 u38 38) u79 79) u102 102),Z969,Z969⟩,⟨Z1818,Z5870,Z1818,Z1818⟩,⟨Z2782,(R Z7709 u92 92),Z2782,Z2782⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1170 u24 24) u31 31),(R Z5449 u112 112),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z2205,(R Z6488 u24 24),Z2205,Z2205⟩,Z2959⟩,⟨⟨(R u103 Z342 103),(R (R Z4478 u38 38) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1363,(R Z5643 u112 112),Z1363,Z1363⟩,⟨(R u113 Z2506 113),(R Z6805 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3050⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z5210 u79 79),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),(R Z5752 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2652,(R Z7572 u24 24),Z2652,Z2652⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z999,(R Z5307 u79 79),Z999,Z999⟩,⟨Z1854,Z6016,Z1854,Z1854⟩,⟨(R u103 Z2816 103),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u72 Z1230 72),Z5497,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u45 Z2300 45),Z6536,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2985⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1408 u92 92),Z5670,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2526 49),(R Z6836 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5237 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5788,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2672,(R (R Z7641 u24 24) u92 92),Z2672,Z2672⟩,Z3339⟩,⟨⟨Z1031,Z5351,Z1031,Z1031⟩,⟨(R u103 Z2016 103),(R Z6124 u24 24),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2840,(R (R Z7830 u44 44) u108 108),Z2840,Z2840⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3724,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1091,Z5381,Z1091,Z1091⟩,⟨(R u45 Z2084 45),(R (R Z6376 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2881⟩,⟨⟨(R u76 Z181 76),(R Z4269 u96 96),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1293 93),(R Z5587 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2332 45),Z6620,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3008⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4602 u38 38) u102 102) u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),(R Z5715 u96 96),(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u49 Z2578 49),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3196⟩,⟨⟨Z936,(R (R Z5264 u79 79) u96 96),Z936,Z936⟩,⟨Z1765,(R Z5845 u112 112),Z1765,Z1765⟩,⟨Z2749,(R Z7678 u24 24),Z2749,Z2749⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,Z5413,Z1140,Z1140⟩,⟨Z2172,Z6444,Z2172,Z2172⟩,(R u113 Z2927 113)⟩,⟨⟨(R u72 Z276 72),Z4423,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1330,(R (R Z5608 u38 38) u102 102),Z1330,Z1330⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6670 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3035⟩,⟨⟨(R u76 Z546 76),Z4709,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1499 93),(R Z5740 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2616 113),(R Z7517 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3256⟩,⟨⟨Z980,(R Z5294 u79 79),Z980,Z980⟩,⟨Z1824,Z5980,Z1824,Z1824⟩,⟨(R Z2786 u102 102),(R (R (R Z7716 u44 44) u92 92) u108 108),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3843,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1184,(R Z5457 u96 96),Z1184,Z1184⟩,⟨(R Z2212 u44 44),(R Z6500 u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2965⟩,⟨⟨(R u72 Z382 72),(R Z4493 u112 112),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1374,Z5652,Z1374,Z1374⟩,⟨(R u113 Z2510 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3056⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z5216 u79 79),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1590 93),(R (R Z5758 u38 38) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2660,Z7591,Z2660,Z2660⟩,Z3317⟩,⟨⟨Z1009,(R Z5311 u79 79),Z1009,Z1009⟩,⟨(R Z1865 u108 108),Z6032,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2820,(R (R Z7779 u44 44) u108 108),Z2820,Z2820⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u72 Z1237 72),Z5506,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 Z2313 109),Z6552,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2989⟩,⟨⟨(R u1 Z408 1),(R Z4531 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,Z5689,Z1412,Z1412⟩,⟨(R u49 Z2530 49),(R (R Z6849 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z906,(R Z5245 u79 79),Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5802 u38 38) u102 102) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2676,(R (R Z7651 u24 24) u64 64),Z2676,Z2676⟩,Z3355⟩,⟨⟨Z1038,(R Z5358 u112 112),Z1038,Z1038⟩,⟨(R u103 Z2025 103),Z6180,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2852,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,(R (R Z5386 u38 38) u102 102),Z1105,Z1105⟩,⟨(R u109 Z2116 109),(R Z6404 u24 24),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2885⟩,⟨⟨(R u76 Z187 76),(R (R Z4280 u38 38) u102 102),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1309,(R Z5593 u112 112),Z1309,Z1309⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6632 u44 44) u108 108),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3016⟩,⟨⟨(R u76 Z501 76),(R (R Z4613 u38 38) u102 102),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1487 93),(R (R (R (R Z5720 u38 38) u96 96) u102 102) u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2588 49),(R (R Z7363 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3206⟩,⟨⟨Z945,(R (R (R Z5268 u38 38) u79 79) u102 102),Z945,Z945⟩,⟨(R u103 Z1796 103),(R Z5854 u112 112),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2762,(R (R (R Z7690 u44 44) u92 92) u108 108),Z2762,Z2762⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3797,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1145,(R Z5426 u112 112),Z1145,Z1145⟩,⟨Z2182,(R Z6460 u24 24),Z2182,Z2182⟩,Z2942⟩,⟨⟨Z314,Z4432,Z314,Z314⟩,⟨Z1353,Z5615,Z1353,Z1353⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6704,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3042⟩,⟨⟨(R Z564 u79 79),(R Z5198 u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5744 u96 96) u112 112),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2633,(R (R Z7546 u44 44) u108 108),Z2633,Z2633⟩,Z3261⟩,⟨⟨Z986,(R Z5299 u79 79),Z986,Z986⟩,⟨Z1831,Z5992,Z1831,Z1831⟩,⟨Z2792,(R (R Z7722 u64 64) u92 92),Z2792,Z2792⟩,Z3536⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨Z1193,(R Z5461 u96 96),Z1193,Z1193⟩,⟨(R Z2236 u108 108),(R Z6510 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2973⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4504,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R Z1383 u31 31),(R (R Z5658 u96 96) u112 112),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u113 Z2515 113),(R (R (R Z6822 u24 24) u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R Z5221 u79 79),(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z5775,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨Z2664,(R (R (R Z7617 u44 44) u64 64) u108 108),Z2664,Z2664⟩,Z3321⟩,⟨⟨Z1016,(R Z5322 u112 112),Z1016,Z1016⟩,⟨(R Z1869 u108 108),Z6072,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u103 Z2827 103),(R (R Z7797 u44 44) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3614⟩⟩,⟨⟨⟨Z139,Z3882,Z139,Z139⟩,⟨(R u72 Z1246 72),(R Z5527 u112 112),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u109 Z2317 109),(R Z6568 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z2993⟩,⟨⟨(R u65 Z441 65),(R Z4541 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1418,Z5697,Z1418,Z1418⟩,⟨(R u113 Z2550 113),Z6869,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z921,(R (R (R Z5249 u38 38) u79 79) u102 102),Z921,Z921⟩,⟨(R Z1735 u38 38),(R (R (R Z5808 u38 38) u102 102) u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2680,(R (R (R Z7660 u24 24) u44 44) u108 108),Z2680,Z2680⟩,Z3382⟩,⟨⟨Z1042,(R (R (R Z5364 u38 38) u96 96) u102 102),Z1042,Z1042⟩,⟨(R u103 Z2029 103),Z6244,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2867,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1119 u24 24),(R Z5398 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2133,Z6416,Z2133,Z2133⟩,Z2889⟩,⟨⟨(R u1 Z207 1),Z4300,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1316,(R Z5598 u96 96),Z1316,Z1316⟩,⟨(R u45 Z2383 45),(R (R Z6644 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3026⟩,⟨⟨Z524,(R (R Z4620 u38 38) u102 102),Z524,Z524⟩,⟨(R u93 Z1491 93),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2602 113),(R (R Z7501 u24 24) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3211⟩,⟨⟨Z959,(R (R (R Z5279 u38 38) u79 79) u102 102),Z959,Z959⟩,⟨(R u103 Z1808 103),(R Z5864 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2773,(R (R (R Z7698 u44 44) u92 92) u108 108),Z2773,Z2773⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1160,(R Z5438 u112 112),Z1160,Z1160⟩,⟨(R Z2186 u108 108),(R Z6472 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z2950⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4467,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R Z1357 u92 92),(R (R Z5622 u38 38) u102 102),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u49 Z2496 49),(R Z6794 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3046⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5204 u79 79),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1507 29),(R Z5748 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2648,(R Z7560 u64 64),Z2648,Z2648⟩,Z3295⟩,⟨⟨Z992,(R (R Z5303 u79 79) u112 112),Z992,Z992⟩,⟨(R Z1842 u44 44),Z6006,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2805,(R (R Z7731 u64 64) u92 92),Z2805,Z2805⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3863,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1198,(R (R Z5477 u38 38) u102 102),Z1198,Z1198⟩,⟨(R Z2240 u108 108),(R Z6524 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z2979⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z4516 u96 96),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1403,(R Z5662 u96 96),Z1403,Z1403⟩,⟨Z2522,(R Z6830 u92 92),Z2522,Z2522⟩,Z3079⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5229 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R Z5780 u112 112),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨Z2668,(R (R Z7637 u24 24) u92 92),Z2668,Z2668⟩,Z3331⟩,⟨⟨Z1022,(R Z5341 u96 96),Z1022,Z1022⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6084,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2831,(R (R Z7820 u44 44) u108 108),Z2831,Z2831⟩,Z3618⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4217 u38 38) u79 79) u102 102),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1261 29),(R (R (R Z5533 u38 38) u96 96) u102 102),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2321 109),Z6588,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z2997⟩,⟨⟨Z459,(R (R Z4556 u38 38) u102 102),Z459,Z459⟩,⟨Z1426,(R Z5701 u112 112),Z1426,Z1426⟩,⟨(R u113 Z2554 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z926,(R Z5255 u79 79),Z926,Z926⟩,⟨Z1753,(R (R Z5812 u38 38) u102 102),Z1753,Z1753⟩,⟨(R u113 Z2714 113),(R (R (R Z7667 u24 24) u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3413⟩,⟨⟨(R u29 Z1057 29),(R Z5371 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R Z6268 u44 44) u108 108),(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,Z2873,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1082 93),(R Z5377 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R u72 Z2066 72) 103),Z6352,(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,Z2878⟩,⟨⟨(R u76 Z175 76),(R Z4252 u79 79),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1286 93),(R Z5572 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2326 109),Z6608,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3003⟩,⟨⟨(R u14 Z478 14),(R (R Z4593 u38 38) u102 102),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1469 29),Z5707,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2575,(R (R (R Z7111 u24 24) u44 44) u108 108),Z2575,Z2575⟩,(R Z3181 u64 64)⟩,⟨⟨Z932,(R (R Z5261 u79 79) u96 96),Z932,Z932⟩,⟨(R Z1761 u102 102),Z5839,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2738,(R Z7673 u24 24),Z2738,Z2738⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3769,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1133,(R Z5410 u112 112),Z1133,Z1133⟩,⟨(R Z2159 u44 44),Z6432,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u14 Z255 14),(R (R Z4336 u38 38) u102 102),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1327,(R Z5605 u96 96),Z1327,Z1327⟩,⟨(R u45 Z2398 45),Z6660,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3032⟩,⟨⟨(R Z536 u12 12),Z4683,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1496 93),(R Z5737 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2613 113),(R Z7513 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3242⟩,⟨⟨Z970,(R (R (R Z5284 u38 38) u79 79) u102 102),Z970,Z970⟩,⟨Z1819,Z5956,Z1819,Z1819⟩,⟨(R Z2783 u102 102),(R (R (R Z7712 u44 44) u92 92) u108 108),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1173 u24 24) u31 31),Z5452,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z2209,(R (R Z6492 u24 24) u64 64),Z2209,Z2209⟩,Z2961⟩,⟨⟨(R u103 Z345 103),Z4487,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1368,(R Z5644 u112 112),Z1368,Z1368⟩,⟨(R u113 Z2507 113),(R Z6806 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3051⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z5212 u79 79),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z5755 u38 38) u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2653,(R (R Z7577 u24 24) u64 64),Z2653,Z2653⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z1003,(R Z5308 u79 79),Z1003,Z1003⟩,⟨Z1856,Z6019,Z1856,Z1856⟩,⟨Z2817,(R Z7762 u64 64),Z2817,Z2817⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1231,(R Z5500 u112 112),Z1231,Z1231⟩,⟨(R u45 Z2302 45),Z6540,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z2986⟩,⟨⟨(R u72 Z398 72),(R Z4527 u96 96),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R Z1409 u92 92),Z5671,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2527 49),(R (R Z6838 u64 64) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3100 u92 92)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5238 u38 38) u79 79) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5797 u38 38) u102 102) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2673,(R (R (R Z7642 u24 24) u64 64) u92 92),Z2673,Z2673⟩,Z3341⟩,⟨⟨Z1034,(R Z5352 u96 96),Z1034,Z1034⟩,⟨(R u103 Z2021 103),(R Z6128 u92 92),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2841,(R (R (R Z7831 u44 44) u64 64) u108 108),Z2841,Z2841⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R (R Z5383 u38 38) u102 102),Z1095,Z1095⟩,⟨(R u45 Z2089 45),Z6391,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2882⟩,⟨⟨(R u76 (R u72 Z184 72) 76),(R Z4271 u96 96),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u93 Z1299 93),Z5588,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6624,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3009⟩,⟨⟨Z495,(R (R (R Z4603 u38 38) u102 102) u112 112),Z495,Z495⟩,⟨(R u93 Z1484 93),(R Z5716 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2579 49),Z7323,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3197⟩,⟨⟨Z941,(R (R Z5265 u79 79) u96 96),Z941,Z941⟩,⟨(R Z1788 u39 39),(R Z5846 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2752,(R (R Z7681 u24 24) u64 64),Z2752,Z2752⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,Z5414,Z1142,Z1142⟩,⟨Z2179,(R Z6448 u64 64),Z2179,Z2179⟩,(R u113 Z2928 113)⟩,⟨⟨(R u72 Z285 72),(R Z4425 u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1341,Z5611,Z1341,Z1341⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6672 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3037⟩,⟨⟨(R u76 Z547 76),(R Z5195 u79 79),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1500,(R Z5741 u96 96),Z1500,Z1500⟩,⟨(R u113 Z2617 113),(R (R Z7521 u64 64) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3258⟩,⟨⟨Z983,(R Z5296 u79 79),Z983,Z983⟩,⟨Z1825,(R Z5984 u24 24),Z1825,Z1825⟩,⟨Z2787,(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),Z2787,Z2787⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3852,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1187,(R Z5458 u96 96),Z1187,Z1187⟩,⟨Z2229,(R Z6504 u92 92),Z2229,Z2229⟩,Z2967⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4497,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1376,(R Z5653 u96 96),Z1376,Z1376⟩,⟨(R u113 Z2511 113),(R Z6817 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3061⟩,⟨⟨Z742,(R (R Z5217 u79 79) u112 112),Z742,Z742⟩,⟨(R u93 Z1592 93),(R (R Z5760 u38 38) u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2661,(R (R Z7598 u44 44) u108 108),Z2661,Z2661⟩,Z3318⟩,⟨⟨(R Z1011 u24 24),(R Z5312 u79 79),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1866 u108 108),Z6052,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u103 Z2821 103),(R (R Z7780 u44 44) u108 108),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u72 Z1239 72),(R Z5516 u112 112),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u109 Z2314 109),Z6556,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2990⟩,⟨⟨(R u1 Z414 1),(R (R Z4533 u96 96) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1414,(R Z5693 u112 112),Z1414,Z1414⟩,⟨(R u49 Z2531 49),(R (R Z6856 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z907,(R Z5246 u79 79),Z907,Z907⟩,⟨Z1712,(R (R Z5803 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2677,(R Z7652 u24 24),Z2677,Z2677⟩,Z3357⟩,⟨⟨(R Z1039 u92 92),Z5359,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u103 Z2026 103),(R Z6192 u92 92),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R (R Z2862 u24 24) u64 64),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R (R Z5387 u38 38) u102 102),Z1114,Z1114⟩,⟨(R u109 Z2121 109),(R Z6406 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2886⟩,⟨⟨(R u1 Z195 1),(R Z4293 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1310,Z5594,Z1310,Z1310⟩,⟨(R u109 Z2361 109),(R (R Z6636 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3018⟩,⟨⟨Z505,(R (R Z4615 u38 38) u102 102),Z505,Z505⟩,⟨(R u93 Z1488 93),(R (R (R Z5721 u38 38) u96 96) u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2589 49),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3207⟩,⟨⟨Z953,(R Z5275 u79 79),Z953,Z953⟩,⟨(R u103 Z1797 103),(R Z5855 u112 112),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2764,(R Z7691 u92 92),Z2764,Z2764⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1146,(R Z5432 u96 96),Z1146,Z1146⟩,⟨(R Z2183 u108 108),(R Z6464 u24 24),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2946⟩,⟨⟨Z317,Z4443,Z317,Z317⟩,⟨(R Z1354 u92 92),Z5616,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6712 u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3043⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R (R Z5199 u38 38) u79 79) u102 102),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1504 29),(R (R Z5745 u96 96) u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2645,(R (R (R Z7551 u44 44) u64 64) u108 108),Z2645,Z2645⟩,Z3263⟩,⟨⟨Z988,(R Z5300 u79 79),Z988,Z988⟩,⟨Z1834,Z5996,Z1834,Z1834⟩,⟨Z2794,(R Z7724 u92 92),Z2794,Z2794⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1195,(R Z5462 u96 96),Z1195,Z1195⟩,⟨(R Z2237 u108 108),(R Z6512 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z2975⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4511,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1385 u31 31),(R Z5659 u96 96),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u113 Z2517 113),(R Z6823 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R (R Z750 u13 13) u31 31),(R (R Z5224 u79 79) u96 96),(R (R Z750 u13 13) u31 31),(R (R Z750 u13 13) u31 31)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5777,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨Z2665,(R Z7622 u64 64),Z2665,Z2665⟩,Z3323⟩,⟨⟨Z1018,Z5325,Z1018,Z1018⟩,⟨(R Z1870 u108 108),(R (R Z6074 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2828,(R (R Z7798 u44 44) u108 108),Z2828,Z2828⟩,Z3615⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R Z1249 u96 96),Z5529,(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨(R u109 Z2318 109),(R (R Z6576 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z2994⟩,⟨⟨(R u65 Z446 65),(R Z4543 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1420,(R Z5698 u112 112),Z1420,Z1420⟩,⟨(R u113 Z2551 113),(R Z6873 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z922,(R Z5252 u79 79),Z922,Z922⟩,⟨Z1736,(R (R (R Z5809 u38 38) u102 102) u112 112),Z1736,Z1736⟩,⟨(R u49 Z2682 49),(R Z7661 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3384⟩,⟨⟨(R u29 Z1044 29),(R Z5367 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2030,(R Z6248 u24 24),Z2030,Z2030⟩,Z2868,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1122,Z5399,Z1122,Z1122⟩,⟨Z2136,Z6420,Z2136,Z2136⟩,Z2890⟩,⟨⟨(R u65 Z221 65),Z4304,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1317,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1317,Z1317⟩,⟨(R u45 Z2385 45),(R (R Z6648 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3028⟩,⟨⟨Z525,Z4651,Z525,Z525⟩,⟨(R u93 Z1492 93),(R (R Z5733 u96 96) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2603 113),(R (R (R Z7505 u24 24) u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z960,(R (R (R (R Z5280 u38 38) u79 79) u102 102) u112 112),Z960,Z960⟩,⟨(R u103 Z1809 103),(R Z5866 u112 112),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2775,(R Z7699 u92 92),Z2775,Z2775⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1161,Z5441,Z1161,Z1161⟩,⟨Z2187,(R Z6476 u24 24),Z2187,Z2187⟩,Z2952⟩,⟨⟨(R u72 Z332 72),(R Z4471 u96 96),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1358,(R (R Z5623 u38 38) u102 102),Z1358,Z1358⟩,⟨(R u49 Z2497 49),(R Z6795 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3047⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z5205 u79 79),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5749 u96 96),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2649,(R (R Z7567 u24 24) u92 92),Z2649,Z2649⟩,Z3301⟩,⟨⟨Z993,(R (R Z5304 u79 79) u112 112),Z993,Z993⟩,⟨Z1845,Z6008,Z1845,Z1845⟩,⟨(R Z2808 u39 39),(R (R Z7734 u44 44) u108 108),(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1199,(R Z5489 u112 112),Z1199,Z1199⟩,⟨Z2241,(R Z6528 u92 92),Z2241,Z2241⟩,Z2982⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1404,(R (R Z5663 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u49 Z2523 49),(R (R (R Z6832 u44 44) u92 92) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3080⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5230 u79 79) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5781 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2669,(R (R Z7638 u24 24) u92 92),Z2669,Z2669⟩,Z3333⟩,⟨⟨Z1025,Z5342,Z1025,Z1025⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6092,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2832 103),(R (R Z7821 u44 44) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3619⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4218 u38 38) u79 79) u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1266 29),(R (R Z5537 u96 96) u112 112),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2322 109),Z6596,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z2998⟩,⟨⟨(R u14 Z465 14),Z4565,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1428,Z5702,Z1428,Z1428⟩,⟨(R u113 Z2555 113),(R (R (R Z6985 u44 44) u92 92) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z927,(R Z5256 u79 79),Z927,Z927⟩,⟨Z1754,(R (R Z5813 u38 38) u102 102),Z1754,Z1754⟩,⟨(R u113 Z2719 113),(R (R (R Z7668 u24 24) u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3417⟩,⟨⟨Z1065,(R Z5372 u96 96),Z1065,Z1065⟩,⟨(R (R (R Z2054 u8 8) u38 38) u39 39),Z6272,(R (R (R Z2054 u8 8) u38 38) u39 39),(R (R (R Z2054 u8 8) u38 38) u39 39)⟩,Z2874,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1083 93),Z5378,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u72 Z2075 72),(R Z6356 u24 24),(R u72 Z2075 72),(R u72 Z2075 72)⟩,Z2879⟩,⟨⟨(R u76 (R u72 Z178 72) 76),Z4261,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u93 Z1287 93),(R Z5579 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2328 109),Z6612,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3005⟩,⟨⟨(R Z483 u12 12),(R (R Z4599 u38 38) u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1472 29),(R (R (R Z5708 u38 38) u96 96) u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2576 49),(R (R Z7127 u64 64) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3182 u64 64)⟩,⟨⟨Z933,(R (R Z5262 u79 79) u96 96),Z933,Z933⟩,⟨Z1762,(R Z5843 u112 112),Z1762,Z1762⟩,⟨Z2743,(R Z7674 u24 24),Z2743,Z2743⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3771,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1134,(R Z5411 u112 112),Z1134,Z1134⟩,⟨Z2170,Z6436,Z2170,Z2170⟩,Z2916⟩,⟨⟨(R u14 Z264 14),(R Z4349 u112 112),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1328,(R Z5606 u96 96),Z1328,Z1328⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6664,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3033⟩,⟨⟨(R u76 Z541 76),Z4691,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1497 93),(R (R Z5738 u96 96) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2614 113),(R (R (R Z7515 u44 44) u92 92) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3243⟩,⟨⟨Z971,(R Z5292 u79 79),Z971,Z971⟩,⟨Z1821,Z5968,Z1821,Z1821⟩,⟨(R Z2784 u102 102),(R (R (R Z7714 u44 44) u92 92) u108 108),(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1180,Z5453,Z1180,Z1180⟩,⟨(R Z2210 u44 44),(R Z6496 u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z2962⟩,⟨⟨(R u72 Z380 72),Z4491,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1369,(R Z5645 u112 112),Z1369,Z1369⟩,⟨(R u113 Z2508 113),(R Z6807 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3052⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R (R Z5213 u38 38) u79 79) u102 102),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1535 93),(R (R (R Z5756 u38 38) u102 102) u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2654,(R (R (R Z7581 u44 44) u92 92) u108 108),Z2654,Z2654⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z1004,(R Z5309 u79 79),Z1004,Z1004⟩,⟨Z1857,Z6024,Z1857,Z1857⟩,⟨Z2818,(R (R Z7769 u44 44) u108 108),Z2818,Z2818⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u72 Z1233 72),(R Z5501 u112 112),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u45 Z2304 45),(R (R Z6544 u44 44) u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z2987⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R Z4528 u96 96),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R Z1410 u92 92),(R (R (R Z5675 u38 38) u102 102) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2528 49),(R (R Z6841 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z883,(R (R Z5242 u79 79) u112 112),Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5798 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2674,(R Z7644 u24 24),Z2674,Z2674⟩,Z3351⟩,⟨⟨(R Z1036 u92 92),Z5353,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u103 Z2022 103),(R (R Z6144 u44 44) u108 108),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2843,(R Z7836 u64 64),Z2843,Z2843⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,(R (R Z5384 u38 38) u102 102),Z1101,Z1101⟩,⟨(R u109 Z2110 109),Z6392,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2883⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z4276,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1304,(R (R Z5589 u38 38) u102 102),Z1304,Z1304⟩,⟨(R u45 Z2335 45),(R Z6628 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3011⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4604 u38 38) u102 102) u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1485 93),(R (R (R Z5718 u38 38) u96 96) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2586 49),(R (R (R Z7336 u24 24) u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3201⟩,⟨⟨Z942,(R (R Z5266 u79 79) u96 96),Z942,Z942⟩,⟨Z1789,Z5849,Z1789,Z1789⟩,⟨(R Z2755 u38 38),(R (R Z7686 u24 24) u64 64),(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1143,Z5415,Z1143,Z1143⟩,⟨Z2180,(R (R Z6452 u24 24) u92 92),Z2180,Z2180⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4427 u96 96),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1350,(R Z5612 u112 112),Z1350,Z1350⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6680,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3038⟩,⟨⟨(R u76 Z548 76),(R Z5196 u79 79),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1501 29),(R Z5742 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2626,(R (R Z7532 u44 44) u108 108),Z2626,Z2626⟩,Z3259⟩,⟨⟨Z984,(R Z5297 u79 79),Z984,Z984⟩,⟨Z1828,(R Z5986 u92 92),Z1828,Z1828⟩,⟨Z2789,(R Z7718 u92 92),Z2789,Z2789⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1191,(R (R Z5459 u96 96) u112 112),Z1191,Z1191⟩,⟨Z2232,(R (R (R Z6507 u44 44) u92 92) u108 108),Z2232,Z2232⟩,Z2968⟩,⟨⟨(R u72 Z385 72),Z4499,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R Z1381 u31 31),(R (R (R Z5654 u38 38) u96 96) u102 102),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u113 Z2512 113),(R (R Z6818 u24 24) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3067⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),(R Z5219 u79 79),(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1594 93),(R Z5769 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2662,(R (R Z7605 u44 44) u108 108),Z2662,Z2662⟩,Z3319⟩,⟨⟨(R Z1014 u24 24),Z5314,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1867,(R Z6056 u24 24),Z1867,Z1867⟩,⟨Z2822,(R (R (R Z7781 u44 44) u64 64) u108 108),Z2822,Z2822⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1240,Z5522,Z1240,Z1240⟩,⟨(R u109 Z2315 109),Z6560,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2991⟩,⟨⟨(R u1 Z420 1),(R Z4537 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1415,Z5694,Z1415,Z1415⟩,⟨(R u49 Z2532 49),(R (R Z6863 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3105⟩,⟨⟨Z908,(R (R Z5247 u79 79) u96 96),Z908,Z908⟩,⟨Z1727,(R (R Z5804 u38 38) u102 102),Z1727,Z1727⟩,⟨Z2678,(R (R (R Z7653 u24 24) u44 44) u108 108),Z2678,Z2678⟩,Z3359⟩,⟨⟨(R Z1040 u92 92),Z5361,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u103 Z2027 103),(R (R Z6208 u44 44) u108 108),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R (R Z2865 u24 24) u64 64),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1116 u24 24),(R (R Z5388 u38 38) u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z2122 109),(R Z6408 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2887⟩,⟨⟨(R u1 Z200 1),Z4297,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1311,Z5596,Z1311,Z1311⟩,⟨(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R Z6640 u44 44) u108 108),(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R (R Z2381 u78 78) u102 102) u112 112)⟩,Z3021⟩,⟨⟨(R Z510 u78 78),(R (R Z4616 u38 38) u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1489 93),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2590 49),(R Z7489 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3208⟩,⟨⟨Z954,(R Z5276 u79 79),Z954,Z954⟩,⟨(R u103 Z1798 103),(R Z5856 u112 112),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2769,(R Z7694 u92 92),Z2769,Z2769⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1147,Z5433,Z1147,Z1147⟩,⟨(R Z2184 u108 108),(R (R (R Z6466 u24 24) u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2947⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4447,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1355 u92 92),(R (R (R Z5620 u38 38) u102 102) u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u49 Z2490 49),Z6766,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3044⟩,⟨⟨(R u76 Z593 76),(R Z5202 u79 79),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1505 29),(R (R Z5746 u96 96) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2646,Z7552,Z2646,Z2646⟩,Z3291⟩,⟨⟨Z989,(R Z5301 u79 79),Z989,Z989⟩,⟨Z1837,Z6000,Z1837,Z1837⟩,⟨Z2796,(R (R Z7726 u64 64) u92 92),Z2796,Z2796⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1196,(R Z5463 u96 96),Z1196,Z1196⟩,⟨(R Z2238 u108 108),(R Z6515 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z2976⟩,⟨⟨(R u72 Z391 72),Z4512,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1400,(R Z5660 u96 96),Z1400,Z1400⟩,⟨(R u113 Z2519 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5226 u38 38) u79 79) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5778,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨Z2666,(R Z7626 u64 64),Z2666,Z2666⟩,Z3325⟩,⟨⟨Z1019,(R Z5335 u112 112),Z1019,Z1019⟩,⟨Z1871,(R (R Z6076 u44 44) u108 108),Z1871,Z1871⟩,⟨(R u103 Z2829 103),(R (R Z7799 u44 44) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3885,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1254,Z5531,Z1254,Z1254⟩,⟨(R u109 Z2319 109),Z6580,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z2995⟩,⟨⟨(R u65 Z447 65),(R Z4545 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1422,(R Z5699 u112 112),Z1422,Z1422⟩,⟨(R u113 Z2552 113),(R Z6877 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z923,(R (R Z5253 u79 79) u112 112),Z923,Z923⟩,⟨(R Z1737 u38 38),(R (R (R Z5810 u38 38) u102 102) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2708 113),(R Z7662 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3385⟩,⟨⟨(R u29 Z1050 29),(R (R Z5368 u96 96) u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2047,Z6256,Z2047,Z2047⟩,Z2870,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1127,(R Z5403 u112 112),Z1127,Z1127⟩,⟨Z2156,(R (R Z6424 u44 44) u108 108),Z2156,Z2156⟩,Z2891⟩,⟨⟨(R u65 Z233 65),Z4311,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1321,(R Z5602 u96 96),Z1321,Z1321⟩,⟨(R u45 Z2386 45),(R (R (R Z6651 u44 44) u64 64) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3029⟩,⟨⟨Z529,Z4652,Z529,Z529⟩,⟨(R u93 Z1493 93),(R Z5734 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2604 113),(R Z7506 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨Z967,(R (R (R Z5281 u38 38) u79 79) u102 102),Z967,Z967⟩,⟨(R u103 Z1810 103),(R Z5867 u112 112),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2778,(R (R Z7704 u64 64) u92 92),Z2778,Z2778⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3820,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1167,(R Z5443 u96 96),Z1167,Z1167⟩,⟨(R Z2188 u108 108),(R Z6480 u24 24),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2953⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4475,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R Z1359 u92 92),(R Z5633 u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u49 Z2502 49),(R (R Z6799 u44 44) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3048⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5206 u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),(R Z5750 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2650,(R Z7570 u24 24),Z2650,Z2650⟩,(R Z3311 u112 112)⟩,⟨⟨Z997,(R (R Z5305 u79 79) u112 112),Z997,Z997⟩,⟨Z1847,Z6011,Z1847,Z1847⟩,⟨(R Z2810 u39 39),(R (R Z7741 u44 44) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1200,Z5490,Z1200,Z1200⟩,⟨(R u45 Z2297 45),(R (R Z6531 u64 64) u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2983⟩,⟨⟨(R u72 Z395 72),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1406,Z5666,Z1406,Z1406⟩,⟨(R u49 Z2524 49),(R Z6833 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3083⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5235 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5785,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2670,(R (R Z7639 u24 24) u92 92),Z2670,Z2670⟩,Z3335⟩,⟨⟨Z1027,(R Z5347 u112 112),Z1027,Z1027⟩,⟨(R u109 Z1917 109),Z6096,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u103 Z2833 103),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R (R Z4219 u38 38) u79 79) u102 102),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u29 Z1267 29),(R Z5539 u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2323 109),(R Z6599 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z2999⟩,⟨⟨(R u14 Z466 14),Z4567,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1431,Z5703,Z1431,Z1431⟩,⟨(R u113 Z2556 113),(R (R Z6991 u64 64) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3158⟩,⟨⟨Z928,(R Z5257 u79 79),Z928,Z928⟩,⟨Z1758,(R (R Z5814 u38 38) u102 102),Z1758,Z1758⟩,⟨Z2731,(R (R (R Z7669 u24 24) u44 44) u108 108),Z2731,Z2731⟩,Z3424⟩,⟨⟨(R u93 Z1070 93),(R (R Z5373 u38 38) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2056 u8 8) u38 38),Z6284,(R (R Z2056 u8 8) u38 38),(R (R Z2056 u8 8) u38 38)⟩,Z2875,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27151 ok27151)
