import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s40365 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7986667575) (lf 17181884534) (lf 57349)) (node (lf 846763051944411276) (lf 15033983072) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288703129) (lf 7896161319033439420456) (lf 106115288703129) (lf 106115288703129)) (node (lf 1777753) (lf 972891879123910736) (lf 1777753) (lf 1777753))) (node (node (lf 2751668233) (lf 3375385) (lf 9076770976141740277840) (lf 2751668233)) (node (lf 3825541159) (lf 7896125281440327368728) (lf 3825541159) (lf 3825541159)) (node (lf 1153027620231151800) (lf 8265006131814288850990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6376054815) (lf 7969633027961332547596) (lf 6376054815) (lf 6376054815))) (node (node (lf 663567) (lf 3424599) (lf 663567) (lf 663567)) (node (lf 61026049777679) (lf 8855301932278463594524) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 8855392024062220468288) (lf 15772262603) (lf 15772262603)) (node (lf 9003074085041038983332) (lf 9076626824669780443150) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 100615582834823) (lf 13087522846) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424759972) (lf 864777995108745246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 882790748645785614) (lf 14430150867) (lf 14430150867)) (node (lf 130307497500845) (lf 1153052356557783062) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1597579) (lf 7852597305) (lf 9076626837863919976486) (lf 1597579)) (node (lf 999903581552459918) (lf 6346391613663047041048) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1007679) (lf 95669054717996) (lf 1007679) (lf 1007679)) (node (lf 123709622509721) (lf 5534689829625983565832) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 11476787339) (lf 3227941) (lf 8781713156148537688168) (lf 11476787339)) (node (lf 101716168335525) (lf 6198817663272125448220) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953868503918561476612) (lf 8855401021365870575662) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 141302345490649) (lf 17181016076) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 29139004465171) (lf 3539297) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362461225) (lf 8855446047466539712540) (lf 4362461225) (lf 4362461225)) (node (lf 100344827939107644646129676) (lf 117661435084876) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911047) (lf 6789077440436839301140) (lf 16040911047) (lf 16040911047))) (node (node (lf 1253401) (lf 864786796906020910) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 123155906297886) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 10403102742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 130853024677926) (lf 1974385) (lf 1974385)))) (node (node (node (lf 13221568645) (lf 17248952513) (lf 9076689898154307928120) (lf 13221568645)) (node (lf 99517145063557) (lf 8264898033328603856920) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362575917) (lf 7896071249239915102252) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 130851011411976) (lf 1810643) (lf 1810643))) (node (node (lf 112710479093893) (lf 3522871) (lf 112710479093893) (lf 112710479093893)) (node (lf 1400875) (lf 7822176177757792567324) (lf 1400875) (lf 1400875)) (node (lf 14430036103) (lf 1080962874132250676) (lf 14430036103) (lf 14430036103)) (node (lf 1925349) (lf 82472901722126) (lf 1925349) (lf 1925349))) (node (node (lf 99516339658901) (lf 3424633) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 7084324430306089467934) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 8855446079352376918102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992019110461608) (lf 7969930269934786052116) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 84122774184073) (lf 107215269249088) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 8264925063722461151272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 14496235547) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363537) (lf 129755526299716) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 4764917767) (lf 3178761) (lf 7969930297422576746566) (lf 4764917767)) (node (lf 96218610196615) (lf 6715425574329711493144) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362592311) (lf 116559775957036) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 1153012773199069192) (lf 6241755165) (lf 6241755165))) (node (node (lf 43433863536651) (lf 3293511) (lf 43433863536651) (lf 43433863536651)) (node (lf 130303739125925) (lf 95667980976156) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638143173) (lf 12214452278) (lf 15638143173) (lf 15638143173)) (node (lf 7047258149) (lf 129751902421006) (lf 7047258149) (lf 7047258149))) (node (node (lf 17044108140563) (lf 878296495806578716) (lf 17044108140563) (lf 17044108140563)) (node (lf 93091568025196665124454420) (lf 6715425577628246376478) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436465229) (lf 972862740790706184) (lf 5436465229) (lf 5436465229)) (node (lf 13429734148749316948012) (lf 7305739397988488773654) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 237595) (lf 117653516173379) (lf 237595) (lf 237595)) (node (lf 35737953542169) (lf 7527136365566029725736) (lf 35737953542169) (lf 35737953542169)) (node (lf 122610110881991) (lf 1098968479434702884) (lf 122610110881991) (lf 122610110881991)) (node (lf 1108019665060905138) (lf 17181573200) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 77978150488493595035746308) (lf 135805928259798) (lf 9002758795676143108132) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 16107724912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864792845495992488) (lf 8265105207707556298792) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510288983) (lf 1044953871208480856) (lf 6510288983) (lf 6510288983))) (node (node (lf 11342520455) (lf 3375389) (lf 9003056057440805912656) (lf 11342520455)) (node (lf 57728185999399) (lf 954846689524039704) (lf 57728185999399) (lf 57728185999399)) (node (lf 140750441906360) (lf 7896125293534955274286) (lf 140750441906360) (lf 140750441906360)) (node (lf 14967038111) (lf 7674521151578461880332) (lf 14967038111) (lf 14967038111))) (node (node (lf 663561) (lf 3359067) (lf 663561) (lf 663561)) (node (lf 105015105872015) (lf 7896125283639350624284) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679437) (lf 117660629778496) (lf 1679437) (lf 1679437)) (node (lf 7047274567) (lf 9076689875064563744782) (lf 7047274567) (lf 7047274567))) (node (node (lf 118208171532435) (lf 783720904101576748) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 7822338308443889827870) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 1044920335231418382) (lf 14430134419) (lf 14430134419)) (node (lf 62129856700463) (lf 108862657576996) (lf 62129856700463) (lf 62129856700463)))) (node (node (node (lf 1409359877) (lf 1693418338057388088) (lf 1153035864956862502) (lf 1409359877)) (node (lf 1351843) (lf 7822131139562495524888) (lf 1351843) (lf 1351843)) (node (lf 1548467) (lf 7822230229749414133804) (lf 1548467) (lf 1548467)) (node (lf 14564368537) (lf 82472499068936) (lf 14564368537) (lf 14564368537))) (node (node (lf 1155085) (lf 3211559) (lf 1155085) (lf 1155085)) (node (lf 128105521160359) (lf 7084261378811794538524) (lf 128105521160359) (lf 128105521160359)) (node (lf 14295867589) (lf 131953073193006) (lf 14295867589) (lf 14295867589)) (node (lf 141302345474257) (lf 7674593209172499939340) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 29138736029701) (lf 3228009) (lf 29138736029701) (lf 29138736029701)) (node (lf 925743) (lf 6420223629252828135454) (lf 925743) (lf 925743)) (node (lf 114912724082829) (lf 1080980466318344270) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 107762072190996) (lf 15503777959) (lf 15503777959))) (node (node (lf 31337759301641) (lf 11677491246) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015777091735) (lf 7084324435803647606824) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470319301) (lf 891797948437413910) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856913489) (lf 108863999754296) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11074183301) (lf 3195139) (lf 9002947957855609290808) (lf 11074183301)) (node (lf 8412526040113757855906) (lf 7084324427007554584600) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4094009373) (lf 918828887218683948) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 6789140484234552836104) (lf 1827019) (lf 1827019))) (node (node (lf 918820095354028164) (lf 3375425) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11745452171) (lf 92369446043676) (lf 11745452171) (lf 11745452171)) (node (lf 14564253893) (lf 117659824472116) (lf 14564253893) (lf 14564253893)) (node (lf 1990887) (lf 7969669057857863204878) (lf 1990887) (lf 1990887))) (node (node (lf 117110136316053) (lf 3219847) (lf 117110136316053) (lf 117110136316053)) (node (lf 16308936883) (lf 7895981169550786134046) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 85221681618958) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 101165136543766) (lf 15906726059) (lf 15906726059))) (node (node (lf 119309428007063) (lf 12885426211) (lf 119309428007063) (lf 119309428007063)) (node (lf 1515577) (lf 7084360464600666636328) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 15838961772) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419314385) (lf 118760544075846) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 11208302727) (lf 3391755) (lf 8707836089169320017990) (lf 11208302727)) (node (lf 127005875364007) (lf 7084369463003828371480) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309023) (lf 123156845821996) (lf 4228309023) (lf 4228309023)) (node (lf 15101304989) (lf 8560117987306438590472) (lf 15101304989) (lf 15101304989))) (node (node (lf 96217938911367) (lf 3457357) (lf 96217938911367) (lf 96217938911367)) (node (lf 130303739076749) (lf 7822230220953321111580) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564335753) (lf 117659958689846) (lf 14564335753) (lf 14564335753)) (node (lf 7852564517) (lf 6125057700878335901710) (lf 7852564517) (lf 7852564517))) (node (node (lf 47830433718279) (lf 954870333855924252) (lf 47830433718279) (lf 47830433718279)) (node (lf 134702591025331) (lf 7822230222052832739358) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192781) (lf 1107970729612066824) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 9076626829067826954262) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1286299) (lf 1335374) (lf 1286299) (lf 1286299)) (node (lf 3825639449) (lf 8265006128515753967656) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 936839992360697894) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662549) (lf 134154915053656) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1335429) (lf 1112522164304265398) (lf 8560118002699601379364) (lf 1335429)) (node (lf 10551960982613777399830) (lf 7084252369413516525592) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864792845361676440) (lf 123156577386536) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 53332287332377) (lf 5534662808028219293704) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 11342651529) (lf 3522845) (lf 1153056758496673872) (lf 11342651529)) (node (lf 7046766629) (lf 7896161310237346398232) (lf 7046766629) (lf 7046766629)) (node (lf 680003) (lf 963865983540903982) (lf 680003) (lf 680003)) (node (lf 53332555800657) (lf 107761535320076) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 10134659219) (lf 3539291) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176664260774) (lf 1080949679992717340) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388872717) (lf 954875276826361932) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798663) (lf 1153035863346249742) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782210711) (lf 918841537910636588) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508519) (lf 954849988058923038) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158341) (lf 698140415546802196) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192090799) (lf 129753378816036) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 2483134469) (lf 17248919773) (lf 1153056755678101542) (lf 2483134469)) (node (lf 1351717) (lf 6346436649659320827928) (lf 1351717) (lf 1351717)) (node (lf 1564843) (lf 7084369473998944649260) (lf 1564843) (lf 1564843)) (node (lf 761939) (lf 7969669054559328321544) (lf 761939) (lf 761939))) (node (node (lf 3020136461) (lf 3375413) (lf 3020136461) (lf 3020136461)) (node (lf 128104447385737) (lf 8264852999531353325596) (lf 128104447385737) (lf 128104447385737)) (node (lf 14295801989) (lf 100067638165556) (lf 14295801989) (lf 14295801989)) (node (lf 1153045214564942040) (lf 7969930265536739541004) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 83418980840614172431630340) (lf 3309933) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 532525) (lf 7527028273677414498334) (lf 532525) (lf 532525)) (node (lf 114912724033677) (lf 14362001486) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960349040680) (lf 129752305074196) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 48929945329673) (lf 12080144436) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669463) (lf 8264916056523206393896) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307415701) (lf 11007123492) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584194665) (lf 129754720993336) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 1006706695) (lf 3293443) (lf 9002983986652628320312) (lf 1006706695)) (node (lf 1368103) (lf 8264916047727113371672) (lf 1368103) (lf 1368103)) (node (lf 1581245) (lf 112161729380396) (lf 1581245) (lf 1581245)) (node (lf 1663131) (lf 9076536749378697986056) (lf 1663131) (lf 1663131))) (node (node (lf 918828892453707908) (lf 3547567) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1417261) (lf 7895981168451274506268) (lf 1417261) (lf 1417261)) (node (lf 15638077639) (lf 8265006136212335362102) (lf 15638077639) (lf 15638077639)) (node (lf 1925315) (lf 90169483231246) (lf 1925315) (lf 1925315))) (node (node (lf 117110136283269) (lf 878307490654584856) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 6715398556030482104350) (lf 1482805) (lf 1482805)) (node (lf 61028197556295) (lf 698140414741495816) (lf 61028197556295) (lf 61028197556295)) (node (lf 1071986469458493610) (lf 118757322850326) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 119309428007049) (lf 112155421147203) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655861) (lf 98967321215016) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 2097307) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153054011731804368) (lf 135253218738246) (lf 1153054011731804368) (lf 1153054011731804368)))) (node (node (node (lf 13355835527) (lf 3408145) (lf 8781695123058330501190) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 7527136356769936703512) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575583) (lf 819750794927980590) (lf 12953575583) (lf 12953575583)) (node (lf 1810637) (lf 8781587002582412951560) (lf 1810637) (lf 1810637))) (node (node (lf 95668115988618) (lf 3408207) (lf 95668115988618) (lf 95668115988618)) (node (lf 1062952877763674252) (lf 7084369465202851627036) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 972891882010476680) (lf 7822338327135587500096) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15638241477) (lf 8560036925811680657422) (lf 15638241477) (lf 15638241477))) (node (node (lf 47832447049751) (lf 864777994370547742) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447589) (lf 7084369466302363254814) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206733) (lf 10403020812) (lf 15101206733) (lf 15101206733)) (node (lf 16175177957) (lf 1153030366324899862) (lf 16175177957) (lf 16175177957))) (node (node (lf 1286173) (lf 963886881576763476) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 7822338313941447966760) (lf 3825541145) (lf 3825541145)) (node (lf 122609976533143) (lf 936849887965347896) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547829) (lf 130857453863016) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1335431) (lf 7986815065) (lf 1153040262869221412) (lf 1335431)) (node (lf 122606218043535) (lf 8264843990133075312664) (lf 122606218043535) (lf 122606218043535)) (node (lf 1007677) (lf 783720898397323308) (lf 1007677) (lf 1007677)) (node (lf 123709622509781) (lf 6789041405042750504968) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 80396297311661228071944203) (lf 3473695) (lf 1153049062452035672) (lf 80396297311661228071944203)) (node (lf 3825541129) (lf 117657945423896) (lf 3825541129) (lf 3825541129)) (node (lf 1728707) (lf 7896161322331974303790) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348688) (lf 127552744914956) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 14161207443) (lf 3440993) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959233624260750) (lf 8855392004271011168284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 8265096220299510841420) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577798375) (lf 9076842997451894620174) (lf 16577798375) (lf 16577798375))) (node (node (lf 7896026205551489900690) (lf 11543085091) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93694038668630720082395158) (lf 10603839518) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610133) (lf 882790749048438804) (lf 64327403610133) (lf 64327403610133)) (node (lf 1080995317913796782) (lf 108862791794726) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 4630814725) (lf 140753864720572) (lf 8560181064089500958776) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 7084306412609045069848) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1400987) (lf 100067101294636) (lf 1400987) (lf 1400987)) (node (lf 778315) (lf 101164197019656) (lf 778315) (lf 778315))) (node (node (lf 95118293049483) (lf 3522869) (lf 95118293049483) (lf 95118293049483)) (node (lf 1044928033423917192) (lf 6641584557038233780252) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12027664488512300269574) (lf 105565196386356) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 843877) (lf 1153051256375050252) (lf 843877) (lf 843877))) (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (node (lf 7583834153) (lf 8855193846986918133790) (lf 7583834153) (lf 7583834153)) (node (lf 121509793800333) (lf 8855401042256591503444) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145189) (lf 7305739396888977145876) (lf 16175145189) (lf 16175145189))) (node (node (lf 10330573011789929414664) (lf 12214362166) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802505322663) (lf 7084333443002902364200) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 13154345028) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363565) (lf 17181376568) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 8560181070686570725444) (lf 1543626759)) (node (lf 88859811084653856798556166) (lf 7084333434206809341976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12684992669) (lf 11543363628) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 7969741112153366380552) (lf 6510321741) (lf 6510321741))) (node (node (lf 2080497671) (lf 3342661) (lf 2080497671) (lf 2080497671)) (node (lf 7315234853) (lf 7822203199355556839452) (lf 7315234853) (lf 7315234853)) (node (lf 15637995657) (lf 8265060179407863906358) (lf 15637995657) (lf 15637995657)) (node (lf 1876069) (lf 108861181181966) (lf 1876069) (lf 1876069))) (node (node (lf 7822230218758660702340) (lf 963877532842246168) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93089501971846011145191444) (lf 7895990176750040891422) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929465358) (lf 828747552714588168) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 59930162339885) (lf 135249997512726) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7969822186296669536392) (lf 1080976073842098252) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772715033) (lf 7896026211044618059816) (lf 31339772715033) (lf 31339772715033)) (node (lf 103367511432038939215151126) (lf 891802896575283236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662515) (lf 129756331606096) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 7305658333200028598407) (lf 3195157) (lf 8560262142076933308496) (lf 7305658333200028598407)) (node (lf 2751782949) (lf 8855301930079440338968) (lf 2751782949) (lf 2751782949)) (node (lf 1581121) (lf 100067235512366) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 5534662810227242549260) (lf 6510338135) (lf 6510338135))) (node (node (lf 122893) (lf 3424597) (lf 122893) (lf 122893)) (node (lf 3154436111) (lf 864776895597117468) (lf 3154436111) (lf 3154436111)) (node (lf 1044953874766004360) (lf 1008911876090347584) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 15906676901) (lf 7674674275065304383502) (lf 15906676901) (lf 15906676901))) (node (node (lf 118207768879251) (lf 1080950779504255006) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025301) (lf 8264961087021922041886) (lf 134702591025301) (lf 134702591025301)) (node (lf 131956429430988) (lf 10403037198) (lf 131956429430988) (lf 131956429430988)) (node (lf 16175177901) (lf 8781623039076013375510) (lf 16175177901) (lf 16175177901))) (node (node (lf 10478164998020038606860) (lf 14362001475) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288719529) (lf 954855485617061928) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002144061571222) (lf 140750642700356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986896983) (lf 135255768875116) (lf 7986896983) (lf 7986896983)))))) (node (node (node (node (node (lf 548869) (lf 13798700558169410289718) (lf 6789149506826970382372) (lf 548869)) (node (lf 990878240020267148) (lf 16107044899) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101716973658265) (lf 8265096200508301541416) (lf 101716973658265) (lf 101716973658265)) (node (lf 53332287348821) (lf 1044949473161969744) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 9740061028098481635332) (lf 3408153) (lf 1153040265822011472) (lf 9740061028098481635332)) (node (lf 2751782921) (lf 8265060162915189489688) (lf 2751782921) (lf 2751782921)) (node (lf 1153027620231151800) (lf 8855301942174068244526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6375989279) (lf 1152999579327774732) (lf 6375989279) (lf 6375989279))) (node (node (lf 106505) (lf 3490135) (lf 106505) (lf 106505)) (node (lf 96218744414351) (lf 105563585773596) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 116561118134336) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 1153029266276384782) (lf 1892455) (lf 1892455))) (node (node (lf 118207768879239) (lf 783718697226534947) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424759956) (lf 8265006123018195828766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 891797947900542990) (lf 16309199059) (lf 16309199059)) (node (lf 15906480301) (lf 1153056754604359702) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1597587) (lf 7852466233) (lf 7969885243834116915238) (lf 1597587)) (node (lf 8191210140077751713934) (lf 6641539518842936737816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1007667) (lf 7084360466799689891884) (lf 1007667) (lf 1007667)) (node (lf 14564384921) (lf 81372987424776) (lf 14564384921) (lf 14564384921))) (node (node (lf 13624270987) (lf 3309861) (lf 1153056760107286632) (lf 13624270987)) (node (lf 92919941079177) (lf 6346391615862070296604) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940561512599404548) (lf 117659421818926) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 141302345490641) (lf 6789140486433576091660) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 46731190509587) (lf 3162467) (lf 46731190509587) (lf 46731190509587)) (node (lf 385065) (lf 123155772080156) (lf 385065) (lf 385065)) (node (lf 100344827939109294114897932) (lf 8855446073854818779212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911015) (lf 7969669061156398088212) (lf 16040911015) (lf 16040911015))) (node (node (lf 13745439023113) (lf 107214061289518) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 131951999451166) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974708232082422267924) (lf 738675561106538518) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856946281) (lf 135251071254566) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 10000375941) (lf 17248821441) (lf 7969930289725995352120) (lf 10000375941)) (node (lf 99517413499013) (lf 8855193843688383250456) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575901) (lf 8265006130714777223212) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 135249057988616) (lf 1810635) (lf 1810635))) (node (node (lf 112711552835717) (lf 3440955) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745468587) (lf 7895963154052764991516) (lf 11745468587) (lf 11745468587)) (node (lf 15503777927) (lf 12080234548) (lf 15503777927) (lf 15503777927)) (node (lf 1990885) (lf 6789077437138304417806) (lf 1990885) (lf 1990885))) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421747) (lf 7527046288075924013086) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 123159664394326) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 8560226080294565445652) (lf 7449976939) (lf 7449976939))) (node (node (lf 101715094462613) (lf 963875879145463872) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 8855220874082240544808) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 14496784472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347177) (lf 135253084520516) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 4765048839) (lf 3211529) (lf 9076734941847163109446) (lf 4765048839)) (node (lf 127005338443943) (lf 7084360455804573614104) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362592303) (lf 8855401020266358947884) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 7305739390291907379208) (lf 15101305045) (lf 15101305045))) (node (node (lf 43432789794823) (lf 3342663) (lf 43432789794823) (lf 43432789794823)) (node (lf 130303739125901) (lf 7084360458003596869660) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564237449) (lf 8265096208204882935862) (lf 14564237449) (lf 14564237449)) (node (lf 7315693637) (lf 130851414065166) (lf 7315693637) (lf 7315693637))) (node (node (lf 17044108140551) (lf 918823944650850332) (lf 17044108140551) (lf 17044108140551)) (node (lf 93091568025198314593222676) (lf 7084360459103108497438) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192783) (lf 1044920334828765192) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429734148748914294828) (lf 7674674279463350894614) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 253979) (lf 117660831105102) (lf 253979) (lf 253979)) (node (lf 4362543157) (lf 864783492666884136) (lf 4362543157) (lf 4362543157)) (node (lf 122610110881943) (lf 140748495478820) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 127557845188696) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1106053) (lf 135805928259766) (lf 1153012775078117412) (lf 1106053)) (node (lf 1302559) (lf 5829873772398985314328) (lf 1302559) (lf 1302559)) (node (lf 864792845495992472) (lf 8855401018067335692328) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287348761) (lf 76974940848136) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 92919001325701) (lf 3391773) (lf 9076843033735778336848) (lf 92919001325701)) (node (lf 57727112241161) (lf 963853888912998424) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 8265060175009817395246) (lf 565315) (lf 565315)) (node (lf 123160269340830) (lf 90169349013516) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 1225023080049508360) (lf 3391835) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 131404458746023) (lf 8265060165114212745244) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551710789) (lf 8855446067257749012544) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047274535) (lf 7969930266636251168782) (lf 7047274535) (lf 7047274535))) (node (node (lf 118209782145171) (lf 864785697394393132) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 7896125284738862252062) (lf 1499191) (lf 1499191)) (node (lf 16309182611) (lf 1071941932995690510) (lf 16309182611) (lf 16309182611)) (node (lf 13503521126143666995278) (lf 114360215797796) (lf 13503521126143666995278) (lf 13503521126143666995278)))) (node (node (node (lf 2483101701) (lf 1693417238545760312) (lf 1153040263003439142) (lf 2483101701)) (node (lf 1368227) (lf 7895918115857467949080) (lf 1368227) (lf 1368227)) (node (lf 1548459) (lf 8264952087519248678956) (lf 1548459) (lf 1548459)) (node (lf 15101272217) (lf 6051207670890045292552) (lf 15101272217) (lf 15101272217))) (node (node (lf 1946263563) (lf 3309863) (lf 1946263563) (lf 1946263563)) (node (lf 128104447402121) (lf 7526983236581629083676) (lf 128104447402121) (lf 128104447402121)) (node (lf 15369609413) (lf 7084369478396991160372) (lf 15369609413) (lf 15369609413)) (node (lf 141302345441489) (lf 8560117989505461846028) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 46732801155093) (lf 3309929) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362444841) (lf 6641584558137745408030) (lf 4362444841) (lf 4362444841)) (node (lf 130305886871749) (lf 14227767374) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266164902) (lf 114359142055956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 48929945346057) (lf 13087653934) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505339063) (lf 7527046293573482151976) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112149942421) (lf 1044920335768289302) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584211049) (lf 114361557975096) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 9076734934150581715000) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 7527046284777389129752) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559221) (lf 7822338316140471222316) (lf 12953559221) (lf 12953559221)) (node (lf 1826971) (lf 7969732104954111623176) (lf 1826971) (lf 1826971))) (node (node (lf 918828891447050372) (lf 3408193) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15772016811) (lf 6420241642551826022428) (lf 15772016811) (lf 15772016811)) (node (lf 15637995717) (lf 123157382692916) (lf 15637995717) (lf 15637995717)) (node (lf 1892547) (lf 8781325797102559870990) (lf 1892547) (lf 1892547))) (node (node (lf 99516339626117) (lf 3416479) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388627) (lf 8264916051025648255006) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806791) (lf 698134917183275016) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943819) (lf 107762206408726) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094446217) (lf 12886237248) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558581) (lf 7527082322370501181480) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 16509747227) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011731837160) (lf 127556637229126) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 13355786375) (lf 3457291) (lf 8781623065464292442182) (lf 13355786375)) (node (lf 127005338427527) (lf 7822239225953552613400) (lf 127005338427527) (lf 127005338427527)) (node (lf 4228243487) (lf 131952938975276) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 8781478916191355863048) (lf 14832804045) (lf 14832804045))) (node (node (lf 783713206178758790) (lf 3490125) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 846771849111306380) (lf 8264952078723155656732) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15638077577) (lf 123157516910646) (lf 15638077577) (lf 15638077577)) (node (lf 6778560549) (lf 1153011674090078222) (lf 6778560549) (lf 6778560549))) (node (node (lf 47832447000599) (lf 10940022812) (lf 47832447000599) (lf 47832447000599)) (node (lf 99517816152213) (lf 8264952079822667284510) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223437) (lf 140747891343368) (lf 6510223437) (lf 6510223437)) (node (lf 15906726093) (lf 7674737329858134196246) (lf 15906726093) (lf 15906726093))) (node (node (lf 1302683) (lf 639043) (lf 1302683) (lf 1302683)) (node (lf 35737953443865) (lf 8855301938875533361192) (lf 35737953443865) (lf 35737953443865)) (node (lf 118211661586583) (lf 972868789379727398) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662517) (lf 135254426697816) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1597573) (lf 7986913385) (lf 7969885242734605287460) (lf 1597573)) (node (lf 10551960982613777399822) (lf 7526974227183351070744) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516157) (lf 131952670539816) (lf 516157) (lf 516157)) (node (lf 5973385241) (lf 78074452492296) (lf 5973385241) (lf 5973385241))) (node (node (lf 756688309476966532) (lf 3359007) (lf 8707908156658962727000) (lf 756688309476966532)) (node (lf 31338833158153) (lf 8265096191712208519192) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 1008901980485697582) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 108861046964236) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 12013707411) (lf 3318163) (lf 12013707411) (lf 12013707411)) (node (lf 1071952929991475342) (lf 10469621788) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928820162573) (lf 1008918473160114252) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798631) (lf 8560262105793049591822) (lf 7986798631) (lf 7986798631))) (node (node (lf 118209782145159) (lf 94568939372588) (lf 118209782145159) (lf 118209782145159)) (node (lf 30239992635415) (lf 963857187447881758) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 10403086356) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192058031) (lf 135250937036836) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 4630618117) (lf 17248919741) (lf 7305793459875714990136) (lf 4630618117)) (node (lf 29140078370853) (lf 6420223625954293252120) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564827) (lf 7527091331768779194412) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 9076473698983914684424) (lf 761931) (lf 761931))) (node (node (lf 5167620109) (lf 3391797) (lf 5167620109) (lf 5167620109)) (node (lf 128105521160329) (lf 8855148809891132719132) (lf 128105521160329) (lf 128105521160329)) (node (lf 117111747289221) (lf 864790089736650804) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564942032) (lf 9076734909961325903884) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 86321931657363) (lf 3162479) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583834157) (lf 756691604051656734) (lf 7583834157) (lf 7583834157)) (node (lf 130306960662733) (lf 1080987063388209230) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145191) (lf 135249863294996) (lf 16175145191) (lf 16175145191))) (node (node (lf 48932092846101) (lf 13087703092) (lf 48932092846101) (lf 48932092846101)) (node (lf 100617327796375) (lf 8855211866882985787432) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771093) (lf 11141341222) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584194641) (lf 130854232637496) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 1543577607) (lf 3318163) (lf 9076770962947600744504) (lf 1543577607)) (node (lf 30239724216359) (lf 8855211858086892765208) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685058221) (lf 954857684640317484) (lf 12685058221) (lf 12685058221)) (node (lf 999920077649821850) (lf 1153011673687425032) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 1171471) (lf 3178821) (lf 1171471) (lf 1171471)) (node (lf 3020251173) (lf 94568469331996) (lf 3020251173) (lf 3020251173)) (node (lf 14027382921) (lf 8855301946572114755638) (lf 14027382921) (lf 14027382921)) (node (lf 1925283) (lf 91268994875406) (lf 1925283) (lf 1925283))) (node (node (lf 6641530511650192507012) (lf 107212584894488) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 7084333437505344225310) (lf 31339638464533) (lf 31339638464533)) (node (lf 61029271330887) (lf 10402988040) (lf 61029271330887) (lf 61029271330887)) (node (lf 1941613) (lf 127553416003606) (lf 1941613) (lf 1941613))) (node (node (lf 828746454143238280) (lf 112163272900684) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558569) (lf 7084369471799921393704) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426780905495) (lf 747687708499165220) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011597586640) (lf 17181491270) (lf 1153054011597586640) (lf 1153054011597586640)))) (node (node (node (lf 11208417415) (lf 3457297) (lf 9003056051943247773766) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 864774696573861912) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292335) (lf 7896026214343152943150) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 9076734907762302648328) (lf 14832738461) (lf 14832738461))) (node (node (lf 95668115988614) (lf 3457359) (lf 95668115988614) (lf 95668115988614)) (node (lf 8707709974640019669132) (lf 7822239228152575868956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476048404616) (lf 8265060184905422045248) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15638241445) (lf 8781397854696597929998) (lf 15638241445) (lf 15638241445))) (node (node (lf 84023517546404981246148614) (lf 918821190502998046) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447573) (lf 7527091324072197799966) (lf 103916265447573) (lf 103916265447573)) (node (lf 16174948557) (lf 9396248588) (lf 16174948557) (lf 16174948557)) (node (lf 132507057823949) (lf 7969930271034297679894) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10478020865789331144716) (lf 1008922871206674499) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288719541) (lf 7896125290236420390952) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 891820488761327684) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443416757) (lf 134155988795496) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1597575) (lf 7986815033) (lf 1153049058962374692) (lf 1597575)) (node (lf 855771350710796430) (lf 8855139800492854706200) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516147) (lf 7895990184446622285868) (lf 516147) (lf 516147)) (node (lf 14564384981) (lf 8559928836122088685576) (lf 14564384981) (lf 14564384981))) (node (node (lf 9597722763) (lf 3522847) (lf 9076870059731589120088) (lf 9597722763)) (node (lf 7046897705) (lf 8855446045267516456984) (lf 7046897705) (lf 7046897705)) (node (lf 1613893) (lf 8265096203806836424750) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 129751768203276) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7748434236364146507923) (lf 3473761) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362461229) (lf 116558702215196) (lf 4362461229) (lf 4362461229)) (node (lf 100344237589254090412032012) (lf 116561923440716) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257863) (lf 1153052356020912142) (lf 15638257863) (lf 15638257863))) (node (node (lf 7896026202252887867526) (lf 11544059948) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 7896161313535881281566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 936833944576983060) (lf 64327135043605) (lf 64327135043605)) (node (lf 131957436268718) (lf 114360350015526) (lf 131957436268718) (lf 131957436268718)))) (node (node (node (lf 9463472261) (lf 140753327849660) (lf 8707755016679445807160) (lf 9463472261)) (node (lf 99517413531813) (lf 7527028270378879615000) (lf 99517413531813) (lf 99517413531813)) (node (lf 855787295240175770) (lf 7527136367765052981292) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 680011) (lf 114358336749576) (lf 680011) (lf 680011))) (node (node (lf 112710479093899) (lf 3359031) (lf 112710479093899) (lf 112710479093899)) (node (lf 8560118005452542083208) (lf 6715371533333206204444) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12027736546106338197510) (lf 7896125296833490157620) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 876645) (lf 1153056753933271052) (lf 876645) (lf 876645))) (node (node (lf 117108525670547) (lf 3252619) (lf 117108525670547) (lf 117108525670547)) (node (lf 925737) (lf 92369580261406) (lf 925737) (lf 925737)) (node (lf 130305886822541) (lf 117661971955796) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789388457) (lf 7674674278363839266836) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10330573028832560988180) (lf 13087719478) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135801968320663) (lf 783718699374067752) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834406084) (lf 13288824902) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107217) (lf 108864805060676) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 7969930296323065118788) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 7822203197156533583896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1548461) (lf 7896161321232462676012) (lf 1548461) (lf 1548461)) (node (lf 6510321693) (lf 8560036922513145774088) (lf 6510321693) (lf 6510321693))) (node (node (lf 3154370575) (lf 3162439) (lf 3154370575) (lf 3154370575)) (node (lf 7315234829) (lf 7895990175650529263644) (lf 7315234829) (lf 7315234829)) (node (lf 14564335813) (lf 112162400469046) (lf 14564335813) (lf 14564335813)) (node (lf 7315726437) (lf 114358739402766) (lf 7315726437) (lf 7315726437))) (node (node (lf 7822230220957683957892) (lf 10201096216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593337380) (lf 8264925058224903012382) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 882790748243132424) (lf 1712209) (lf 1712209)) (node (lf 13429734148749317144652) (lf 17181098006) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 972878684850667656) (lf 13690830915) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 3825655849) (lf 8264961092519480180776) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215052822) (lf 972867689868099620) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880275) (lf 130855843250256) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1122313) (lf 3162391) (lf 8707836094666878156880) (lf 1122313)) (node (lf 31338833174565) (lf 105563317338136) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187619047702584) (lf 7527136368864564609070) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338127) (lf 78074720927756) (lf 6510338127) (lf 6510338127))) (node (node (lf 5435940877) (lf 3539285) (lf 5435940877) (lf 5435940877)) (node (lf 7449468967) (lf 7822284264148849655836) (lf 7449468967) (lf 7449468967)) (node (lf 1663051) (lf 1080969471202017344) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 7969822180245194080270) (lf 16443547845) (lf 16443547845))) (node (node (lf 87421443301511) (lf 1080971123556745246) (lf 87421443301511) (lf 87421443301511)) (node (lf 103915996881045) (lf 8855256897381701435422) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 738675560569667598) (lf 1728595) (lf 1728595)) (node (lf 132507057627309) (lf 1153040261929697302) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 85837127663780156267462668) (lf 14362894422) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288719513) (lf 1008898681950814248) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076770979996205891734) (lf 936857584546742342) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986896951) (lf 135255903092846) (lf 7986896951) (lf 7986896951)))))) (node (node (node (node (node (lf 548871) (lf 135805995245751) (lf 7969741127546529169444) (lf 548871)) (node (lf 990895282651873428) (lf 16107462768) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288604825) (lf 8855392010868080934952) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973401685) (lf 1071971070926241872) (lf 5973401685) (lf 5973401685))) (node (node (lf 92919001325703) (lf 3424537) (lf 8707908152260916215888) (lf 92919001325703)) (node (lf 7046766631) (lf 8855355973274968883224) (lf 7046766631) (lf 7046766631)) (node (lf 140750441922748) (lf 105564793733166) (lf 140750441922748) (lf 140750441922748)) (node (lf 15101321431) (lf 81373255860236) (lf 15101321431) (lf 15101321431))) (node (node (lf 5435924489) (lf 3539287) (lf 5435924489) (lf 5435924489)) (node (lf 131403384971431) (lf 918820091125661724) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772246155) (lf 8265105220901695832128) (lf 15772246155) (lf 15772246155)) (node (lf 7449944167) (lf 7674737325460087685134) (lf 7449944167) (lf 7449944167))) (node (node (lf 118209782161559) (lf 1008913530189774888) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 8855301933377975222302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 936833944174329870) (lf 14295916691) (lf 14295916691)) (node (lf 8855504637150434525356) (lf 91270471270436) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 7158066364012550996100) (lf 7047159865) (lf 8560181054193896308774) (lf 7158066364012550996100)) (node (lf 303139) (lf 7526983234382605828120) (lf 303139) (lf 303139)) (node (lf 94905178124558540946620442) (lf 7527082324569524437036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101272277) (lf 6789068426640514777096) (lf 15101272277) (lf 15101272277))) (node (node (lf 13624500363) (lf 3326245) (lf 1153056760509939822) (lf 13624500363)) (node (lf 128104447402149) (lf 6420178592157042720796) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953940565910645915652) (lf 8855446057362144362542) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123709890961617) (lf 8560027917512914272268) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 29139004497941) (lf 3178857) (lf 29139004497941) (lf 29139004497941)) (node (lf 7583686697) (lf 131951865233436) (lf 7583686697) (lf 7583686697)) (node (lf 114912724082885) (lf 123158993305676) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781959) (lf 90169885884436) (lf 16577781959) (lf 16577781959))) (node (node (lf 31337759301653) (lf 11677319203) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669491) (lf 6420241649148895789096) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400518164) (lf 747682760361295894) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856946257) (lf 17181229094) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 11074117765) (lf 141303419248833) (lf 8560226100085774745656) (lf 11074117765)) (node (lf 125906229502117) (lf 92369177608216) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074925) (lf 8855301941074556616748) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 17180983304) (lf 1810587) (lf 1810587))) (node (node (lf 112711552966797) (lf 3473723) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611234443) (lf 8264898035527627112476) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575395639430) (lf 8265096207105371308084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876163) (lf 7305586271203111387150) (lf 1876163) (lf 1876163))) (node (node (lf 99516071190661) (lf 3539321) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282405043) (lf 774706002561171486) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 131955757547606) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 90170020102166) (lf 16040960235) (lf 16040960235))) (node (node (lf 119307280507029) (lf 1008911880586788928) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651826838) (lf 95668786282536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834291348) (lf 14496522328) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507057856721) (lf 17181474884) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 9597689991) (lf 3293449) (lf 1153035867104346182) (lf 9597689991)) (node (lf 100616656707719) (lf 8264952076524132401176) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592287) (lf 117659287601196) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 7674674271766769500168) (lf 15101305037) (lf 15101305037))) (node (node (lf 43433863667727) (lf 3375437) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915460010125) (lf 7527082315773431414812) (lf 103915460010125) (lf 103915460010125)) (node (lf 15637979273) (lf 116560447045686) (lf 15637979273) (lf 15637979273)) (node (lf 7315693605) (lf 135249460641806) (lf 7315693605) (lf 7315693605))) (node (node (lf 30238650343447) (lf 918841536836894748) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973740197) (lf 7527082316872943042590) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223439) (lf 1071941932593037320) (lf 6510223439) (lf 6510223439)) (node (lf 16175177963) (lf 7969822184643240591382) (lf 16175177963) (lf 16175177963))) (node (node (lf 221203) (lf 131948912164931) (lf 221203) (lf 221203)) (node (lf 31339638497305) (lf 7822284270745919422504) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311441649815) (lf 882796796832153638) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852679253) (lf 129756868477016) (lf 7852679253) (lf 7852679253))))) (node (node (node (node (lf 1138821) (lf 135805928128694) (lf 7305739405685070168100) (lf 1138821)) (node (lf 10551816850382935736334) (lf 6198808653873847435288) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 833265998702641304) (lf 117659019165736) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 5973401625) (lf 9076428662987640897544) (lf 5973401625) (lf 5973401625))) (node (node (lf 10268778629) (lf 3440925) (lf 1153049061915164752) (lf 10268778629)) (node (lf 3825541157) (lf 1080947480969461784) (lf 3825541157) (lf 3825541157)) (node (lf 581699) (lf 112161863598126) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 91268860657676) (lf 1843297) (lf 1843297))) (node (node (lf 1543675923) (lf 3440987) (lf 1543675923) (lf 1543675923)) (node (lf 131403384938639) (lf 112160655638556) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 123158187999296) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927751) (lf 8781587005880947834894) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615985488007) (lf 878307491996762156) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772796967) (lf 8265060166213724373022) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929188018558074372242) (lf 1071934784895041550) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13503521126143666995246) (lf 118758262374436) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 4630585349) (lf 17248985325) (lf 1153049059096592422) (lf 4630585349)) (node (lf 1400995) (lf 8264852997332330070040) (lf 1400995) (lf 1400995)) (node (lf 1548443) (lf 8855247897879028072492) (lf 1548443) (lf 1548443)) (node (lf 1008925627905638552) (lf 6789077433839769534472) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 5167489035) (lf 3326247) (lf 5167489035) (lf 5167489035)) (node (lf 101716168319113) (lf 711654508266242076) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758931077) (lf 7527091336166825705524) (lf 13758931077) (lf 13758931077)) (node (lf 9445746397716005191888) (lf 9076626823570268815372) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 29139004465157) (lf 3195245) (lf 29139004465157) (lf 29139004465157)) (node (lf 368681) (lf 6715371534432717832222) (lf 368681) (lf 368681)) (node (lf 112713566560397) (lf 1008923970718318670) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 118757188632596) (lf 1908841) (lf 1908841))) (node (node (lf 48932092846103) (lf 878307492533633076) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107859607) (lf 7822194198753371848744) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319253) (lf 1071941933532561430) (lf 134704470319253) (lf 134704470319253)) (node (lf 7584211025) (lf 118759604551736) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 13221798021) (lf 3227907) (lf 8560262128882793775160) (lf 13221798021)) (node (lf 8412526037914533249156) (lf 7822194189957278826520) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559213) (lf 7896125292435443646508) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 8560027915313891016712) (lf 1728715) (lf 1728715))) (node (node (lf 918828892453707914) (lf 3506497) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 15771984011) (lf 6715389547731715719196) (lf 15771984011) (lf 15771984011)) (node (lf 13356277897) (lf 131953475846196) (lf 13356277897) (lf 13356277897)) (node (lf 1892515) (lf 9076473702282449567758) (lf 1892515) (lf 1892515))) (node (node (lf 117108525670533) (lf 3383707) (lf 117108525670533) (lf 117108525670533)) (node (lf 16308953267) (lf 8855211861385427648542) (lf 16308953267) (lf 16308953267)) (node (lf 44535523106831) (lf 698136016694919176) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943787) (lf 108861718052886) (lf 16040943787) (lf 16040943787))) (node (node (lf 119307280490633) (lf 12885450816) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772813353) (lf 7822230227550390878248) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426915254295) (lf 16510050422) (lf 65426915254295) (lf 65426915254295)) (node (lf 1085498367919587536) (lf 129755660517446) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 10134610055) (lf 3522827) (lf 9002983994349209714758) (lf 10134610055)) (node (lf 6715398561535624495238) (lf 8264961083723387158552) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575607) (lf 8264952088618760306734) (lf 12953575607) (lf 12953575607)) (node (lf 1810645) (lf 9076626821371245559816) (lf 1810645) (lf 1810645))) (node (node (lf 86871016292486) (lf 3539277) (lf 86871016292486) (lf 86871016292486)) (node (lf 1062952877763674276) (lf 8855247889082935050268) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638143113) (lf 131953610063926) (lf 15638143113) (lf 15638143113)) (node (lf 15906709733) (lf 7305658328797149446158) (lf 15906709733) (lf 15906709733))) (node (node (lf 47832446984211) (lf 10469531676) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702322573477) (lf 8855247890182446678046) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965261) (lf 698136016963354636) (lf 7583965261) (lf 7583965261)) (node (lf 15906726061) (lf 7969885235038023893014) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269907) (lf 1597518) (lf 1269907) (lf 1269907)) (node (lf 4362543145) (lf 105564391079976) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164759) (lf 1044926383417786406) (lf 135804116164759) (lf 135804116164759)) (node (lf 134706483601589) (lf 17181638744) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1138823) (lf 7986913369) (lf 8560181053094384680996) (lf 1138823)) (node (lf 86441664369572064459407374) (lf 702645109988229144) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499763) (lf 6715398563727063498796) (lf 499763) (lf 499763)) (node (lf 6510288921) (lf 6051171642093026263048) (lf 6510288921) (lf 6510288921))) (node (node (lf 1138699) (lf 3408159) (lf 9003056061838852423768) (lf 1138699)) (node (lf 57728185999397) (lf 116558433779736) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630403) (lf 1080959575597367342) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 114358605185036) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 14161191059) (lf 3375457) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176664260750) (lf 7896161312436369653788) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132458639373) (lf 13690847308) (lf 51132458639373) (lf 51132458639373)) (node (lf 6912794663) (lf 8781623034677966864398) (lf 6912794663) (lf 6912794663))) (node (node (lf 6715326495144419672198) (lf 1008900885470511148) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 1008893184392675358) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327403610181) (lf 738675560972320788) (lf 64327403610181) (lf 64327403610181)) (node (lf 131957436268774) (lf 17181212708) (lf 131957436268774) (lf 131957436268774)))) (node (node (node (lf 2483200005) (lf 140753864851676) (lf 7674737348549831868472) (lf 2483200005)) (node (lf 88255274414894044227608610) (lf 6641584554839210524696) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1466539) (lf 8264961094718503436332) (lf 1466539) (lf 1466539)) (node (lf 1007709) (lf 90169080578056) (lf 1007709) (lf 1007709))) (node (node (lf 5167751181) (lf 3424565) (lf 5167751181) (lf 5167751181)) (node (lf 828755251310133384) (lf 86871887822876) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8412670172895966150788) (lf 7822284277342989189172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214564909264) (lf 1153035863212032012) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 99516071190675) (lf 3244399) (lf 99516071190675) (lf 99516071190675)) (node (lf 925741) (lf 7822176178857304195102) (lf 925741) (lf 925741)) (node (lf 130306155323533) (lf 15033172046) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789404841) (lf 17181081620) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 48932092846089) (lf 963870381587324982) (lf 48932092846089) (lf 48932092846089)) (node (lf 135801968418983) (lf 94569274638376) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 12349300792) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584161873) (lf 134152767569976) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 2617319431) (lf 3326211) (lf 8781695115361749106744) (lf 2617319431)) (node (lf 88858040197222780681601030) (lf 94568200896536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12685058205) (lf 1008900880974069804) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 6789149491433807593480) (lf 1810525) (lf 1810525))) (node (node (lf 2080497675) (lf 3195205) (lf 2080497675) (lf 2080497675)) (node (lf 4094009381) (lf 7084333436405832597532) (lf 4094009381) (lf 4094009381)) (node (lf 15638143175) (lf 105565330604086) (lf 15638143175) (lf 15638143175)) (node (lf 1990851) (lf 101164599672846) (lf 1990851) (lf 1990851))) (node (node (lf 7822122132367603810436) (lf 954870333587488792) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64325255864357) (lf 783713201815928862) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028197523471) (lf 738675560167014408) (lf 61028197523471) (lf 61028197523471)) (node (lf 59930564993069) (lf 129752439291926) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 972861642219094152) (lf 954875276826345539) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558553) (lf 7527091329569755938856) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038939215151174) (lf 828752501791981604) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896691) (lf 118761215164496) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13355901063) (lf 3522833) (lf 9076843028238220197958) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 7822284261949826400280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292319) (lf 8264961095818015064110) (lf 12819292319) (lf 12819292319)) (node (lf 1810589) (lf 1153035862943596552) (lf 1810589) (lf 1810589))) (node (node (lf 783713206178758790) (lf 3539279) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1062952877763625100) (lf 8264961085922410414108) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044953874094915720) (lf 112163071557696) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16443613413) (lf 1153012773601722382) (lf 16443613413) (lf 16443613413))) (node (node (lf 87421443301523) (lf 107212987547678) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973625493) (lf 819741998834958366) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353741) (lf 698139315632504846) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057823917) (lf 9076734915458884042774) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10478164980977407000588) (lf 14227767363) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717107974313) (lf 8265060171711282511912) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061571270) (lf 936856485035114564) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1103514964915290292) (lf 135255500439656) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1204363) (lf 7986683961) (lf 7305739406784581795878) (lf 1204363)) (node (lf 999886538786652302) (lf 85772107743256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516139) (lf 8264925065921484406828) (lf 516139) (lf 516139)) (node (lf 119311441764505) (lf 9076437670186895654920) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 11476770955) (lf 3178789) (lf 9076897081329353392216) (lf 11476770955)) (node (lf 7046766601) (lf 123155503644696) (lf 7046766601) (lf 7046766601)) (node (lf 55531042086981) (lf 8855392014166615818286) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401323098192) (lf 130851279847436) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (node (lf 385069) (lf 8855401011470265925660) (lf 385069) (lf 385069)) (node (lf 100344827885064449117683724) (lf 8265105227498765598796) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257831) (lf 1153056754067488782) (lf 15638257831) (lf 15638257831))) (node (node (lf 7896026205551489900678) (lf 11543273516) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104703966975552176150) (lf 116558836432926) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632900) (lf 1044920335634071572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131957436235950) (lf 118758396592166) (lf 131957436235950) (lf 131957436235950)))) (node (node (node (lf 10000343173) (lf 134156258083004) (lf 8781541992974418231352) (lf 10000343173)) (node (lf 95119098552453) (lf 7822176175558769311768) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548349) (lf 864785691690139692) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 118756383326216) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 112711552835723) (lf 3424567) (lf 112711552835723) (lf 112711552835723)) (node (lf 1044936279962468488) (lf 7084306414808068325404) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12027736550504384708614) (lf 8265060178308352278580) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 106994141370981130044981282) (lf 81373390077966) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117110136283283) (lf 3309943) (lf 117110136283283) (lf 117110136283283)) (node (lf 925761) (lf 6420241643651337650206) (lf 925761) (lf 925761)) (node (lf 130306960629901) (lf 123159530176596) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638241449) (lf 7969822183543728963604) (lf 15638241449) (lf 15638241449))) (node (node (lf 10330573028832560988168) (lf 918841539252813888) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7010591510958326464662) (lf 7822203205952626606120) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8117540287063797563540) (lf 13288562758) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363561) (lf 114362363281476) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 1153035866970128452) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 7895990173451506008088) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1548445) (lf 8265096202707324796972) (lf 1548445) (lf 1548445)) (node (lf 6241820749) (lf 9002758780282980319240) (lf 6241820749) (lf 6241820749))) (node (node (lf 5301854223) (lf 3211591) (lf 5301854223) (lf 5301854223)) (node (lf 59926403915789) (lf 8264925057125391384604) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638077637) (lf 1008906378532208694) (lf 15638077637) (lf 15638077637)) (node (lf 7852597349) (lf 118756785979406) (lf 7852597349) (lf 7852597349))) (node (node (lf 7822230220957885309060) (lf 13087473688) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568025198314593337364) (lf 8855220868584682405918) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750412365) (lf 891797947497889800) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429734148749317144620) (lf 6789140491931134230550) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 972878684850651272) (lf 13691805772) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 3825655833) (lf 8855256902879259574312) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 1044925283906158628) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880243) (lf 134154378182736) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1677795335) (lf 3211543) (lf 8781623070961850581072) (lf 1677795335)) (node (lf 22542605918217) (lf 918817892102406168) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744825) (lf 864786791201767470) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510338079) (lf 7305550241306580729868) (lf 6510338079) (lf 6510338079))) (node (node (lf 122889) (lf 3359063) (lf 122889) (lf 122889)) (node (lf 7449600047) (lf 7896071240443822080028) (lf 7449600047) (lf 7449600047)) (node (lf 5302231115) (lf 12885540928) (lf 5302231115) (lf 5302231115)) (node (lf 16443547813) (lf 8560117990604973473806) (lf 16443547813) (lf 16443547813))) (node (node (lf 100615985504407) (lf 10940039198) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322458773) (lf 100066161770526) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 747682759824424974) (lf 5839167571) (lf 5839167571)) (node (lf 15906676941) (lf 9076843001849941131286) (lf 15906676941) (lf 15906676941))) (node (node (lf 103914386137229) (lf 15033720928) (lf 103914386137229) (lf 103914386137229)) (node (lf 101717107875993) (lf 1080956277062484008) (lf 101717107875993) (lf 101717107875993)) (node (lf 9076798002144061472918) (lf 1044943975603830854) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798679) (lf 17181818990) (lf 7986798679) (lf 7986798679)))))) (node (node (node (node (node (lf 548883) (lf 135805189939383) (lf 8560036937906308562980) (lf 548883)) (node (lf 990895282651873420) (lf 16107044931) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7084382990303170461848) (lf 116559507521576) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 48934106603545) (lf 140751448268880) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 10268778631) (lf 3522841) (lf 8781695128555888640080) (lf 10268778631)) (node (lf 31338833174537) (lf 112160387203096) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441922744) (lf 7822338317239982850094) (lf 140750441922744) (lf 140750441922744)) (node (lf 15101321375) (lf 82472767504396) (lf 15101321375) (lf 15101321375))) (node (node (lf 663565) (lf 3211609) (lf 663565) (lf 663565)) (node (lf 131403384971407) (lf 7822338307344378200092) (lf 131403384971407) (lf 131403384971407)) (node (lf 1053954476615417994) (lf 8855401031261475225664) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986815079) (lf 7969885230639977381902) (lf 7986815079) (lf 7986815079))) (node (node (lf 100615985488019) (lf 13087604776) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857884217955877012) (lf 105563719991326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 972862741193359374) (lf 16309215443) (lf 16309215443)) (node (lf 1957999) (lf 101166076067876) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1089541) (lf 1693418338862694456) (lf 8781587019075087368230) (lf 1089541)) (node (lf 319523) (lf 711652309242986520) (lf 319523) (lf 319523)) (node (lf 1564861) (lf 810742496161595436) (lf 1564861) (lf 1564861)) (node (lf 123709622493337) (lf 7969660047360073564168) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 7453250302387237781643) (lf 3162407) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716168335497) (lf 6641539521041959993372) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681115943859833552900) (lf 123156980039726) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345474265) (lf 1153011673955860492) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 46731190542357) (lf 3211625) (lf 46731190542357) (lf 46731190542357)) (node (lf 532527) (lf 6346436652957855711262) (lf 532527) (lf 532527)) (node (lf 130306155323595) (lf 131955086458956) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781927) (lf 101165002326036) (lf 16577781927) (lf 16577781927))) (node (node (lf 48929945346069) (lf 11678277678) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091751) (lf 6715389554328785485864) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307530389) (lf 882790749182656534) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584211053) (lf 107764488110136) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 13221601413) (lf 141303352131776) (lf 8781587028970692018232) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 6420241640352802766872) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094074909) (lf 105564659515436) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 6125057697579801018376) (lf 1827027) (lf 1827027))) (node (node (lf 774704907278172292) (lf 3350935) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15772000427) (lf 8855193845887406506012) (lf 15772000427) (lf 15772000427)) (node (lf 14027382981) (lf 116560312827956) (lf 14027382981) (lf 14027382981)) (node (lf 1925351) (lf 7674521152677973508110) (lf 1925351) (lf 1925351))) (node (node (lf 117108257235077) (lf 3187075) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170899) (lf 7822194193255813709854) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 131956428636256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 91269531746326) (lf 15906726091) (lf 15906726091))) (node (node (lf 101715094462601) (lf 1080969474624847936) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 6715425583125804515368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 15570526312) (lf 1761367) (lf 1761367)) (node (lf 141303419347153) (lf 114362497499206) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 10134560903) (lf 3326217) (lf 8560262136579375169606) (lf 10134560903)) (node (lf 100617059360903) (lf 98966247473176) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309039) (lf 8855446056262632734764) (lf 4228309039) (lf 4228309039)) (node (lf 1843421) (lf 7969822176946659196936) (lf 1843421) (lf 1843421))) (node (node (lf 96217938911371) (lf 3391821) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304812884133) (lf 810733700068573212) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638143185) (lf 8265105215404137693238) (lf 15638143185) (lf 15638143185)) (node (lf 7852564549) (lf 17181032462) (lf 7852564549) (lf 7852564549))) (node (node (lf 47830836387863) (lf 107212853329948) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973740181) (lf 810734799580200990) (lf 101716973740181) (lf 101716973740181)) (node (lf 7583965263) (lf 1098963530357309448) (lf 7583965263) (lf 7583965263)) (node (lf 132507057873101) (lf 8560117995003019984918) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 221195) (lf 131954482479182) (lf 221195) (lf 221195)) (node (lf 3825639465) (lf 7896071247040891846696) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415255) (lf 891803996086911014) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852433461) (lf 130856380121176) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1204357) (lf 135805122822326) (lf 7969822192339821985828) (lf 1204357)) (node (lf 10551960965571011592206) (lf 6346382606463792283672) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845495894168) (lf 8855446054063609479208) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510288981) (lf 1152998479547695112) (lf 6510288981) (lf 6510288981))) (node (node (lf 11342520453) (lf 3473693) (lf 8781713142954398154832) (lf 11342520453)) (node (lf 2751766537) (lf 10201186328) (lf 2751766537) (lf 2751766537)) (node (lf 614467) (lf 954858784151945262) (lf 614467) (lf 614467)) (node (lf 53332690018385) (lf 101164465455116) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 82814444134824463330082835) (lf 3473755) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 855780147877691534) (lf 954848888547295260) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162629) (lf 131954281152576) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927719) (lf 9076734911060837531662) (lf 7449927719) (lf 7449927719))) (node (node (lf 118208171532423) (lf 918828892922937388) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772698647) (lf 112160789856286) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 140747018821646) (lf 1744981) (lf 1744981)) (node (lf 110620845065368920025317422) (lf 127554355527716) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 1409392645) (lf 17248985277) (lf 1153052357631524902) (lf 1409392645)) (node (lf 1466531) (lf 86871619387416) (lf 1466531) (lf 1466531)) (node (lf 1564851) (lf 98967589650476) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 7674521149379438624776) (lf 778333) (lf 778333))) (node (node (lf 24740957888523) (lf 3178801) (lf 24740957888523) (lf 24740957888523)) (node (lf 128105521160357) (lf 7822131141761518780444) (lf 128105521160357) (lf 128105521160357)) (node (lf 15369674949) (lf 8264961099116549947444) (lf 15369674949) (lf 15369674949)) (node (lf 1013431976714764496) (lf 7674737324360576057356) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 46732801187861) (lf 3244397) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583670313) (lf 7084306415907579953182) (lf 7583670313) (lf 7583670313)) (node (lf 130305886871693) (lf 1080981565829988430) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584161833) (lf 127553281785876) (lf 7584161833) (lf 7584161833))) (node (node (lf 31337759285257) (lf 963869282075697204) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669479) (lf 7895981175048344272936) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510599237781) (lf 1098963531296833558) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129722695761) (lf 127555697705016) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1105927) (lf 3260675) (lf 8781623057767711047736) (lf 1105927)) (node (lf 8412526040113556504708) (lf 7895981166252251250712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559197) (lf 8265060173910305767468) (lf 12953559197) (lf 12953559197)) (node (lf 1728667) (lf 9002749773083725561864) (lf 1728667) (lf 1728667))) (node (node (lf 7527046286980775231620) (lf 3522881) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 7822194192156302082076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564335815) (lf 7822284278442500816950) (lf 14564335815) (lf 14564335815)) (node (lf 1990891) (lf 1153003977508569102) (lf 1990891) (lf 1990891))) (node (node (lf 117110136348821) (lf 878288798956634136) (lf 117110136348821) (lf 117110136348821)) (node (lf 8929043885775664726162) (lf 94568603549726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806735) (lf 698139315229851656) (lf 61028331806735) (lf 61028331806735)) (node (lf 15772246187) (lf 114359276273686) (lf 15772246187) (lf 15772246187))) (node (node (lf 119309428007061) (lf 13087801408) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772813337) (lf 8264952085320225423400) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426781003847) (lf 16509788278) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153054011731837136) (lf 130855172161606) (lf 1153054011731837136) (lf 1153054011731837136)))) (node (node (node (lf 11208351879) (lf 3375377) (lf 1153040265150922822) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 100065759117336) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575599) (lf 98967723868206) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 7969930263337716285448) (lf 14832803997) (lf 14832803997))) (node (node (lf 95667109314694) (lf 3359055) (lf 95667109314694) (lf 95667109314694)) (node (lf 1062944631225090188) (lf 98966515908636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044953874766020804) (lf 918839882334961728) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16443580645) (lf 7674593210272011567118) (lf 16443580645) (lf 16443580645))) (node (node (lf 47830836371463) (lf 13087506460) (lf 47830836371463) (lf 47830836371463)) (node (lf 134702322573461) (lf 98966650126366) (lf 134702322573461) (lf 134702322573461)) (node (lf 7584096337) (lf 9395462156) (lf 7584096337) (lf 7584096337)) (node (lf 130307900154029) (lf 8560181045397803286550) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1269899) (lf 963886874261880899) (lf 1269899) (lf 1269899)) (node (lf 4362543129) (lf 918826688195428392) (lf 4362543129) (lf 4362543129)) (node (lf 135804653068487) (lf 1071947981182058534) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443547861) (lf 129757942218856) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1204359) (lf 7986913337) (lf 9002902910864219226148) (lf 1204359)) (node (lf 105014031999119) (lf 7895909108658213191704) (lf 105014031999119) (lf 105014031999119)) (node (lf 499739) (lf 7084333445201925619756) (lf 499739) (lf 499739)) (node (lf 12691792317210438565912) (lf 6124958618387998687240) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 1006739467) (lf 3440927) (lf 9076843038133824847960) (lf 1006739467)) (node (lf 57727112224777) (lf 8855401009271242670104) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 11677581358) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 118756651761676) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 12013723795) (lf 3408225) (lf 12013723795) (lf 12013723795)) (node (lf 1071961176664227982) (lf 8265096193911231774748) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551661581) (lf 7896161338824648720460) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 9076770939857856561166) (lf 16040927463) (lf 16040927463))) (node (node (lf 7895918115861830975622) (lf 1080958479508570156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633159703) (lf 1080950779504345118) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 747682760227078164) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913796782) (lf 101166210285606) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 4630683653) (lf 140753864851644) (lf 7969885253729721565240) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 6715371531134182948888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1466523) (lf 8855256905078282829868) (lf 1466523) (lf 1466523)) (node (lf 778323) (lf 91268592222216) (lf 778323) (lf 778323))) (node (node (lf 42334217805837) (lf 3506485) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044936279962468516) (lf 6346436651858344083484) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 1153045214430691536) (lf 1153040261258608652) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 117108257235091) (lf 3285391) (lf 117108257235091) (lf 117108257235091)) (node (lf 532521) (lf 8264898036627138740254) (lf 532521) (lf 532521)) (node (lf 130306960629957) (lf 16107044942) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638257833) (lf 8560027921910960783380) (lf 15638257833) (lf 15638257833))) (node (node (lf 10330428896601853558792) (lf 963877534855512118) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968418967) (lf 6715398561528040243240) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330671253) (lf 13154607172) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107241) (lf 135252279214136) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 9076897063737167347768) (lf 4764803079)) (node (lf 88859811120685952419553314) (lf 6641611576436974796824) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1548469) (lf 1080958476085739564) (lf 1548469) (lf 1548469)) (node (lf 6510321749) (lf 7674593206973476683784) (lf 6510321749) (lf 6510321749))) (node (node (lf 5301723147) (lf 3293509) (lf 5301723147) (lf 5301723147)) (node (lf 3020201997) (lf 7527055294175667142684) (lf 3020201997) (lf 3020201997)) (node (lf 14564253833) (lf 7896125297933001785398) (lf 14564253833) (lf 14564253833)) (node (lf 8929278100447367282850) (lf 107761669537806) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7822230220957885309074) (lf 963853888912908312) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 64324987297813) (lf 7822203200455068467230) (lf 64324987297813) (lf 64324987297813)) (node (lf 100948774286038799349235726) (lf 747682759421771784) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 130851950936086) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 972878684850667668) (lf 1008918473160097859) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362543159) (lf 819747496393097256) (lf 4362543159) (lf 4362543159)) (node (lf 103366625961301253300994070) (lf 882795697320525860) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 127557308317776) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13356032135) (lf 3522835) (lf 1153056757825585222) (lf 13356032135)) (node (lf 1384489) (lf 8265006119719660945432) (lf 1384489) (lf 1384489)) (node (lf 12819226783) (lf 8855256906177794457646) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 1153049057083326472) (lf 1826911) (lf 1826911))) (node (node (lf 1006739465) (lf 3391829) (lf 1006739465) (lf 1006739465)) (node (lf 1433647) (lf 100066027552796) (lf 1433647) (lf 1433647)) (node (lf 1044953874766020744) (lf 954868679756595264) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15906676933) (lf 7305739393590442262542) (lf 15906676933) (lf 15906676933))) (node (node (lf 100615582834835) (lf 963877533244899358) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702591025317) (lf 7822239229252087496734) (lf 134702591025317) (lf 134702591025317)) (node (lf 16175079633) (lf 698140415144149006) (lf 16175079633) (lf 16175079633)) (node (lf 16175177933) (lf 8560262110191096102934) (lf 16175177933) (lf 16175177933))) (node (node (lf 10478164998020038606868) (lf 14228676692) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 101717107974297) (lf 112161460944936) (lf 101717107974297) (lf 101717107974297)) (node (lf 8191327264458147414166) (lf 1044942876092203076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 17181769832) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1335435) (lf 7852597337) (lf 8560118003799113007142) (lf 1335435)) (node (lf 999903581552459926) (lf 6198817661073102192664) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516123) (lf 8855220876281263800364) (lf 516123) (lf 516123)) (node (lf 15101272279) (lf 1152999579059339272) (lf 15101272279) (lf 15101272279))) (node (node (lf 13624254603) (lf 3195173) (lf 1153056759033544792) (lf 13624254603)) (node (lf 57728185999369) (lf 131951596797976) (lf 57728185999369) (lf 57728185999369)) (node (lf 11953940565911115702338) (lf 116559910174766) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 123710025179345) (lf 135249326424076) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 29138736029715) (lf 3514795) (lf 29138736029715) (lf 29138736029715)) (node (lf 7583686701) (lf 117658213859356) (lf 7583686701) (lf 7583686701)) (node (lf 100344827939109294114947084) (lf 8855401037858544992332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 82473304375316) (lf 16577847527) (lf 16577847527))) (node (node (lf 7896026205551422750854) (lf 13087637548) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407757334) (lf 117658348077086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 140747421474836) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 131407344877742) (lf 127554489745446) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 11074084997) (lf 17248952545) (lf 9002902921859335503928) (lf 11074084997)) (node (lf 125905692598437) (lf 7895963151853741735960) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575925) (lf 7822284272944942678060) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 127552476479496) (lf 1827037) (lf 1827037))) (node (node (lf 95118293049477) (lf 3506487) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936279962452104) (lf 7527028272577902870556) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15503909063) (lf 112162266251316) (lf 15503909063) (lf 15503909063)) (node (lf 1892581) (lf 1153002877996924942) (lf 1892581) (lf 1892581))) (node (node (lf 86321931657349) (lf 3408249) (lf 86321931657349) (lf 86321931657349)) (node (lf 11216124835161132335144) (lf 6641602572536254922782) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 8707854109071898132676) (lf 131955623329876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145129) (lf 8560181044298291658772) (lf 16175145129) (lf 16175145129))) (node (node (lf 10330573028832560971784) (lf 105564055650368) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651925158) (lf 7895990182247599030312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 13959913552) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 118760409858116) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 1153040265016705092) (lf 2617434119)) (node (lf 100617059377319) (lf 95667712540696) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564735) (lf 8855392013067104190508) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 9076545756577952743432) (lf 6241820701) (lf 6241820701))) (node (node (lf 5301985295) (lf 3227975) (lf 5301985295) (lf 5301985295)) (node (lf 95119232770189) (lf 8855220867485170778140) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027366537) (lf 1080963973643878454) (lf 14027366537) (lf 14027366537)) (node (lf 7047258181) (lf 127552879132686) (lf 7047258181) (lf 7047258181))) (node (node (lf 1237015) (lf 774708756574732316) (lf 1237015) (lf 1237015)) (node (lf 93091568007182266614972436) (lf 95668115193886) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 62127843434573) (lf 936833943771676680) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016382146554406048989228) (lf 7969732112650693017622) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1269787) (lf 116561319460942) (lf 1269787) (lf 1269787)) (node (lf 35737953542185) (lf 100066832859176) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441748119) (lf 1071946881670430756) (lf 119311441748119) (lf 119311441748119)) (node (lf 16309182643) (lf 135253889826896) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1677795333) (lf 3277079) (lf 9002983999846767853648) (lf 1677795333)) (node (lf 57727112241189) (lf 7822338305145354944536) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115624304824) (lf 7896071250339426730030) (lf 106115624304824) (lf 106115624304824)) (node (lf 6376054863) (lf 7674485122781442850828) (lf 6376054863) (lf 6376054863))) (node (node (lf 5435940873) (lf 3408215) (lf 5435940873) (lf 5435940873)) (node (lf 7449468943) (lf 8265006121918684200988) (lf 7449468943) (lf 7449468943)) (node (lf 5302214667) (lf 8265096213702441074752) (lf 5302214667) (lf 5302214667)) (node (lf 15369543845) (lf 8781478919489890746382) (lf 15369543845) (lf 15369543845))) (node (node (lf 118208171548823) (lf 10603749406) (lf 118208171548823) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 7527136360068471586846) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704933395) (lf 828747553117241358) (lf 5704933395) (lf 5704933395)) (node (lf 15906676909) (lf 9076870023447705403414) (lf 15906676909) (lf 15906676909))) (node (node (lf 121506572181645) (lf 15033172035) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288703145) (lf 11274928168) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798001593970114710) (lf 1071965573368102982) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 135256305746036) (lf 7986798647) (lf 7986798647)))))))
set_option maxRecDepth 524288 in
private def p40365 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfb4531520da41a3cb47d681a51ea148369068f27035a3c7a906c1b3034e3d22905c11102a5482633186250d5d481e00e80bb21a5481635884e90d65480e3338577107e1aca900c5710cca15228ffc2030222434a8fec6ff049d16ae2d58652a3f71d143cb51f98136031a844c3ab074a10ea13ac47508ee09d283fc473077941ee08881969e1b159c06f87891e19344e2b3856f0ada344a83cd07d20f21e8c83d5049a092422483c8823208908de112803105ba08da824d04920fe20848215049904a207c82451f78faa441a8fac11102b147ce0a78382a3e3026c07751ef813603aa407c09b0195203640686c9101d43a60f590e90ca5478609d91e0a3db08ac3938274a3d711bc8a051e981de0b1404d82f28d6f124c331866509691ad635b863f0d6922f64a188bca3cf200453751e589261b0c2c584b50cde04ec2df51e389261bec25a866f0b7242b28f0c66f2159477e17682f5058a03228eec80b10120eec2fb420783d2081a8edc6870d5d476604d80c8a3af07bc0f480c8a3ab160c3f051d3813603b28e8c36702a5473e11682c50049473638b8794a39711bc23f51c980321b5a84ec7150977123425d5057a0ae208440f9052a0af415c412909ca38f123403184bca38b0d1421d51c3809605528e0c22b0e461b5a429c8ab10a6238425e51bf8f3621828dec1190bbe16328ddc2a70e4601a413851b9855a0baa706c1070212383244fc89f236f252443151b58e6209648d9c79b124922be4a388aea363005c00e80eca35f0b0c18748f9928623e28d6c7170e8146ae48b86969283110c23d485990b22502251c48b0945236e4a388daa35346a47cf82791f1d46a614882851f09469e1128236a34b08ac39186d7003609ca8d1c369087546866e68dc31032371a8cfc48b0dbe128a8cec7d70ca5466e16180a101d546668cc810701f23b6a8ccce7b02023a528cbc7f3107146560888154a327087c23b80f2a32313f432c851a81a305fc3448222819b033400680d0a19b11d4866518f8cd612a42a0518d83c611a40b28210a317078c23580e5042546263f787e90dad148e48e891f1199087e0f5821e8a3b14743198522a30f17648c2c903112d460e338883a82bb20e441d87d50dea1b5a0abc157001e0572244c229007e1bf41bb82ad0499121e2448427090d212e00e80170d1203b2424c009109621228c0c74b0a0d45fe04f85290195131603a84c4910b250c44244c5892a17cc39284c4a2fb08ac1d682a904e545ee37082368b6b16cc31645a98b5216d432951798e3a09ca8bbc0a1060603aa8bac6ef0e8145ce1a6843aa1170d141df4f1980960562789cf132086411440c904a9e273c4c83c881d21153c4e412881b21013bf6088819a9df73bec78c8f17104a3c0277dcefd1e26206c77d4efd903a206477e5171892608a40268024a2df1604329516d85860baa43cc94910f124ce4a38932a2d7362c3295169a2ce249a46bc91311ad459e4a4889ea2cb0f2c51a5163822610ea452c04906fa056242bc8571149029e0f780a6a2c3028c076515f8e421ca41885145847a009242ec89b0d3221744904893a28a224a8aec55722b7216c44c51598df21e128abc01d032945563a28794a2a71c9c1395151845609d28a7c117032945360888194a29715c435750b58cd242d28a4c4590409451e33d865b0aae1a64477c8ef228b253448a5143829a04ec0124147826e051c012514185860c52102c66f040944fe33585bca27b1c9489dc495098944e624a8729098944960f49124a26f08ac3948274a26b113c24251338cca15c42a051318b02170a897c4510909448e0f49122a25b2534477492f927624ba45cc85d117144ae4a488d4a2531ca41395127922a23f64a688fc91e7222c48b485b90b623ca481c859120122fe481891f117d445e0f49116a24b19cc891c44f040d448646b89131145447e22690f4920f23544a48906a16f19cc85b511d916a250c44651178cea445a88dc8d51292249a88cc1eb03de03b288bc45d040d445638f8794a2270b0c18851118d7e202a887d10f103e20847d6510f9f5e208c7f14fb59f6a3fa44128ff2a21b1b243678794a2171afc3608794a2130d041ad51078e3e202a882c15109661712881c44d08fd4406202847ea1ff100485c50fd878e43ee21a8318a1f3030410350f7845a08bc21d50f585860bc2879c5030ca543c622d87831079205640a88131fc543be03680eca1db232c445c94b111543ae11d845305d543a608c821ea1cf232c459c94b1165439624b84990ca5438e1a1835ca1c318142be85a0a1bf15f42ec50dd8186090c17950db86ca435a86cc34521af0b0c229843aa1ab11540a090ac90bf217c47e85d8a1a7081c101845502b143461a1839aa19f05240ee50cd83d605f410f479d913a1e6e4a388a681e71e6c363879c81e303c400a80f2919f217446750cb87fa02140c081daa1930444012422183d60882863c5810b7d431603280eca1872324860c94d112542fe05482f0a17b11fc21483bea1770ffc85cc44b08fd248e22982ec8d7b1af44928947124542de0f480c5216b116410350b38ac642c633d8698a15f1b3c360845d0cea42b4102883d02821fd2102c1e902860812856c1e9040942ae0f0865b088607da854c1e30cfa119410850a78122077234ec5010a7d1a6e34e862f0d35) (q (ReplayFast.packedGroup 6 0x11d410d4f459e8a3e2295fc34702354af62cb92a490f321e443e4c71992205c463852bb8e32492295cc22b0e46495c01292b78696046a8bdd17b20220a1480152b5a47a12f2959c5bd256319342a052af8c921aba956c68704393d167c685cb1e89403680a9013104a4032955c503014d43f623990fca55310d41e3485190a222aa953d11b24d546ce8d9926aa54b49ac36f8037124e44ac25252a38e1212ea950c05b05f21c2c12c526b8dbe1cc2930d239248d49164538254a48714448cf5191a322427291dd2a10e2a0be48c8522ba21a4a32913c845090d47fe23a91e58d0e08828eec71722a947463348202a323238c4568258a2f70a6c1409006a21f1c8c138487b834e21ea882c72723b924de02a8936a1f307a48ff50d383d2434a86cc70b21b13ed6386924290070184401485380c6214a4a6c00f23c9252e8878fb49287073c91d49398f4e498248fc05524892476249922a9227018c913491180c649aa487c11323a12436112917a921715748c849098cd644120fbc1e103ed08360f1820c8427078c10948d18ce643e211ac225046908e6112823883f307840fc41fb83c207ea0f9c1e103e507d60f081f4893f122c24f44a189161282253c48b094d08560f182148423078c108420f83c6083a12ec22704b909561138254897b123425e4259844e096212bc22704ad12e624684b8821f2344087409991a20262460c8d11181226e468889a91232344448488791a2221a43ac8d110e923ae48f891c918f247c4754855918e2152433c8c710cd2146489885091c3244c470484f9272213a474c93911d121ce49c8872916b250c45a486d929621b2434c94b10d1239e4a588e690ef253443b48bb929a22ea31ec9110c792316486863c9187243c31e4877921218f2436c90b0c791096461842490d72314212410f90ee043a04cc86d0131213e43580988013213c004484d909a0022428c8510011215642a8008a5431c54031854d097549b602e926ca4431864910524780c6491a13ac22b04e947f611491fc846f1b9411b51bd893246f284ec063213903460f580d0a303125c8c0518b8d06462a881c46f220545de0379176a16b07a485a411b83da046a167c22d059d09c6115827084df08ac1374507892e141a100c1e90401080e0f48202841307a4104424f8452093a126c229049909261148248849708a4125426d845609b225ac49309690d3e117834e8b1b12642c642478452091a10ec1eb0439088e0f58222843707ac10d515380e6454a8bec07322f944de03b9136a1e319c4878529f886a10c41df529d8b0217d217ac17500490bbe177842b05e94a6e035913aa37700dc91451b582a6007406350d9850a46d2185c47321b109ce1538069045646ec3918305061609ca94cc35102b14a5e03482a7129122b646388aca52b249493e52938a061512139c27325230e8421d528f8e3e48d4883528d8e3e20228dac22705f61eac8da528ba3661cc2480c63d12021762944c093001a03ba8a9c22b0776454a943c22b075e1c9c13752078ce6481a4a4c22b12914a1648b88f7929623da93ec7a30e6148a624586df245144e6246927c8b6f01dc89c45ab8b6e16aa252c48b0949096e113825aa507115c21d5243844e49b41809242a5031c7c8fd527f805206c4041527d8b9612f2918c227246149ee31e89019202250c4865279813e194a93bc0712275495636f87050f561cc24a4c72724a924ee39388088bdf235404145e98bde17a22d3c5a70ca524b64a4892c926b24ec49a526185b61b8c28b9260a4eb0b24187527388a60e1a922c22705064912938c0c502a9214e2e58852a4df1bb43a287b70f0949b638685550975214e24682870e2a214c935c38f248d49a63ea880aa25308ac8945179845645e22e2c03d012517062e086410b89499e37792658e321d02931c64d0c9217d2457c435061d229e45788a6928f10ac187487b806e165c08684a502e6234c4a3887a86e70de42d987f486cf0dcc1b3843aa4c31d0c3af525f8d961b34012525d874610ea92dc2f701dd489e2468397244e491c91cd23911c1496629c852d0ca517a62f48652927b1f6421d43b5876a0ee421d48038e22123491385d311c2200c489893ca4af08ac1395255875e09ca929c48b005a129277ec1c31df949463db87170f31493e3db9154a49b222c44a51b7859610ea46ad1b711a9492e01685fca4931f544045247844e1c5412d517d8e3a45f2434c8690131491617c8258a487238491c8258a483123438885c9097948fe2d88154a47b44ac46e523b8b660de40ac5239922622aa91bc6490a7d48d6367879e8bc7178c2ef8652a467236c492523185f609622fec48b0dce165425245fb8bf6191c2fe522f8c3a48b62c085f8a4571f5437d86d6a453165c25252278e22174c25e486581060f16489886487870f0c21783c4a44b00ec407487f844e21fa911c00f001606528dfc00b032d24de113828704b246fc041487f8e16017c12d4389926e21fa1c2c38908520e12910c663243f1a14357512980ee44a290ec17f0d1217e290dc1430cde16fa90cc5712411485e01d8093002a032a0cec19d1e4e06c47d6419d835e06d47964199833a005c0cc5215a42a485c7c782931f5d485e14b829f1f0d485671f8e39052a38d2909c229008a091a908c3e5079a0f7c534520f87e2) (ReplayFast.packedGroup 6 0x124c24b853e8ff719649f147e58ee21d9436b47598fd61fc436b47558ff61f9441346bd8eb21d5435e546b88ea1a240c8821ea8d319e468454678d921afc3fa54658cb65102a31c47502fa086aa30c68902fe0872a2fc68902fe087aa2ec475031a086aa2dc7770a8d516632d944128af23cc34b54558aca19eca29c65b288251464798698a89f03742b2821311261a6a43ac8751241513639984bf09dd512e0608208a893193432485f8a88f084ca22c8930d2d510e30e9424a883112405881f8a87f19f45c3543d88e2211aa1dc6c90d961b343fa91e1004950e612f8312a86f09941e146bd8d7a1cc2a1ac45d107150ce2be86070b414fae33a93eaa83b19d4a0e543184be0ad2a17c6fd049d50b633a90d4862f0ff413282b486270c5c2188312a8171154a05542b8eee14faa14c57d10ed509e12f83c2a84b050c2de5423a53e0c42a10c18303b5507e33490d4a83b1174856541b88ba445c29a9182a8331a1431086aea82f0d0c9e754038cce500a137c72704dd505609994138b12046aa08c46f2201503e228883a917322e4415540d888a08cc1f38362a817050410054098df2092aa03c46f21fd5016421883910764dfe37a937f0f09500e421883aa8030984133840ca7ff1f6c2c653fd8df2092231cc51f0c721a4a9fdc25f06214fe62278482a7ef210424353f58cae183c34953f384924fc637e86f910794fbe30785a0a7db08cc1ad53eb88ba20ea8bfc77122fe4e829f4c45d04094f9e20d835ca7cb04742cf53e389fa147a45cc8b912894f86133907ea7bf1dd43b486d6a60711b498153dd87f211fa9e3c45b278d4f6e11d837ea7b30d141c153d78c9215129eac26507794f4e3338838a7a319a485a90ad008602e40998024a79f11a43408171100208541cd88bd917a225a9e3c667278d4f36391826ea79719a485653c98b0a046a47dc89111f54f1e41f93aaa78b0bc49e1c2eb27831be412653bf880a02140ed53bd84764ee49ddc82d05d94ee611d8380a76f11349cd53b58b0217da9d9c6850c421ac29d8c4fd0ab14ebe0a48382a75b01bc01253ab8ef220ea9d4d15b0ab14e9e34390cca74b11449cd53a38c121a6a9d0d19d0fe94e7e09281f6a73b053c856539b88de12129ccc46f06294e5e33492c2a72b05ac1cd41fb825e07ea9c9c405090d4e4638e826ea71f23a4447538d90b220aa9c5c5070ca54c564458882a17311b41f990b890d7057c3fb83c0909f097c18744ff8cd2448a1cac669040d0e4e23683fb09050b560e0907a85a700fc125422582220714021931483ff010c0ad81e903fe194a0b6c225091a218c43091670f36236c8d39247097612f416a82d3072a0e4c0b6886b109213fc42750c980da43229c4c71504b14a0e3fa834525054e1e089834ea60f01bc98353858b6622929c1c30d01dd17f601681b50bde17f2914c02924fe235491452cf8b364b3a461c85b11854a9e03792a6a7030d4411c537f8d9e1fd29bec44f08fd4dee0149326a6f30114125535980924d6294cc6eb25314dde3448220a6eb1bcc8d653738fb20d3a9b8c6ff009a4c829b7c2710616495a9b6c073075a495a9b5c0490dfa0df41265369951a157454d53678be244ea018c6e10061460637f804d09691d3604f9180859f1d341675365805a020a9b1c1150b19178636786c10fe917762f085dd0ca54d7636f935ca6c31bac993535f8dd6128c8d3850905a2203a9aec4a5094619742be935b8a3e23a44615323854a4c8a918c70f24614d6615786f326af0dd412646e986aa1ba29aac6eb09451ba63748238a6a714043a85351868a0f029a7c59722414d36394827085cb0dc4172534b80d2024a9a4c7b50e614d1e251911b0e614c2e032809b261500c601882d7234d4d1601b835304714d0e02f838f04b54d0647c88c4a67f1bf4126533d868a11cc1e0533b8c7e17e299cc6bf04954cde22990f4a18f0524863533582f2046a999c2b1007e01a499153318de6092a997d167124e1cc2996c6470d5d4cae01c86eb264e0d4c994c8d910ae08e2993c59709494c96148912085cb0b9412351218dd6469c89084a4a6471c743799321a4ae09c4126830b04954c7e37f824ca63b113423f931b88620bc298cc6ff04954c5e03381c701254c562d98158a6270504988c4550ce642b2987c0390dc21cc4493912b22ce128c8d3850905a2489294cc039094a08e42c79298a3671c2c8d945498e160a2c12c45438a86190c2a452d58f364c2c923801d25a94c3638a806305f6152c8c852e5806e4b92985c71500c61e6c92d8258a6131dec3e65307861a1c8c8a852a7861a443a921d2a7248516be2b084ba8b4f16bc2d3530580c244e2981c3fb08fd4c06171874925e54bfe2368480a5fb1a5c43689169e33044478c52fb868a0dfa97cc72704e14bde16586d6a5eb16e425a52f3813a0b3a975d2eb1da14bc62388484952f18543048a96a5df191c2de52eda21646b2975c1011f154ba638b86ed0f6e1d02973c50f233d4b962cb84a0a5c71bb43a052e18616103a96fc88b21554b761d1819aa5b70de42dd52d98e4244ea96bc6630b7948ee02d923aa3674a843da91b2a5ab0e2c0cd52d3827a046a921c03324854b463ea928ca59f1b9c25252cd82d612f2965c6df21b14b2617c8258a58f109c1e352c588ee086a961c44f21594b06238821a9f13))) (q (ReplayFast.packedGroup 6 0x35dc24a94eb294a011c6eb4d95a9ba077c0848d491aee12546ca94eb008e37626cad4dd03be04246a48d7703da07bc6ec9171098e3e2c7028de90dc236526ecd1191baf03f46c04d779b9237ac00591d69a9304240ef94dd1b92352400580711b4e37526a4cd490212077c6bb8da99b5244646ea4da99b92366621c84331bba44641874d779a921b7c88c80fd1afa35dc6cac05521b1352608481df092a537403b94eb008603f4a548da9092a53ac02280770dbe36bc07e8d771b321c143d5892712564a948b383c50b2e352404191191b2936a624a94eb008a010c03b94a51aea36a46eac0fd1b0936a66d78dc903d214d426780cd05a203f46bd934f1b0d35d607e8d749b3349546bb4d9580a252f46c24d778ca2192c322864f223245aa6a4cdd5025608e242bcdd71b321be463882e9049e0dd415e41dfa9ba01ec6e481df10ae009c016802b005235242ad8de303d207bc06782e91bae365437b84b50b6213da6a4cdc903d207bc6f580cf05d23e2c6eb8d950dee12d426d85b91b52376a42bcdaf1b9207a40f78d49021203246d380c71aee0b4417488d910ae3e2a6bbc509233e37aa6a4cdc91b5e002c0218dd91a9214246bb912b233e04246f54dd9808a010c0058daf05a235dc8b3890d1b6135de6ec81ed03d6218c46e808301fa06846dd8709097a171c88c81971aea068c6bb4dd983de07ac02b805500a2379ca518d829a9307a4066485790ae24320efd4dd1b92194432586450c9e03f40848dd903be45ac7028da71323002c88c41df8e1236bc6e481e90f56077c6f591d7019a009c023804505a2375c370899083bf1c2402b80a91b5e077c0f5802d24aa1b7c49389252256236c25184bb097a14242a9855123ae4d7400591d31a9137666d78dc903d237fc6fd85351b4e53bc0668027008a37cc1688dd924aa45a44864deb8a6a14ec6fa4de38a7613ca48fc715123d37863a287b90f2d377e6bd926d1bbd37763a287210f761e626d7cdc904ee36b46f08ddd18e2536ca70806f1b5d377614e828f1bb937866d6894904ee53746b18c71052235526d7cdad053a03f46c44dad9b5a09dca6e8c71808a31c26d6c94904ee374c38e8dad1b5635aa6d6c9491ba609dc147871d1bc636ae37694d49b53207c6f04da5809648fa6d1c18503ad36460e0809298e31be4174824a929331c46d98069129209dca6d8e0929a531c64a482811b69252613b8d9118e2368c6d2894903a246826d3c53523ad369621c843303d61c7413892e929ba474c18a4da398e2364413b94e3011a497c37681e903de53cca6d4c71810e36425aac3010aaa31c45aa4d9184ee10e421986450c9e37aca49806500d201ac033830f1b4a35dc6d4828504f20be46d58da325d24d642448dad09ca36446d785c30aaa369c2cd8c8ea92709dca6d94918076024a704c2e9292d37ae6f58df7801600eca6d4deb9c1237dca4994d100ca01a4035949109da4b6c6f5827925d553ce3a091d70ef6031aa68c2770125524e70494f329a208aca4954f380d2524a704c2770df2092c17494dc9bef137c0af82770c961914327809309d213ac26980690bee4b6c2de8deb050a37dc6ce8dfd29e638226f5c64f0c8a16f4325815f0bee37ac6f38de51b2e53ce2e58597034e2a4246ac8d524fd53c63ce91a6a9df011c29891d6a9db10e421681e903de0324066804505d953ae0f681ef045601dc01254e985da19440f4864503de033406380470a7d52660389498a9cf1b6c1458730a9cb430c23d534d80ee4d32a71cdc7050a36ca91fc1ed03d248faa70c283053a37b260ac3971829537e3df80f2a9bb536c6b880f9020635e40328d52a9b735c407c91191af135b605980dd1ad9536628894d780660b5c375949ba936469a997c0310dc24cbaa4bc03f292d53563e18740a9a736c41468db4a4a31d1492854d183da07bc24980410049531e21c8433298d533e38b924ea99b35ac4168d66a9971c743a054c98f8635aaa63c3112931531638e82a90e81530e2aa84d11ab951c60249470a9831eec8fd51dd8f764772a5fc2a50e8152f602884cf1b0d529e1d682be9a97352c0818d709a97529c6a554bb8e461e52a5cc7b90e3e4552018c291006152de3909154a96b015c25e54b38e8a4702a58c493092a13d296dc1ed03d21914327815525b6054aa57c24305d552b614381b50105497e0f681ef24bd52ae38d84f0a937526c45154a9a23235d2a53d11901f23532a52c1ef03d6528e18680f49bab07b40f581a1035e068c6ea8da3075a0652a50c67d288d527e28b84a2a93b1c741384939927224c4a4dc8d7094537bea4d82ff05f237baa4dc6510c9619143278d7d05f645aaa4cc1ef03d603d2a4bc1ed03de092c11486c500495256232847aa92752442728dd39ba609e41478d569ba7374c1418d54a923524414882851ba552466ee82791bd9523e26684cb0571263e059898ea91b0b5c4b0548b85222646997890c92c326440598960a913018c86c548782ce083a8cbc66d08ae465aa42c72900ee4dc2a41c0b703f1520612f83fd05791dce3b387730dad51fe2ae8659016e07e49c787faa8fb08b4115830ea8f719bc0518652a8f3196c9cf5477a22e010ca0e54758312063c012544d8ae61ddc33885810c3612a4a2685bb0d3a4622a39c5810c3616f2a38c37d285d51be1648314a8db) (q (ReplayFast.packedGroup 6 0x2342704c44f040914de37c85369abf0dbc6af4d598df63562703c49529d5381602693189c071144a014e018cea50d26ffc04d23f937f6238945e9bf719642b486989bef1984a414df58cc211ec87694829be7196c22386150d2e23cca3c4df1840e51dc0654defa15a081c04d91429bdb099403282b89bd705341044de988ae05243f983829bcf097c83f4de58cca15d435646bd8eae1af26f1c65f2881359e3308d669bc311649e84ddf80ca0c4a6edcdd90dae0d2486b4dd984c61e4c8894dd78cf2196c34b4dd5a30e08426e4c4311b4f109c1764d9988aa08126c4c68102ce08426c3c60b0d353606420912e909f11cc427463d89fa197431e4d7f82fa11d41de4d7d886a10a411d82ec9af70c4418a809b275935d62e48ec89ad719cc1034d698f06460a6b3c0b303f114de02282e9049d14ae29585370ca50e7e01686df0e120e7c041886310c244ac46d84a50c0a52d21cfc709005a1b7c309860d256a12921cec39f08360e723c6c7430f193596341915d041d3586394913b0d1209d613a821e9abf044c9b9454980aa15226aec6f905ce092a6add12b22ce4a626acc04b25e9355601c86eb0949354603381110382066a6a6cd4d053a0a0c7784d4d9c2e0a1470d48ad9c2e09e470a485783da07bc42b4595895213e20ffd28b04b1077e0ef8d6703fe357c45681011a9907fe45681ff03be359c6b094dd1b5e372421c81e9086614d46ac830f0b2a357424a94eb098e009c02180451ab6353c6aa80cd0b2e0b4489045959ace165445684331ab251f46a881ff29ba12dc6ba81ed03de52c401245959b9222b421c84331ab20c5418781df1ace537429a81ff1ac236bc6c384dd24de35546ad82d1007244842ca94cc9ab3354445681ff03be359ca6e8daf1b9235a46b587c50e3a361c8fd871d04e20aa46ac94dd09ba356c6aa822b1a9a35840f681ef1aca0bfca6189a3265600940218d4e9ad735a41158d5103be359c4568d4d03fe3584a6e8daf1ac635ac6b282ff0f561c146bd8d5d092a53ac26380431ab64af46a74d7b83da07bc25b8555134600946bac04709e935ae6b48dc90e4653026b4cd5103be359c4568d4d03fe35846d78dc91aae0be402d8d6b1aba4e2445588e11f6a49046b28d690f764a026b5cd57098e36646ad8d65259613446b14d51a9ba37240058da6915b53746e491190016369c0ef8d67223201c46ae81ff1ac201b46a8806f1aae1c540278daf1b92357c9869139122635944718d69115a1c7c9c482f71bc235aa6b3cd6729b607ac8e98d6729b637dc6e48d7d23ae14ec0f781e9018e0b442848da71b5e37543838d7a9acf37dc6e4806b00d20194a6e8d7523ae35f429d92eb03de07a406382d123ae14246d78d810e0f1bac6eb43578dd600e41ab41ff8e0e135c0ff4d4982ca3682383c1ff092a077c6d78dc903d2537426784d50992357c6b18d5b0f6a1b7c6a494eb004e010c0228d4f1aaa0d5c6b386f51afe249c92a87311aca1c1c3a291c10faa35a26bfd12b22ce467c6d4850905a203326a4c4c91ab613546b184cf1abe1ed46ab870b236649ac6a6892500e21e6c6a48721293244ec17b85e504b2017c6a84d4980e2531a0ffc1ff1b5e35fc27184e91bee35246fe8e031bb244640808d889bb301a40328ded247636226a4cdd91b9207a40f78d4929b93766a6e8daf03d207bc06380c905a214246ec806900ca4bac3708dd71b0337cc6fa8de5247636026ecc1e903de032428480c705a2376436f8dd7223235ea6ecd1191ba936160318d849baf00e4a4d4d9b80c63ed26bfc1df1aa50d5e9678357265107fe0ef8dc909da53240ef84ed09ce36bc0ff8d9b0e2e35fa0ffc1df09da13846ad94dd1b921bb46d78d87298a375c6ac8d5500721bac32881ed085a192c21b864f0702359c37488a311ae1294967858f03fe353a6ebc82d1ad537566fa81011b0135ee7c581011af536a601c86eb234d366e6ae8d5f1aca4c346ab4d838ef603226bec1e903de352617480c683bf35246e494dd1b4e077ca6e8d831afa07ac6c5c06f23a5361e1528c709b0710e421981eb062203c46bec1091ba9077e0ef87171af935fe8aa8dc89aef006c8e44d759b4e53726a4c00b29b60114023802703be36bc21c84331a9235dc38e8d8713220c5413882a91b06015c6bf8d75035e375c041886510c2236c6ef4d758016536c0218d749aff03f46bf48659b2a06bc43288a29b0703f46c14d8783be35dc38e8d7da49e37226bbcd771b92077ca67800b298e03f46be4d779a92002c0ef8daf1b92094402a8d771b164774a638def1b0e21843cd923104b21c546ff4d878016536c0218027010603f46ba81b11b0d362e00594db008e35246bb807b09e135de6a48dc903be36bc27394cf1aed361638a91909aef094400594c701fa360c6c2930d1b15352600594db03be352426884d50086011c6bb8da90212366a6d4c055008a009c6d78da910c644ac0848f8b26c238026d4d27f021238026bbc1091be935260ef84d11a92077c38d800b29b6011402180471b5e372426a81091aee0aa46d58e069b2b1bac9a24d779bea366c7c58df1265638026a4c1df09a204246f448578452011401241df9b8e537403d8dc903d207bc0ef849502123524013802d005600a4a758deb10ae033c26382e91f15352608481df29ba35246bb8d951b52) (ReplayFast.packedGroup 6 0x56f622982432ad556ee36586d10f2956e6161871d2b7253d2abcc453048655e2adcc453235a4ba412282ecab6f11c42414a6d87b60fc453655b590821de43e555838e32560c40555b3816607d2652c32306763292aafc08102ca0f647a4955f1c7156c632480b9014d56aead58896ab5f30441918ca69cef15f46ea43919f4a0e447dc4e539cee0a447295575aaea020454e55759c7e435c14883651c6952be2299491295d26164c295749cc339841428e76a95f52bc04955ad868a0ef2ad5c885037956a63df84f0ab4f0b8421d4d839b060baaad2c21f00da0882ad1c453029602fc10055a18126524401e8200ab3f0bec7fd559da3e2086aacdc067032956668cd91ef05e1565e21a82eaab2b114c23f8d0caacb5594730559381020f6471c559180ca024c00680eaab1f488c0338092ab1b1634329558bab160a4c1438f84ab1738dc13d8e34ab13562414482871c7d56267cf829f1c6d561e47d9432ab0b3f947f387a31fc5560e3618740ab031e2469a528980ca4a22aafc45300ce024c121955eaaff114c121814b06fd55f63068fecaaf7019c0cd557980760baa97cc06925f155de0349256aaeb4b243c887932a0155ce23790baaae30054064556f807a0e129eac18d27a955b623b90d6a5931dd4964556b817e0baa86fc60721bd55a60af821ea77319bc9dc556784de44dc13680730bf55596729827f1ced558e23982c308a608ec1fa825f05da444c3db82b6aac311841ea847a8ec304743b0555f807a0dfaaaed55d07d60f545ed555d94da0f4c520555b8586115c3bc883d2ab30ddc1764763a71234ca3b0c0a903e51aee3b186bb0ec135f63bc8d7c90231c7c408554d84760bbaa21d3891a6950963bd82ee9a3b15b468e530da85a4c34aa695592ab65094a21555ba61a211aaacd30d2a2d49369268d66aa9b4c34aa68403273d555e872815ca8ff2c84a3f8b0aaa9b55349869555908e3ee2aa9c33d1a8d55361eb8ceaa86b1fcca1a54e381ba39ea986d54d29c64c34aa8c33118d14c3618581df0ea64c32a71d18329c5553667584611646110c1eb847b1196222c6b3954d23071de498649338eee460a3c5c9330f15553e2218d66aa9b31a469284570eee378c3388d3d0fe620f2aa5c6410bed5526032806d03a9551e232944eaa8b060c26085faaa872324860944f1a695506320864d0a8d54fe117950285eb0b1c21d417b82f60bd2a7ec0c529f9486e30e8581243554f62358212aa7707b41a390d6aa1f03a4a87544b8296512a9aac0db08d64d52a9cc573261154de12191d8aa6b12a4a3955338442026ca4d553180e609c2a97c13902960092a82d2c92a094b3e39f92ceaa5b0fbc1eb8a6caa5710d418855298fc6209aa93c66b28b5549623283ef29ca36229cec73f2739548e2548542a3e711548f95521a186084aa8fc3ed07de2902a8ed475043d546e3a282ecaa33140ca4d5517864e0cf4652551582d606ea938c04324e1544e21a842b08724bdaa88c43508560e02a87c0e7004954367dc8ff7104a3fb2a85c3490fc154261c083832a0f012412555058586114c8898315266e0bb4115809b00de53b411d82432642435c3659503868e0092a80c45321ae43dc1a486d69bbf01a46ef54ff91d24e2467c54fd8ce60822a7dcc71070d53e609c8024a9ef0cdc1988bb0a9eb0c44a678314a9e70b2418c54ef9fae3e2c13f8f9aa9d73b4c768827f1dbd4bde87b92f70875539e232846116f1538e1938331183953560229330a9a701148fc54c388c6530aa68c07109e9533e0379256a99b010c06554c9840e42b4021880ea98f08ec15c54c388c231d2a60c349087552f6249849509dd52b676f8ee510323b7268ccb171ace3462a54c349070d529621d90f7058e1b5aa01c4532805528ea72918ca937087c110806d01dd526604984f2a92f011c25a5493803a066aa43c337064e2f02a41c6731fc214d410347db8fb61b5aa3fc56d28fb15e47f0529b89f24a6c277547b80d209b286dc2c308a6077c86d82ea9ad711546b5545b895214faa27c0dd0d06084aa21c33d0662319aa1ac4a90c521702a12cdd10615500e17693ef86ca10ea9e8c453064e0cf49cf8ca504764af29dcc14f04114eb62298673018a08241ba82eea73f0cdc19e8c0e9bdf19bc6f7539d84be024415e53898ac24f8a9b3c5830b754d861639352a6bb18a4a1253558d02084a9a7c459018a0bc29a4c47508754d1611d8d7d06fd3bc622a8ef0a64f05c43408210a64b114c11d8d7d070d4c66326853ea61b0cdc19383311822329c634823b25eb0b0c49152dd88aa42b2967c09104760afa964c453048a4af616182eca5431e443c986d6a5330cdc608528b8e16539a940c1e928f549be33d944ea4db1124a3f525f80aa52b2927c65727dd490601c9324a47f1c249a45207801a481a6b0c0771ac147f602b84ba862f021418b51dd8b02510a3fdc55d0ff547263409486a3231ee48aa51878ce2516a8b8c447273d45ae22993b8a24300e48905169806e4c9a0f3c11725b9079602d92c8821f0794087409983ce0262434c1e710d137de2248df6a27300e49aa512f80c64e2282bc0652231414601b92ce9f6b1c849b342d580ce0b52778c66f27390b9602282e49c370a149504e1788e247923c7c5550f4e1c3417f87430f1d385682b88131036206482848d183d2)))) (q (q (ReplayFast.packedGroup 6 0xc3a1d9c3b3061d58b616190f52c570bb4b14c0452c4f1bcc1265625807e0932b11c23106b5548e2b99522a99f1c74a675621888e197c09781f6ac3f118423d561d807a054a993c469264d0b0616082f0ac37222c0fb531f809a4c7a45ec88d116a0d621cdc1710d020e6c45e8210879b0f3465783df19a10f361e683d3196d58662378480ac2f44741ae5615801e005c049561385e20bb4b08c045267d583e26985f6ac1b49c4423560b808a010c1bf560988ae1d8c241560788ee11faaf4cceb181f20046a14235981e08d460ed5511a19303e60e9605046a57a41ff8c0eac0b11bc6c054bb8e8a52eab01d1d300e20194279560180160552affd1952bad57f61c180490701362e18a8d8b062157ee00a800b019557e60108013018d57de22b87f32beb19b441e55f188ee57c2af9d593012601042a155f1ab4203a4af7c067043557b6aeb803f06fd57ae8a690acabd33074af3c44b2395579616480bb2555578606582089887578462155e38c3616044a2c4a9227d23064608944abc30cb45f455df80e60c4aaeec22d04560c42aedc26727c201b418955d9917a0e62aebc37f28fe092aaeac06523a5574e8608ceb1742319c69a55d184c60c4aae7c30320fd57362c0861b0cd612a42dd55cb831a061c01255c9ab8e01cc1874c6788d2513a607cc6717620cd46074c67865a0cec63355c7862a0c3cae2c72324ad45be335916e9c6b38fc71b827f1c69570e00580eeab5f33ac6088253194d565600680928ec71d8c70042cf81420b3aac9d49100760054063544b8ce61154a255589911651029cac801272955c62c0955f8c3616faa96c5890ca547ce3f991f2aa13225ca7fc885037553e6a35862ca9873bc422a81e90ce64c4c468920729f24b72a57c7e3023a50caa3fc37f0dfa0e0a9eac47527a94d261a29348a7a30474a0e5325a182472273bc6810c0e39da98ac3810df25422986d30d194d49c63389270a61b0c9c18e8c42a4e31ddc41e51c180da06528d2c3f1010206fa8c1c06501253cc632f81270c261692794c47104413c96335853e9cb70fc40de4e558d1206441114c1d983a391e18e8ca69a1720042be860502e21762652c7271015307611a8c68978311c487f49859caa391c14a8e5a9253562471c8f9705163eba35dcbc1065a307211ac453046a19d435d883d0ef224a470046bb846a1d8c229898504761aec95e882d046a07a41858ca51a1a4c34a968fb88d771aeca8b955e9253329442347af8b1217da35dd183046a1aec3b1c37928391aee3bc9570846b2c8c35d8779194a2c8468586bb0ea6261422982c304760bac05487af0ef208d487895af1252223c474833d1a4619843b14d0b8f5e1aec3bc95168f5f1aec3bc8753046a43c465295af19e6198405987af2b664c54590c847232d1ebea7f888e8d77261411a90f10476114c99294af2a9908d665282350ef21aec57f833d16411aee3d782350ea6077c185882d0f061de43f987e3194a56bc35d952d1f720da486b845f2b251ebe11a882d0f061de4a3f82350f061de43a987f30fc656bc65295170d7729dc67f931519e6342c309865f2b6602cc2b6888f111a23a447c851f0c76168211ac453130a08ec95e82350d760fd4a6183c90fe655340548b23088611ec465888b03f2197c69e46bb88a6261411d92bd27a235a465295af108e1fc43f587f30476114c6be954d06fe0bb4938822d058e008c3ac91a50e6a4704a9c423588a6261411d92bd27a214243f98ca52b5e09dc168835114ee33fc98a86132ae20de47988f251e5a1b9411a88a10e0e24bc79486bb09b6138479587af1e5d55c6229898504760bb42189594a7a355c44c293d107ea530c1e487f32b5e2c8cac9c44312525576876847aa7a355c44c2955d27a155c63f98ca52b5e261411d845314ee2bfc67f931519e63204309865f2b66223444283291a165534aae82ed23be0f241fa8431001606ec668815f02ca56745c1555d8476114c6be954d06fe52be02191dea90f20042be8dd58d02375298aca77295e2bfa970c84710754a6698a81be9a33197c94c4929888624a432f8d18930b521cad78985194a55743a981df25c15576a4382c32b5e2614652955908e6103aa8fd491007655c2a82c675283a0de441e54af824e33fa541c7330f9924a62218d1903ee359c0938a828ebb1b6c3ae8731125e24a2536d55d14da2fa29cfc65f08864a6609381f69b6b164c4364985994a521c94c95af295e26141858db51aa60a64a8f8be8930b521c94c95af295e3294ac9955d1b6a38e49cf833702121de44c28fab0ae65412ac9cbe914ee564c66854af858652bcadcc06500d20c3aaafcca51a194a66a43842f08ee11ccad79299194a2fa453b8cd12abe2e0aad7cca5261a3432abac18127c1521e65290da86db10d41b682eca1b7521c5f48323190132962298ca507fe436c23f51a58e6e0ada86dc3ff08a610bc21893bd090d329660895af194a11bc16195590eda1dfc3a993b710820fcc6d790d72b4e0d2486d91ad234a46a286dd5af194a11bc16195590ea636bc86d93b710820fcc200831123d656e403794912ae95566229940305da19141bb883c994b3044aac8ca4ab4f114c1b295a6aab355646c055c1824e50caaacd5af086211f4aac8779194956fe25a9181008e0baaaacc4532ab220daad7d1032b5d) (q (ReplayFast.packedGroup 6 0x392414590029c9b3934803827b05262612803d01f04fa39a2726d011200e0a1c7265701adfe3a540818e3aadff041c0848e0aadfb10d42158386adf71f0c27956f9868e04d408d56f782fe188c2fb56f580da01bcad656f186622c9a5d2cba52de15bce22a81e92a0743dca81843a9f430bfc17c8fa0ade35bc4191831d17515bc660b832d17715bbe30a860f14515bb6036806503b15baeb758327066e2ca2b75cb5306462cbab74c331064e2cf2b73c60f14795b9633e84652dc71a64449821296832cbc1968b40adc30a1489756d98c2a5b62b6fd4e504255b7623594a0adb72cbc1ed8b70adb3183c53a54478cfa1194a234ba586620c9c19b8ba4905318544144a47864e0cc452345d58cf21752a49c01529255b5e0ce8e38842b1a040b88214adab1b5436287f4ada711945d053fd9c0a4ff49098542ada311b424256cf8cda462441c54438fce510ab45c7e32d155b360c0826707855b2e21d83a1061d56ae0b395aaad93050c10451dd8cde4772432c02d10c9227e041889f234d5b1e3378206ad8b01b40cb55e1803a003caf056c3ad6e47021e6c3cd17b62f3c1e58be8aad708f4ab556c1817e04fc10056bf8762102ab5ac3b72d695656032959501d9570e00695c2ad7b003400580ecad775854abd56b9807e024ab5bc01d002e03aa3edd0e50fb6194ab5ac1172d671f741a7439b88d20e6ab58c66d107507ee22381faad53507409996a928c507ee32f81faad5719b42dd55538ce604fcb55430782ee0c1aa8ec6892a3953f622c94fc873305941cc435b9a8e0d6c19d8c109bd719bc22c80bf1bd52c5e0928b16a45b1a24916435b84ee554c1ad56af887e0d72b56c11d04620d62b55c0c104055aa6a3b950ead4f445ca3b8df1101e51bab52c047101d5a8e3fb8826aa331924a8c5699825650cab39c40527ed59762348ceaabeb1dec9a752358d9248d21add65d1a1a0d6c9f58e0108ba19d411a96570eda592cb3986f503d211bc16190f72bea10ec3ec8d5f0dae0824131853722260c3c38b9698ad1704741ae5657acae31a2b42c8b306b95a0e006801d02b159761ad964f1a19596ea0e947702b1593e22e92f0ac93113cb254d6988b635a2b0bc2a105d522c611e88b0a49b4934a2750a78c52429aafad6832ba7116c21d4d7f84be0ff46bf55438cd612a42a355158df61fd2160c0a90581510e22396172c41464600f801901d544764008605104d42f600e801701dd18d63069514884b049422381e1117a0d6431a84249c8f44748b848bd888e049445e917093fb010c0a948b181860baa1adce47046a59245918ccb088e22c4686845b2cba27f467583432322359c692878306b6439cb0f49fd916208d46658e472c923044b2e8d0d1646111c4fe8a0128862e8423290bca8870b0c427847308b607ac21d834b2a1e08f495e82eb2d161db4b42519188b608d4665888d116a0d6c3bc9552a17b550c23d48b1ac92391c608823519962c8c22390bd232222c46928d672ba622223efc7df0b120d3a1adc447257a08c41ac835b025e1f8cafa8d3c91632c8c226919119d608d4665965b0686111c3c190f1257a1f8c118835b2ba622c285ed6491c8e3044226846f046a332c5918447058607ac85e94110876596c54e8341024a593c69286610166359c447888d11d222d41ac8231257a1d4ca21564f888e1e0c87882f10fc602a4b2756a188b61e0cb0990f0ad3f1de4b098836ac875a7cb218cb6ad3f0f8c1e88cd0ad3b0d341df569b86860d6ab4cc2eb2baa0ae2b4bc25f2d2b11cc88956939d1e041c7d5568dad1a041c0848e0ead23165c920568f9e2203f473a568d9d6a040c73a568588ee097cb42911300761e5438b82b8ad1711dc6ec81eb05864af421d834d27bd5a16161968508ee0b0c12f884f0696444cadd950ead133b9cb43c0fd1c895a1623b81eb08755a0e36a8023069d5a0600e800f019159f600e80c8a3231134b2a50bd889a07ac23782c3087643dc12f964b07f2213c85e834b2226210407380e90e3e56ec8c88025047a4af2b3ac3cf06b15926608967d194e2c8c11a8ccb088e391c22d96751a4a359c44688b50652351c3bc8841281e20dcb25866d0fc633acb2d8d3d06865922b3fc46d27b959f665383271a192c5e0958b16acf744b4b3b567987c255748b8567789fa15842ac5645ac8a329ab3ace47089a35a44209673994e0ca46a35617825e585ab38c157024e3c9ab37c03b019144062389100acdb0d2c1e0566b88e259a622684849c8f391c6344851891a2142b33c46119d559960b381ba9c8f391c1988d0cacc7124c24b95f9230d59862bc8e94acbf15cc39f87d2ac630adcb1882bcacbb0f8c686565981ba4722723d6591c8d596e1e88ceaacb32104b2bc3351a8d595623793dcaca719849c44e47a74a391ab28d11d03e5593eb0b81f2ac9b114441c564b88da0fe42405649825e0d72b23c7e706b95916ac08d46ac471f8cb11564387ae32ba72ac4751ca9391e7238c68ac831f54a33880aac7f11c46c0563d8cda1fd2212c8b5084958ee228847127b958e612f90fc90a3018c428912eac6f58dc427439988d222ec8608399041a0944069830eac6f10d46f354ffa9fe2232b1ac3e308f546d602191b4860f0d2c6f342cf860e0b3ab19c3f9090d42f612f8471217958c601f942eac4b1be4b12562f84ce) (ReplayFast.packedGroup 6 0x25bc09795b2aff705940b58976aff314d488b56ab89261264b5557038cfa11a4b8157abaf561a6a95ad2b5233d51b6332946cafef15dc36886cb0f2a125400d849709320084bfa86531fa63ff4343855501da3b9abfac49709321a8c3548652afe7049c79657f1868a114c9ed52918b2621da6dfd2911b7e1a9c7f057ef88ee087abf5c69b0d3219dc33e86790cf6125424c897513c61854bf557ed81a64722bf5d6f712a51a9e35386a121c95fa644688f90b3d3f0622584848a27144c7e057e78cf619e44f149f18c1227c24e9c5650ad6274a4ecc9d913a615a44f349d98aba158c4ec52918d563744352c69f0d4a43926bbcd7701dd240636f8900913f1b9444f43a7874e4a42bf2c6bf0d8e1e125e6c12b024a2b0255ccbcd1572049c51a57e180a65f82966c79b11b64b3412d57e38dc21cc2bf0c02b03520a4c04155a9ab5246b2befc1c72af55f76227939aafb738f407e8edcafb3525c6ac8208a75f1fcc9d7549f8dc6527a7a6d7d91e9a17347e857d98b9617247ac57d18dca5f42bebc45108fd5f56148828d1f5d5f4e1469044af1b199cbc657d185b20a348d35485809a381ca424d9180ce3642be7c28b00aa07fabe5c05d0a9a4a8aa4fc033293d4d062be9341286524064938925125644ac46d83c50e1200b492997cb296a47f4251857d0cfe13f432e8900af9b015c01481af01054d5e024935690a3089c428475f8e861e8c3af57cb80a606a49b2492d925a1d6abe4c37d0a6d5f1e36f9252af8b471c96ac5c725a95f0e03880eeaf8354ccb8057bf8f624a2a930d261238d17be2f79252af7b1c2c02a892512561e6c46d83c5248e12f40b59364af771afc40457b985f636128c0c57123011e7638a827903ca1e746d4578d88a25e32bdbc28500c607fabdac2d9234d5ece02d828505f207fa13ac3ad04e95ec62278200af5f0dac9c357ad8a1e1b8c25d800109454ac633592b10b8507fe38581fe9f0b38d414b828b1f090ece21a83b2af57148cb0f57a9824e53fc68c57a781ba1594b7257a587ae587abd1c68708e2087ab08c02d0dc6129244fc2d9051e227a498c3772c2116662cc8bcc914f229c19f44a7894e24c28e3c715238d5e861588c709273145c0198938af3f3e1c7cb827d1c715e7632686430b755e6e34293b4894f235c253427180d209c2b00c0172c015e660fa979791e61a52bcac451106d5e4e30a869aaf23195c33c9433250a1a52a8ec4712a395e3e0b2846920215e364218838af1719a4104578988a2210c24253af868a0fdc9d75787889a4c0abc2c47b0a461a6abc1c451108224cabc0c4792eff1a3442353538ed64d4abbec77d0fde20f2bbdc43f2c694ea607293a8aef31a34bbbc8471ad15dd633c86090d2d56ce22381f69a171a0468554358cc256ca0a4c14928694d76337935ca73b0ff49ce439f80ae0e7a8d9c2852365481e0f49206842b11a410a430787fa0c1aadbc44f2b6d531637794c4a8f3111ca3c4fb580ea3ed2bb9c43903be1d4c21682f082db018c0b6543b8d7e50eaa02c66728094b5603692d4a6bf00e49af4d7babba35ea9dec453277921ee245887aaecb110cbb2577188c6118463c576f803a0552bb6c44903f15dae4459732aed319f459d5767884e0f02bb2d55d03f14cd609a9334aec719f433c8b9eaec31bec25a56dd81b65b72bafc4651b115d76039907a928311944a0553d81b654f2badc0150016031ab81d7030d315d6633e88891116430448b821302021a62b82d7051c26040c73d57578cea50741be9750a92f14eca4b5153a2a617d2b88d7111c26042476d57558cb2195c5f857538992170aba8c45710795d3e18e8c46ae9b0c9cba5c33118415d265d4945915795d1e00e800f01955d166df81091aa55d0e28b8e94ae8304540aa4e5784f20a3c72b573184525cc2a9bc45305da54dc178573f8cea20f2b9ec0a108754ee622a93b8a5a7161496951d5869247529a4c1eb269137d62248df4ae771de4afb573989321b54365880b0be95cdea9790acae6b126436a86cb101617fab99c44303f15cc611682ecade3196432b8cf0990f196432b8c8696832d0419b96f0ae5f1d4c0ef572da4d6446c8cf53358b124cd2b95c67529915ca637786f30701541622b9504ae4f2c0c0598cf4ae4b2c6c3088a1cae47516462357218cb6196432b8b06973718243078b9aae3f196c32b8ac086db114c1b6571d8c12183c69d571b88ae1d6441e57198ce214faac6c34706925632802c4552a7e0e0c1c082292a5d39668028e5904f2392a802c28f05064012b8bc6730a7d429e2018149214d2a8e0598aa2ae2b19f442e820e93130cc41938988a64b4c9448a52d3868e4b4a169c6f905a54cd61a39334a88b19f4a22820eae27582c064571181fa040471d51d58fda4752075c00d001603aaa52c45329495c3e47b859cae1b3f547ce8fe31dba46cc7df570b911637daa4bc6f7292d5c262178427070d5c1e01e8386adb75b6c1f683d716595c1607e80f91c155486213837e81ef5484b8280f71d29393630a8e4c81ef03dc71d570581f603fc705570391260842a90cedb1cf6041470953efa26e0ae2808c67d288a0842803c0b501622aaa801c4652a413936304860f15210dc61b893ee930b30c4a2c8af0853f28dc1eb8a3885133934144900304fe0a5c4c242899c9a0a7c1448984a007))) (q (ReplayFast.packedGroup 6 0x60ee07a86151401523630a869693a7113c98140cf8026008406586d10d8a033c3c289d313ba124cba140cfb0762104c17801313a61b1439f824b1f16004c01080cf291a3ad249cc6e31271274e07a89d3140160ee3db95bb90821f428a8c55513d903d6421866722a21a14add985d0046415c00d819f0d961b5440493a501e956ee219978d08a211b424183f30c4a5b528a8c6b31c061d4c219869f03be4392818c7b7092a3f1c76c8f838a9e3f3a78ed83b13ed2d562a6854b1dc5268e2aa897501b6268a07ac01b0d96454401080f50f6e125485290771f063c745aa90309caf395c7c552ff88ea087a3dbc7b714024bfc33495bb00424f1c22e946d907e24cc6f852ff8f6e280497f95bb0aea51b43bd8493092e1994afc8540b077049c4ae57fd81da466293dd27b21bd5ede3158432a5ff1edc500843325fe36fab8bc9dd016625ba97fc9dd0ac227b2832c44d30b525961fd91028f6f56ec3db89cf108241923dbd5bb12ca1edc4ee90650f7a1ee432c8787092a124c27784f30c024bfc34d8915124244b44678327066e0cc44d58987133e024416189ed12ba19ec27e85592f4e034c4c0884f08ee26ec18783d52c3e0a8c21e82eca5ff1edc4e950658f6e2774832855d13d941967f0896592ca3ae633d89ec92cb56ec3db9065139e3ae43e087bb12ca4bfc48b89211116233cb8b97b708ca118c2308981135626ec0f5830aaf6f273c9f5896f088607e423d80a907da55344c3571793ba267c6fb93eb12dd4bfe2ad8698a0cb3ae42259064a11b112c97f4eb9ab761edc3e087bb13ba1b14009802127d65ac4067896f049e267c05b8eb905b23a9a4b2d3eb12c94196add87c10da21b2c9cd879ea0bb406c142900aa0535ce4a3c4e7593da25bc4ae89b30cf660ea4f1c6111ad9277ebfe89f68f6f277c28495bb0f421b443658495092e124cc3287b70ce6619cb8b85410f724174832908d0e121b7c4f18f8b18e209dc9a3802d1cea0a8c3cf902905ee5edac33c5732b756196add8d4b0f82598ac24c44d22011c1e16c870693c71b7c01c8291268d277e2b289ec938314442878e9a92a7278c4ef895312ea27041f781673091618e202937cb0c3093c15c585fb0be077aa4cc6cb0d8a125400d801309265262c2fc7b11b8d5d0e7de97431fb161764dd880113f552663a09498b0b746bc1399102b0b327744b789f712ba615e0939434b0ab112416d81f8b0a7183c34d4d79892a124c6bc526d8eae49b2c28cfc71faa172c7a7584f892e124cafc984d8ce215026bccd7909e1612e91c91c69af31b2c3628495092635e42774f23835e3c8a861d75f21865252c24c4432f51279e2b789e6a10715e48415847868a575a4b4c65b0cae25a23dbc49709261efc3db9716a53334640939298b08b23a448d58398c1660e4baf584393c6059c4a95841a83a16d47f653e78fce4f9c23d45238a4611eab85d70b122d5ac622d88370ef25ac4b6a56639ad2598ac1fc45b1075255630a860f12a95f4e14897d2b07b1ddc9f5583b8d2a23cca3c583991261a52c1bc1e90ce64392c1ac66b0b8560ce09281ba92cb196c32c8964b063224cbc949598c2a18244ac582f90824fac3bc97830cea1174c135735892a1a240bf946b2e6960b632f90e18fce4382c15c67508ba4fac4999828906f116c3bc8836a757116c9d54d4b8ce2352ac14c7791be1609e0108df0b04b588447d85a0a7c7157c9f158238cda6086420981f8ef2503ac0ec7792579606e237981987f25f5ac0bc841232d60561ff8486a5ff0fcc97f581390023da2bcfc44b2f3d603e22b8382b00b124c24c87f30cda170a804c84706b50e6e1a183d110020e6a727d0090506393abfdc401090d5bde34496f6afef124c24c97f58cda16f2bdac1e90cea4392bcfc34507e60e0abccc34507e611b41de573991e61a6aac5c0d3041d538eb3b912d111152f6ac5979e93cf15944f3542bac3e26ea6b6c1272f31352e24b8493285526de0728f1a886710cc2bb883f0d6925ee158824c886726dc82b843309d615c46b68d4b12f5415e33384970932415a4bdc9e700360084076897712f535b64db85710cce1b44365801b0026125c24c80211ada475c0658653067a0ca43ca8687139e26ac07691ea9adb006ca5e911903d207ac4f689dd130235b44b754bd8cce006c24b84990042194c88b89ed13ba1a1c4b780ed297a26026a5c01b00265fd48eb8d4a9de71b2c3628740936f1ad442189b714113bbe77985550a963bba779d0270a9a3bcaa5ec0b329c535e60488740929f1a142fa443389261254277894f092e1264333843313ce35e44bd905783d660126bcc01b0042082c06e80ed1af25fda4dbc33d139d10ce249849509de199c27a8433136e5fdc0f590571af203744c049b7867a27024a7c495092615dc2774433929e121c4a794bd136e11fc21997f4936f10b4bfa497781ba3b9a4a7c4950046006c009849309ea5ed404983f9129e5f7c3429738929f006c01097a3301e03b4406894f12b226dc4bb89e32ff6037476058119e9a3d424a7c9bb10023d640b58171129d5ed620081cb2f6a5b54bc6580f892a1264c06c6850bed4dde2389376b0171e5418951af88de46bac04d78722a15ed6249849925ad1b9637297b4b00f0b646d458058d0e194ac01c47728bd600631f90acafff4a142cf57fd9366) (q (ReplayFast.packedGroup 6 0x4c97b4c098026544a600c0131bdd2f360098d7a96ab004c6ed48578026215a55cc013296528260098de09403004c9ef49fb80264a824fbc01328e9051e00981468fcb004c3f249f1802651323b9c0130ee51d66009875893db004c8a149e780264ae24efc013239d2776009918882bb004c0ae46d780261b5a012c0130049273e4e78f150a9a41aa4e7c54b0a9e3c1a4dec049264525ee01f897a91ab23549bd41c58b62071478c49bb8056014c04149b38222070401e8d5a935b010c9af49ab8e3a0aacabb43018cf637ca02dc30100b607fa4cfd14d07ea482a4c6c7092fc5261e3d886e300720b64a4549819a62328c3c48d4492eb1c64404496f8aca42c24b4c4650886196cbac81f892bb0f848614959824e07d24a9c01305e20bb404d91448f6f004c23982c3068a0c2ca9d81ef2ee6582c01296f52c5d1b5621a842b06fd1b2e7a48e3903463c9a353c6a714720f8c51a46a787d20fbc5e446a5979a2ae2313c6270d4a300c3058c008d4b18443038c088c4f28f45208603147d126600986f92965125e009885729b5124e00791be886710cc71f82831f3d10ce14e82851c6d033e0a093da80430fdc99e401b8ba63f22009c975003626040108a01002627dc32b97a713d9004e4ba801b130211940108a010026124c24c866d26ba18a42de896f023a196cbac90aa8037004c067801b1402189c219401b92ea1a9c352865b019e454448b888b2156047400997f70c3a27ec35386a50cb61a3400d84968d4f25bc00dc01b019d1a9606781eb0c1219b4872868913f5125e4b78a01092e23cc6eb449792de28044ba844303f2519424b4495919e073622197a4819f033c0108a0112d2004cb9a89750d961b544f8880922a2245c490888b119e25bc4ef84432f4a26ec07ac47502fa0fdc9a840cf819e004c0108a012e6a125407a89f11f9103d6009973513f6008450080cf13ee004cb9a97e70f6e195c301857d1fce37146e092fd0aa227b2067c013283a073422e8675285a008424a84932daa380441e80f50f8e5bea010d7b70025006e9f480138026280400d81e908661a9430f90570d4e256200dc013140210cc6df8013140210cc30080cf003600842ad86250c3e415c07689528027613c06789cf002625bc22e97b50cee263449088cf12ba0cf4504495d8f6e25741f78327066e0cc44d58987133e5a5cc0e942b047610fc4d9498d8d2e1a6c32c855b13ce352c4ee49559fb640c47e34951a1825d7a009c1f112aa004c4a88b548047465cb9d88468027180401180132fee5aac3f9815292a32554067865b122e222ca208d6d131a2544a3c89ad300a57dc08e8783286a26f26b6c65b122e222ca2081f10d1a110c0fc8497892e033cb8b9777133d125e05481f1092e124c8c3971696ab196c8a849559e3a25d44aa865b303642aa4ecc56f0d35268e96f891692cf10fc1f0847a92a72d544a9896692eb033c4e74865852621924acc0230036065c7f08f5b3076610c4ba40f5908e033e4ac80cf01ea28046b68d792d6242dc4ec89a3217657e42bc8fde9af335b44ac80cf01ea280436586d5134611c485b89d90af25ed434488091fbe6174c0c9498934735b43db80cf0042006c07691eb01ea28044ac89e7092a42dc2bc8edb1fb6268c7e34d6dafd627b407a8a011af203d45008eb912b2279c067849709261a6448b888b11ce25744b786151cea609c3c186710a8e57dc0548d6d13ed609ec2c89dd2e2e57dc3a987fa92c311b44b0580987e6422abfcc61520515fae06787b72fd65ac4ac450bb8fee37f485d985cafd726ac4ac832914115ac6067844d0f6e1b2cb58846f058650444b294f4ad63033c365801b301157e636586d51bfa2022ac4c46f222525660678013305e1de4bc188412f2a5ac422691df06ee121a067c95901ea280432d80cf122e222ca20899e819f03d450080cf0ab65faaa58c88b122e5e4a4acc95912dd3bce2248d1892c30fcc9a84959889e19d4c13844f0cea52c441e8ef32daa42e433a94b1089e20f4bda80f51de62584afc958912b152c6bfc80ce9de73bcc337844f304d3bce06785730036258400998670126113c33790ad019e448c29a8ef3107a16cca585869aaca09f414b902cb0cf113c33790ad019e448c29a81e921ca20f42d9896101ea2564c32c46d3031613e30a895cacc73f9c7e48edd1b363e724acca010d961b5440596630d122564c2e8feaacc71254011801b032a17ec34555f9940225544fb865712ba2604bc789baab13113c34485b5215945eeac48916a03f45ec146829104f2407a4f8c60f13e142ee1fd817d07852586c27896f217657e4420966330ca2584750586581623a82c2dc0ed0625613e704844f019e004c01091170cea50b406585352daa20f2c1bc60928b142ee4cf8335141135e632d896e9aef1144a0846d18cfa5162362c1d1038e17ea067d0bb019e03d436886cb0d8a125436a84930042616cc278673089e60dc8568d790c4607140e684f30e8250446bb92c10d1542ee85d8a0930b75e0c06750318aaa3b6a5aac7b716aa40c2c1dc7b7092a3f4c2a58ffca17725743d080f51402279c85d581b9116245c8a8ceb90d2d42ee06787a10f6e1b4436586c5092a1b54010983b309e52647ea8fc71fb642ec6bb91511db542ee36580230daa11bcc0d90bb1016596c7ef861b30b9) (ReplayFast.packedGroup 6 0x39ee30e90c69b2319b48724d8388d2521a4aec43f12b9256632f8958981304bcc164bf383d655b23afc6db0ebd0ece21783b297df01548c34be7807a36425e5c61921612eceb6790c896ab1134b0c4ac388da602255fc457275d28ee338977c940b10c460449e98a5e415a4bdc6f312f5272e3b7936082db09e40b649c5a5922d524dfc4732d95269e2289404934311548024437886e56324cac3dd272918d61ee863492fb11b46c047978cae301c4be879717fe03742b28581132a25f4008862f0caa18cc30a979324de24542358469218244b45e28bdf041e15642ab815f0f0e12dc9a984a90c3616ec2fd880713b91e5e606879717fd1f861a687e093371eac5ee49958cb22fda4bec65b0cb225f44ca899b157e2fcc51d921b1c121fcc5f08bcb08ca0f8c21f847b11924304a278bee9337266c4ca801113e226544cd978312fa196c51f8ac317ce25ac1988bae933726544be865b133628fc5618c0b1c120cf45f3499b8cb62b244ca868d1336265c52291dd1c1214ec116499b828629124cac657180d264e9b582ee92fb196c32c897d157e28ecbaa8e0917c21194304926f17dd25f632b897d180d262622e948327d525f6522897d2f0618245f6846524de2ffa4bec65b12fa3824564497d8cb6257c4b58ac7067a2af24b5c14329f9258e2b2856f17f9257e4af8beb06622eca4afc33d066a2ea23cbc56501ba4c949d146d38b0a16f2366c2c32be9148e291869685f73bd478d82f9205d0bce7d082fa845f09e4148902c845b211c9f54011802208bc4e5401987960d0cb574011867a2814198801108ba266c3bc9730802308bc00882290032007c4b1822f12d627141988994803f116cc0e4019b03608bc1168019003e037c4c489a0803f26fc1988992803308b400c801f05e6257c0778e7a85e708b400c8229003e1ddc0778ee11da239ec16e899a845b08b4114845b0ef20bca117c01f0d9a1b4c6c1822e8da72104bc184510cea607c6f846cd8d9a08bc237971a8d9b3e7c4be8f9f134e1b4c3668797232208ac06d82fb9da60bec771496b933625aca2a89e8a1ef111c6b34963803e199cbfe845d12c64f1ca36496392c60cf4502498f86f2102a4b1d7fd2d9e11744c78963139611bc5028329134d263e88b97fc92bf263c4af498b88ae4d22008c011003e609487b898ab04f11cc1e357fdb04e606c41f86670032007c2bb86b30d0e5ff2c13d81b304b08b411498251316116c1755825845a08a422882eb045d3e7e0f58f9eb037004400f80c721ef43dc0644963907e258ac0cc66723b5263e058898eb00b15f48e7560b87ea582abfbc687043d0e461c890009f23187c35a42db9f223a6c16d82d91d150b5e16b9240afd719f48c657e78c1a2004413548782e2521abdbc60f21755ed630696faaeb302c40f957378c2242ea4e3c4f1056613ba4cbc6750405262e4cb89c7066a262a117c22f08de266c18e89a6a8b719f4a9e4ef585fe0bec77a4e5d8ae6516a117c22d045e114472e57358d2e23ccbb6572f89be13a42e04e5dae5e10ea727ce5d1c9d5cbe0088019003e07a406394daae3708b4117844d2e625cbc21d50f78f06116cb984f9f88e2114487b4e5d851e09e472e4d83889a00441168229003e360cb984f859f0a38d47cf827d1f1d5c5e2e48fd2932f0cc419e8996adf71a040b392f6ade7078c34196f292c7004400f93c71266032a4afc95f016a258a9ebc5710d5937963338de50aea1ddc9eb56f389fa4d6ab3cc4472cf15b562b886b4ad9f07a4116822f08ba10eab58c67d0d0634d2b55c1671d813e4616d82d71f215aa62af93b0a18f1fcc863562f8e3649dab05c25f211557e62b7856518ad4da605a80b315a52a362b7856515192a1634695f926d22a12afcc5630ad229f2aeec31515720c3aae5c56f0aca2e5aab8c3152bba35e2a9fc7b9179954be00a800b019154762389788a1a305c41e8880108d24342a43c605290d5396a728210a7c30d149f05513854655daa87c34507ee0e0aa84c66101665d929a7c783269d540e7db8fad10323ebaa80c47723c9538ea718d66a6a70b2c9a954f182ce182c80854c38af6170a9bdc47726f552ce27e856110e623a442d810b0a36155c03d849b096e13d2a52c60b0d2d46fe2278669072a46fc85654998cf242eaa45c11d28eb1f9c2d0544d8c16375aa15c0a921d546febd191451c2d3626a1991bf1b114f7e301857d0d2a4f6e94285a089330b0c18790f509320baa9d4c61307de5ea29c1d0c121511466c228518a6f71a1c8f28013043d4bde23292dfaa12084295cc45710714a869d4918aa53b110c1f7955d1a31473e32f812f304939de0b38e76a37f23e444b425b805609f402a94f104b50b9e17082e70875462604680870049461e1419230a2a301bc9c151458136010c00951438442109c10350e58fe655c2864c6670d0e1174856839528ee479410f809b0025369e1618da7222526ee0d189baa1871d1439086d681ff3f7c77280ff1c8542ee32b8696a1631a1494e46fb808e525c25a86fb1079415e3a3809f0a0d004e00990c8a063004ca8e500580265cda78ec01320093c6600994a49e2b004cb8d4eb9802654fa73ac0132a0538de00996f29bdf004cb674de1802654ba6edc0132b9505ee009817a9b7f004cb544d7b8026530a6bcc0132a1d35b600995009a97))))) (q (q (q (ReplayFast.packedGroup 6 0x3f7a25cc0611c8605b479981af03463edc8be8f5880c3018474f81070a2901860158fc31b9a4ccc7c986eb00d2527438e957708e60e2c0b68f33007612e49538303179a13640498fd109da05dc7f58f5900c2152225ccee509721b9426c8fd08dcb3d6402c802b1f8637349998f930dd61c74abb838b02da3ccc25b85490bfb13b47f545499e9a21ea25ccdcd26663e4c0b68f3322fa3edc0158fc309da3fac146932a82db05b425c8e4309da13647f58be71e9912e644e816d0e3a00ac7e18dcd09d6390c01684e709a23fac7e88f4d00ae45f40398fb7137a0a640da8f930bfa020c7ff88630dde459c372874082db05b49ac8f93097215242758e428a9300ac7e1803922fa3d64029854911b2219c2738feb03560a3c04146e580563f0c3e28ff9051e601a2a4c5490f9240022a4c02b1f86139ca628feb24963ffa25cc16d113a390c034803d0396024a0b6c16d1c86247c0b68e4300ae3edc0158fc31b9a0a6425c806f254e26f47fd8f930e1a12f408188dd1d3e44ac8b389ac89733b940b680fd1c8505b65f38069293a1c74abb84731b9a4ccc7c9803d1f6e08ac0158fc307820d2c01284eb1fbe0404772809b1d3e0a34a6c402b8056261c7fa403185624542015c5491f2600ac72184df1fbe138c7f584b91fa21c24018816d124a236c98297cb1eb23b940318fa30456451490d8e9e82db15247c9802b02da390a2a4c02b1c8600c42a48fff0b723564a38837d26d642dc04881568a9300ac72184e3131912e601584cd1c8500ae01891871fea00ac7c984b91eb208a407e8ee5228a3a7c26e81051fbd12e601891871fea13847f5802b1f264d647db81b500f6057c0ed88d71fa217ec7a688531f460a9414c8a3e81ff208c7ff402ba30e3fd42a4828f230e3fd42708feb00ae12dc01580631f4603fc7ac8f4d0356020c431886122ce236c98284b90e1a3fec3728ee50a9a3772372c30d24a21b947fc40ff80c63e8c01891871fea01ec26e8fdf01fe08ac8a28e0ca30f00c48c38d591ffe227426d898ca30f2274298850ca2a3018c7c9502f81fa3b927cfcf59228a3b924ddc2a126ad263640f8fea806b018c7d14031806a138c018490d81de085cb9e48df9fd624348c34031930e3fd401a8feb00623e4c46f890d89121e3a46fcf9f1fe91e3e40f8ffe806b390c44e89871fea00d47d18055053a3ccc46f8ff90f624a2c3c7892a91bf261c7fa84db1fd6017640f805c8f1f0f1426d927f1fd501769af9000806b261c7fa80311f26227402684db1fd6207c4128fff1f6e0a84817403180ba3b944c38ff51e6600d414888df13763fe43c7892722ce00c44868e9f05a2011c29d880e8f1f390c0318fa31fea0a443c78fd1131a040c3d58e9f1ff6026c8a8478f80c63e8c7fa82910f1e1ca418687450f3d26ee72180631f463fd4148803504621ec437288a322ce0f1449397e313761c147ac8ffb254e529c98348df9fea237c8b3892702db0a4437084df1fbe48fc0b648df852200c448686e51d3e0b447fc853b244901764c38ff500ba3e4c370829101fa390c26684df1fa23f7cbe59233247d1e3e7fd87050f565f8a02ec6ff009a261c7fa8dcd01fa390c8d382a300d252149908fd10e4601747fd8555254603e446f8e9f126a31c43c78ff8a34f03f472189871fea3e8c70d88ab11c213347e897cb09be3f7a7cfd1871fd5261e4c38ddd89ba3f7a4c3c4e5218d05b62668fd080c705b472180631fa2261c2668fc2930f37744c38fde9bbb3774772816d1c86018c7e8827909b253647fa8e9f0e161ed49874ddd82da390c0318fd1130e3f7c8d984d91fe9261e0b68e4300c6134c7e8416d82da3fd4031891f9fa2134444e416d923e3f0c375805500c63f44385898702da43640848ff905ee3fec6ee8fde923f018c7e888d7898e22760848fde8a93132c7e8416d84f21c2c2a4879b2729018e0b680631c864c9428ac4eb1fbd018e0848fdf00c614360818e9e80c700ac0b6827909ba3f0c3758063113a234c07e91a722723b9416885092321018e38a80630f3648c412c8ffb05ee537a0b6cff50a1a390c084810302da3f7a286cff50dc2522438a82791b96373c9928fdf123e00c47cf889d11461e6c46d88d71c3642748e384df0cfe3f0ca6b8d550a2a1434b54857d1185247e7fa816d9d3e1b8438a806304f2372c6e793611c8600ac9ca879b123e152477282f7013603bc0368f59259a05b4041539580561b8444e8925234e0cd439853618dc21c5413c932f113a234c49287310f623fe480084df1f8600e46aa82390fce4d7e4168ffea65f1e6c9858e1b1dc94c9638a827924763b949928ff50dc248fc90d892526163a7a992c27924763b949978e9f00764c2c44e88d326be4c92997c27929b24c962728fc2a4371ed47cf5191901e51dc066492d90423eda3c5c50f0e861ea438286df0a961e2cbd6892d11b91e2e2a587430f16234a8c3c8251f6d43960d881ab1e6645147ac50c989da431e0848e428ec31924323918f0ec22512792c5711e4942c622e973ea0af0fec406502f86ee4cfa2f7c02d0bdd40162d894969f43003c005819a9f3f0a449974f3d97a22b246088c0d148a3bd6a3c88f32899279e0bb89e69dc35f4c7c54ed387c6148a768c4431192232c860888b2152069c0fb4e679e7a068c7334e5d8cd639726f2c83f1bc9) (q (ReplayFast.packedGroup 6 0x14c186879880a700cc8178e4280a301447f580e100623fd40158fc30066390c36f805280ab01447f580e100623fd40158fc30066390c36f87b100a71cc43848fd1099e2272028c0e100623fd40158fc324aa3fec01b8fa30066390c02a8ff9104a3edc02e805100a63b947ac83ad260d01760188ff5103e3ffc4128fb7006e3e8c0198e4301c200ac7e192291e6601747c986fd1375017601682d9113e184c9204055806200ac019860109f213d43dd94b6806f00ac7e180331c8603840188ff50dbe1c2c02a90d91ff600dc7e8805d24d65efc3d094b71ff101760198e4300563f0c0188ff502123f7c01b8fd1099e3fac0318f9304520154070892512561e6c1e28e1b26ca040c77290e51d3d00de0198e4300623fd4385802b1f8603846e58dcf096e0e7c27a8037124a5ef4480879b11b63d647db8e1b296a072496a8ee4806f018c7c980331c8600c47fa81091fbe5efc7fc810301fa3a7c772804505d214d4407403380623fd40198fa300c63e4c01b8fdf09d2237a01bc0371ff200cc7d180631f2600fc11480311fea1c2c070802b1f861ed4921806123663a7c7e88ee5013614dc174806b244a47e429e89a0806f00c47fa80331f461c2c070802b1f861b7c3d887312f66249c4928ee522560194a4f8e9f2616026c7e884d31fbe4b9c000925b03fd00ce07080311fea00ac7e18dcd00d200cc38187091fa2134c26b8fdf1fd6025401b8ff90a1e1c1c7c982a326421bf43c7403780623fd401987091fa2135c7f5803100ba3fd2019c0311fea00cc3d887b51ff23f7c80084e91fd6207c9af4033806603840158fc300623fd436f8731268e249428488db006e3f7c28792431ff23a7c07f84d71fa25f2c772930f244a0ba47c940ff80563f0c07080311fea00cc36f8731006e3f7c9218e9f124e44ac7f5881f1ffe043c7c9930f02023b9201bc02b1f8600c47fa86df124e44ac252858f124a236c07084e909a63fac7e8881f22d24c147ff8f331eb207044d98111114a3e4a019c0311fea00ac7e18033006e00e474f8f331f260a8c9b58c711ffe3fe407f892c81c305b40708e4282db00c414e8ff481c300c47fa80e102da3fe412c8fa304ee00c47fa8dcd18e21be401f82d31d3e09346ae82e105363edcad383a701f251ec1848ee484b300c41428ff482db09dc0188ff500563f0c14e828505220a6c7218fa31f263edc07f8e9f01f224e477292a71ff503fe2448fff00623fd46e682e504e63fec07f8fd109ae263207fc0311fea03fc7ef84e9131903fe0188ff500561e2c7e140e185223e4a04ac0311fea00ac7e1803b007a00fc74f8f331f26165c16b40838696504a030c0311fea1c2c0158fc30dbe48fc3da892524864cbc74f40358d9e1e12018c0611f46454401a8e430bfa00c47999359010500c601a8e430a2a00c438b8ffb006a390c26c8fd100c23e8c0158fc30a96427446e912b25ca143c2888ff92f423a7a018c0351c8600c426c8fd1007e01847d1802b1f8602549ac84891e663ffc82888d311b6471c98b8f4c812b3edc01a8e4309d63f7c01884d91fa21bcc0308fa30e8240043de8ffb0a960a04bdc40839f6e00c49b580fe806300d4721806100623e8a01ac0611f460a0c0418fb700563f0c0308fa3012a05b479982591f260abc01a805511aa1b8c070425980aa1bac13e88d482db020c7db80611f464d648a840e1a5d23fe201ac0611f460a0c7fd809501063edc0308fa300aa00d47c993591e6649fc430879b17dd02560418fb71fd601847d18095006a3e4c37982af17de3fec8d687bf21923f7a04ac0611f464544454912b01063edc0158fc326b20abc79990511ffe24c4286408380c23e8c02a802b1f8600b46e58dcf050e00d47c98095115222ac89583c511c2497c0418feb034206bc0d48f331eb2044426a93851fa23ffc8e3909d0dce19fc251925309fa19742c8927a812b01847d1828700aa00ac7e1802d012a234c46c88db10ce497c0418feb034206a48178f5909aa5f147e84095806a3e4c0308fa3050e01540158fc3005a02547e884d51fd613449258fdf1ffe043c35c86e304b203847fc410f80563f0c25191690a1e14447998ff92f923a7a04ac0351f2601847d1828700aa00ac7e1802d1b9a244489792471eb20bdc1c5809511c6219c92f97cd01063fac79981a1009204449c28fff0dce494c2c7815906d60dec817806d121a5b0a04ac0611f460a1c923838d225e0bdc48880351f26471c84e80951ff249445f78ffa812b19fc02a802b1f8600b41138dcb1b9e1b8cb0884a30afa197427e8095118a218c481925f0bb1038617b80611f464944acf409589fa19fc7ac822900563f0c2458dcb1b9e15f424e865d118a240c2ec91691e66043c0248849012a03840098ee4821f15fc087863c806b00d4030c16d1e6601841528f930556390c1548fb70456040c74f835710c6459c149854886af03f4bf08f9e852700ac7e18061054a3e4c1558e4302063a7c01682a91f6e09dcbe88da91ff20b4429a9191205d05b60158fc300c20aac72182a91f6e0a947c982770526228c1e297cd1fa213442a4406190a63e4c37284b900c2390c0158fc302da3ccc01b828f09a23f4402b889f10ca0d5c7fc8fb71ffe1f14a62485380c2390c6e6810301fa3a7c772804500de4c8a149c2931b291b960308549a18e) (ReplayFast.packedGroup 6 0x123460049a988ee145410d49878b62261cbc18e09283a04746e58679091612444fa86570b3e23dc48b897327e9261e28e89ff139a261c443c88713e9261e9f485b0910f19e424584910cae5edc6e7841f122e205cb8745b192b616c44b6441f8922123c34b841f122a106420b88768b63221c0b3898713ea25fc0b5815f13723e2422e941d0a2201c42d84979867a281c22e877706620c9c4ce89a9018a43d24b8c7e321e1107e248848f0a46107c21092fc920b1a5cc22851a8b63122c2468fbb0b623f2246dc5b91f7d221e6e5896d11b6271424684910cf2175c48189190d361a5c32c89710cf2123424885d71206246434d8905110e2734a0e811d03760f24adb884112e715bc2b289e492e325cc4b897830ade25e24e2cdcb0cf2123424885d71206246434d8905110e0fbc08481bc91b7123424886790bae240c48c89051136078c108842111b619644e289db2f06281c2b797928097117433a86fb132e012c6ac84b50dee42c2139c47104e64b0a4c3c98712d9373e248848d0baa449ca4c425384a60e724c3c48b092219d422e8dcb0cf2195c4c388f7235537362b189ea9b9714744ff4dbf908635a26cad0d512b535ee054851a9af3199c42186b091b7124424688da9acb20fc8cb4d5d828e009425985bc9aab1fcc8784c0182e24c9c8c285d68eb3116485a80b9215a02fc3ac4be78cce20fc3584a3f83d242b4103874d0b4d21e643c817293ef199c01b4987a7ca42b228ec51d0aee281c19e89868a3b14744fb897e940312c4a3949f7b0321804312862b13ee28044ad4a098fce473a500c98713ea122c248865f024e5fa49cf49f78c3e14744fb897e93f710544ca49f792da27e45d98475137223fe406822891b7236c47f85d68a4323a429049f191f634624c6c6870cd21aca4c3c51d139a54744bf45a38c4a1ac228ec5a30ae2156c4fb866703c6122c4fd89cd13b6261c4f584211c0626343a988f113e2239c4b6851d0152448a2d1c9f70b46273442186b493f71234247855b130e27ec4f549f788ca1234247898713d627dc2ad89fb81ba4574a2749f78b4627ac4c38465091a123c35a883f140e0374a27856722b927c6248848f0cc202cc9ad49ed81ba35924eec577006d2716108846513992706bcf89b8937b19949eb49bb8cca452a4dbc443249926ce1c79022935b226ca2749a18a06051a4c6c48d091e03742ab49878d0627aa2d1c62b12b6187c300898d11ee27e43408987120a226cbaf89a109162734bc687e30b463cc408e939712d9268631289f4931b187c4c686830d0227824c6c8ff0c0227e44c3c491091a059c2eb49538d124ed22d2c44b2389168e2d186310b4921ae1f781bb10d6209a49ec93d01be036c5cb493d992a03745ae493985be0dc2496c5150445249e30a8a72923f1f8c415491dabee1fcca7d4911868a4f641c383f526f12436161842906960bb487a8045004924061a2980e9127037410788932745237e47990f691b7123c248886c91af41249688f1291ab10fc09288d3aaba07ca462c4a90c5219ac0a1935d04fa4acc2c28583071a02ec3c5873309f122b63b582a89157117433a96a6914b0f5c1ee83d114c505b6333883c821f043c0b648a3808659f40aa489f8d0e154410f429380720a4a44ec69b0d3219f43078b9c90f71dec88f4867aed6245a432c45d2e55218e2e685c91ec1218681583971ef5214e83585d31ef11f96012815302b202e4b6347db88b2081a3e2c42f21f51ede7b08f690b923d923c7c6f50e8e0aa2008c01122891e2e00891888ee70044861475980224dea383c011237d1b9600887b68daf00444a940138022004a35cc011206118f600889a08bfb004478a459180221f6a2bfc0111bdd154e0088de08aa300446ed417b802205ea2a4c0111b7d14f60088d7a8a2b00446bc45138022555a288c0111801143e00889c48a1b004450044b9802227ea24ec01113ed051e0088146878b00443f2439f802227c21c6c0110ee50dee008875886d700444f643578022282216bc01112390aae00889dc82bb00440ae42a980221b5a012c01100490a96173824a852735543759328851724f441c427d9cba19344a242738c7e087a12cc8ad05060a3c774422b8aee1ad2114c801005507263c489b682db2704748410fae86270428940ffb0d25594805828b203503863c48ffc812b11dcae94063847e4af2030c1ad035238f202ed12922a5014e338883c80a31f443a287d2806f187c90f403384863ae2018d7472cb500ae0198e43113a00dc7d180e10066390c0158fc3005a014407e8ee500de00c47fa89272256467c284916704563734029949f300e3a7c7c9809b23a6011407784771af24764065830308b210ec08b811300ab600410f40538ab600dc7d180331c8600ac7e1802d00a203f4772806f00623fd4493912b233e5f1c49288db04561b7c6e58dcf1ff2014c3dd8ffb0e0a01547e884cf1fd645a479981031d3e474c8a28d6080a73fe42ad80371f4600cc721802b1f8600b402880fd1dca01bc0188ff5124e44ac8cf85092f8e249446d822b0dbe372c6e780531ff61c1402a8fd1099e3fac8b48f33020615e474f809b23a6010c9bd80ee80ab19748fe94b50aa615442be810326b5014e391830d23f5014601b8fa301c200c47fa802b1f8649547fd872300aa3fe43a280510f42))) (q (ReplayFast.packedGroup 6 0x4b24a6095bd181f12e4a9d9570940f0314a1249f9aa760c2c0cd49f592de34c24f7c327194527464e88b1e93d7339c40689e5981e00aa4f0c67b1515276e074851093af113c33791e11bd642b43f28515280246ba4ead12511a2478405d855113512746698945518c9273627d8558938b530440449af8aca26ba4e1c323181927062b7856b1a3d26e633d8d30936b0f54a5149b192d203e408396e4935f15bc697499d933a306c1968bbe933b0c741918bae91731cbca0683e7117125fe23b9501043e05d428a495b8cd20e54856804312af11d444f809b23c92416a0e8011222d221e286890c90f311b41fc937c8bab19d4c10459f8ec6121a290c6830f1203948c5915b2d5114763168fec8a330b0cb4b884f0f0e034cb54448d822e123224ac41107851246a0e8133222e51dc4d480bb02f5123e1f78522891b01cc0cd448b81e23b9a211c4b91b15107e161934e82632114bee400790864eda002d70b1bf5000e6e589d10006175400289cd13ea3ba44d8859f1b96196c24584912f6e241420f8917023a0f241eb88f71372255c2ce4003800607ac6e5866d000e276c24a89f90d12160432985010262180430a895b243a5734b7b8725055504c624a89f90b02000c34484230b3e00144e684431b96196c0f08491091e4bf434b841f026210842468920892b108c2cf8005139a110c6e5865b03c2124424786092eea4bf420f892108420fbc246c3d7119e3e4c4ad40079b96274400289cd0006167c6e5865b091a123c00395f7136237cc1f1895b083e18244fc89eb0aba451c0699460884727446e54003800625fa07dc49512410016002800312fe37f44fc89d50b3e372c32d81e109161244246848f0c12279497e4005800a167c6e5895b01f627d409389d1120903ee001897f1b9603ec344858113a204c6336800312fe07ac2cf8dcb0cb60784248848f0d2e4bf46f98917083226c444581f72bee1fcc08e80070b8614ac4ed40fb8b3e372c32d81e10922123c4ea89f90d2e4bf46f98915122e108420c8423136222ec44581f70fe6265408e89c0800b37746e540039b9619f42cf865b01f6221c00189d70d2e108420c8915122e4044860888b03ee0474002861d12b645c48c681a5136226e420f87f32f3e2732002c59f1b96196c0018dc513ad000e4438003232e19b407d8dcb0cfa167c4d88005023a54d44ed8007281e20ec4e6845b07c626742328df4800f372c3a985210a32281a002c59f232e26c4223866d1b96196c0f0848b0922123c0fb8889111621dc46584211bf2367cb1a85b92c9a2732001c9b508f203ec44389af1b9619f42cf865b0a3a18544238003073e278434c400388ca221c2c780fb0b8e167c6e5865b000e00140018915122e2484860888b119e42a40fb96352f4a21e409849b581f6221c4d78dcb0cfa19b42cf8dcb0cb627344208a07136a1a6448b888b03ee0474a9a8d6713b526d66e68dca935f19b46e5859f088e18544ad8e7b1361221e2ea8dcb0b3e196c4d745d59b9e372a07dc0fb0baa221a4abc7e31201221e6e589ef139a221c4fc45d59b9619f407d859f0cb627bc4eb84212022057c34b891511fa124424689f9138a17543fb89f513723ba44b089b081f7167c6e5865b01f6255c4d7cdbd13ad255e6e586150c12255a07dcdcb0cfa167c32d8f9f1f46270c2218465135e11ecbb288c9119a4304475821301f61a624d7c3d707c626d455f89ae9f473e7c6e5867d0c1227142cf865b13ae108420c97751242233c7c9c9cd137258d47c94f9f9b9619f44fc8609138a3de44dc4f93957e26c27bcc451260527564ea8dca8a43167c6e5865b0916123c3a987790a413d661bb89229e6711442bf4f318e721f4a41ac66d055620d2290c99d016e37dc290888e9e2b0fccaf34ee98b3e12445044ee588ca5d923a3c747107527fe09283e921c5167e28e859f13fd3ae66f787f49d3f02a408e89969b2b11c43448d9526ed022e0458307010a00920a6c1fd029a25cc008851100e2254a4b6c689093a088a2cfc59f12d9390e21f97a49c1b1c646f0cdef0e81167e6f08dcf0b3d030605d80c1004937be37786ed21611466245848f0cb215a428c8dfa8a835e742a04de19bc2167a4bcc979283937869f48ddd8c2a256a6edc04723c5373e30789f493df18244f749d58cf22752462c573118927be30789ee93e7026c0ea9549007600924bcc6890b0204ec0a689732502127401284c112a525ce34485810cde07a410e914324f21272482c48b0922195cbff90ba91b716cc46d459f8a3a27fc4f9865913b625b42cf89f30cb224144bc89cc920b36e44ed897f2f0625cc4f580dd120927ce2cf896d0922123c4f98db912fe078c33e92fd1b7b122c24689e49b731a249bb8471222e50746cac011043d27ce4f989cc980319d42c087f3029e557a4f9c96d13e619d460083ef1b2927ce4f98c0193a2107a4f9c3e31361167e2cf89f8920b241442d891b0d3527862b589da93af124424781e30cfa4bf24eac67b13c1274633d89ea930f16240c48139257d2416246848f0b6319ec2ab459f92da372c2d88987120a507433c848b092204740a189d713aa167c47b891713a21a4a482c6790916123c2b58659120a445a4e8c56513a12416054890493af147460089f30cba275a600c6570cb227524f2cdb91b7a13246e249c58922) (q (ReplayFast.packedGroup 6 0x346a584cd151a5615acc294a3f88621164102868d147e2c24a1e4fff83064efa7e1c17900493cce48c83e70e5e4e3268ec623004a1e2ca1048ef8ad619ec81888ef27e9345e3c48a8e997702e405386430fb5318e6f58972977f01c401249f3930e0504a05862313e52c2685b845903d61de433a9117216242bc17680b90dfa141c9d04a3f83d619d488b93eb1c0227a43bf93a0819f116406749c1935e05d422889c10ef220dc51f8b0921ea5864498801e972711b4b344b09938628fe5c981751382608433689af0ef216ac6b48b0908a2592cb34843105da08ec58f8bbf0ad628fa5dfccd71976302c68b4a3f947e22725c9c175135e59aa4e0c9af02ea4edc5c9868d135e35a44e0857922952e4e4d78175276e05d47e185ab135e05d45c99815177d26be0ba88431a8605d463189af08a250444208ffe935f318c0ba8841108616ac4d795731ffd318e0ba884118c52e4e68e8b1e935f26bc5c98b1e9b9b11ac06d860f294134766a2856f17273324bfc8a98947f245c44590f71991267636a93bb07091cd611d90eb05de20b4a8845ab82ea19d42d587352c0a6084b39899c8e6b1cd40ba85ab1c0219d4a0786f51c124354a33941d08a2448ca4b8a3f26fe506c631846f2822120c3a081cb039e13e251fd3b718c527ae1a689748e6b1cd40ba85ab108211446319411175d00d66af938721621b0c01a473582ea16ac4e981750b5651dca0e81330cea448c42090d503d21144631846f058610ec5e68627a21a4e1a2d5c17508a216ac42096d10cea05d42d598212c0a26742d581752f0619d4c109123108250747009477281e1d94ba388652c0a189c9fb87631286596c7998735101a2e4ca56474dada210322d5d02b02ea114468e85ab090a121c2368763081916ae68e8175216e51dca0e86752246189c0f4845110862efc2379103058627ac85c89bf074e10ec18881132cb61f94adc80710af21a2c3a685ab147e13c268ec175216e189c43c89eb276e37324f5c843138234744f5515b84d20c4a8a9c3a722e612e41885151802e002c0ac514b972603c47884d1daec6347448a90c1173e2a648c68ce8a1cb044cae94fa38a4e15e26a0c2c906d534768728698938334744e08d408a6f50bc29b90b09a0b39346a146278c4e19d40ba9123258611c40f484512f062104c10982b10ca57ec241809d258210ec1d18efc935f26bc6828d4093af39347ea4627a05619d40ba847125861c1c0f490b70af23e8c02a82c32206189c1b389d69f473e8c6a24627a16e19d423892c30e0e07a4316914b1a3a3e8c7ea82c322060cec31395d307fe044cb2d514b9a8226bc54b8fd49a5b097c1fe969c92d312e43e7417592d234b49e38174a28b09a4c135143a8361ad2897c571095218942784d2d9a5a351287dc41b28853fee1fa880c9cbb02d41c44dd982be097c1e34ce788ee2eca246c48d061d25a64b48d429343380485887b9115509f6a918e5d04fa5d6c4d04c419c9a14724b4c96902e927be3078c5a92d331044f787771a12116c85b8ffb21ea25a43ecd0f1003e1bf422d877721ea011416181eb181e11dc99f95d31bb21f6425c89f593960aa24f7c9ef1a1205d487d8d210cb234c44fa97a712422e7c467942d00aa3324673977aa2130334800cc4d1d4127be68490011a12310422d8779221227bc7fd90f512d302a44b449ef8ef2116c0f589ef003e0b0c87a8477008a10ec8ec80c904360ecca4951098ef2116c0f490b11532348469887e30cb225bc1f797a7122e3fec5cf88b3003e0b0c60d84770462332421d843f221125a658f8969173d449e05f8024a1f72c246908b1f2a9e222c48b89f4a1cb19646904d2d867a34221c4c7570a3d00260b98389001134162b38d2c9313211c4c44c419a0a3102871c12b037534168718d05067a3502871d777135e43262bc90c7908e3f82584c65b0cb22c22861c77f0eda0aa285dc3f504760d149a486d527aa55fc1628139004942763f1811d2d5d41463f3812b2d5d40c633d80df205f1e24b54502b98ca0cd46a2500b880a489a800c33118c905d60ba8c649a0f11cc9fd4c419a0e31027ffcd4506763032631cca306523512605c34307a2510a5d7cc63175e0cd46054c6386760cb46314fc3b092270e4e18ca2977f3f0c5df833b19413f0e1948323181505ee7e1857882eb0cc4684405588ee0b0c22c8fd100aa26a428a817b2b62088202ac175026601527fdc9ef1a11341e19883351a0d3106620833d18c53fd622381f89fd723ccaa74fdfaa5e474a39dc62b1375022e39d808b29013f4622c96c09f870b0c3e087c729ea0bb435f824c99231cbc1f3882a972732445ac80df1725313662680b501662b42626cc4d01622c2242ec67d10ba516a68ec56f1a393e8e68980f31f453ede09f80bf2f613e8e4c08fda9f3f0f747b44f9388c233a23acc04904991af633487588007000c35e484d80062132004c0030011215600188549093000c4244a8ba182462c5454ee988de1134161925d220537e6225939a821f043cba14df58d060374a714c0f88ee07ac3bd845305864b2499b94c10186303a6eec4dd0b75373e0d58f5a9b9b2e7c07880f313023b8c648c0db01ba32426e5c1071d0537162778725253536f67e28d9f8d563efa697c77b018a548a68fc77b2a45339e2318ca298370b0c22c847703d6) (ReplayFast.packedGroup 6 0x232446690c111d65edcaa38aae95cb2ab4587867d08ca195c535c60f0a451d763468ae7154e5e9c32c865715ca4e5457447479f62196c3a3896f122e248444588cf2a9e42ac08e875d2bc629aca3c8e432ef60cdc5438cdb08c60cf45fb8c8d273a349a535c1cd28d632b23aecfb10cb61d1c4b7891711165ccc054954f1242233c346875d2c4251e47218a6b0c4605fc16b8d1a8ebb3ec432d874712de245c445973301521cb4168868d0eba188c0bf8cc70c1e0b5c997935d1a390b5e3c186711ad243c442394670bc215cc2a2854305ae51223a3cfb10d1207ac39682d10d1a330c3a38d2b25cf588430797389f631a240f5872d05a21a349d787478b02186c22d866d0ca61d740bf96f7243a1c9428988470ef24d744a9883c8a271d1c289475da6764b9ca3593230f8e1f243e088a508161e847d98faf1f620cdc3a187050eb94ebe9d7938d0e5a2c6c32b896f1242233c721946b15ed4ebe3968aeea7431e1cb3b539f8cb22c149cacd69073e211a9c6c72d162529aea358a6aa70f1184b3c53858cb626c29bdc32716bd4de632d865715f52fe659a97a717f14d9606d8c7ca6c3030c918535f9a0632e4b108b02a6bb116c23b87d9003e2c249ac80d0a6b70cdc1938bc4a5cf51ac9734095858602529acc04523b14ceea35840b114a3ee2997d721264a4cec997869b0d2e15ac31b8a0916194d3e87b95b3025e33c29a3ccf5197243dc581532f9242233c48b888b264a4cecb10932f15c14cee1938c6ea65f118cbbd532b9caa202a994c1ed2a591f5e3fa87d70be94c966818327193d4c8e20588a52aa948c691880bd00494b3e20192cea62f13dc27886f109694c3e232977aa6170bc4177804913bd4c1e22c90aca60b19f4b7152e981b6037464752e7914a102c7d552cd8eda178485852bf8e96028c28348a5a59a229495f52cd914a4b32972c40b1f714b5611d8922a5a3130427a52cd87de0f8c53052bf94d20fa465552b387ba2f4a951c3cb0a454a2e22c81e908760bd4161879e8fb717ec9408071224e1f6a940c641267549fe35f8719096a13d23c0c345078d1dbe3c0876f055148c691880248f971e7c3e5527bac4e4c7c27a4eb5820203e475a5279866e0c8c6424f19868a201c78c525f99fa037c642524b8ade492a92ec4bf0e6e13ba92dc9df2ba548a605c9228a4ab491c53783cb14cd494e34d89d9249715ac6934deb8aca37aa496c4771259491e1ea83e1196148b62b785651a6d254e3448581245a254c3f486530e4a202c1558e550a0a5f0a921c96f19f948fe67a9233867a349a918c9df255548a605f849ca3fb0b0c8fe5225807a265a90fc159004a02e44cb521b803a16249c551fd88b255aa8fdc60f1a35478e19b8bfea38f02e47e151bf9242233cbbd4fc383063f0a893c0b9224d420e3078cf69a3b211c8414b098ef243d2396d0b70e5a19f45848d1d237e3bc481590e5288e1a5c06d8919110a471c1f780fd27a206fa8e3ca5f067a0cdc54f8c63148946fe23290b7237e1964543861524de34528dfc4650cfa5e9c8df86971242233cbbd8cc2a37f5e9c8d9c615151d439630786151529347685b8459040a3f448158d1d21aa050499a940b0c8218fc05c80250c46060c2fb806b03a940ae32b902a9a3b1164102872d1612119433e97a71a56330c307843f1da52c26346872d0cfa42dc0f48cf50ad6196434c8915218244b4a2d8c850586347453d918d0c2a33541858473197243941f48b0908225a5c427878701a659dc67e4d1d8e5a19f485b8cf50cb215ac34c89152182516c64282c3122e23dc47381e91a3a0c2c8d5ccd518ce33f268ec459040a340c7e890b719ea19640f48cb90fce507488b811d026602a405c924f004a18ec28f87530c4634748589545211259028d3c6150c1e2a228c8c34b2ba543960f4941d21ca596a8a5c4590c8216243ed90ad017e05626f5c56b1a2927ce2bc97108e5b42dc4f9872d170e28bc5c786150ad60cf434d8ba3064e0cdc4908b5f1676233c6f58c6316dd37ae16183ef08b207a421f89672c3e117c5be87792d2e45cc03184b898c708ec00f4b0988b219bc8568fb91f5a211c2d9877921611cb64f990b70d121cb46318deb130e568c8ae941d222e047405c849d004a0874037806522961854584833d123222148d28327195246445e2514b864e297a6f5c9f318c61cb4a3590b71bd651ac2058c630d121a341f786151f723eb44238779283a445ca3b90b122a202e4112915d229537ae5438a9514de299c2b5860f079610fcbd54c63a8d61a2485b845903d216043378ef123c237ac6319281215a1f9400980710ca617fc363c5070d9e1b1c40551918e7e531a8c4c56b14f923be70090b10ef2211a396c9f308b21cb4681866f0fb642b430d814c8e5b29ec30a90b719ea15ac34d891910b2221448b88b328d61a243968cb9130e568c8b4915d19fa32144778d0f0ef25d5c491472d94f633541ee8351068604ac3f3840b234a06fc415835f17da01ec3968231057d461e2b28fe0a2d310c4ad289dea2bb1a2423b8221043e062428a514b81de0872857c5650ad633ba5c4c6570cb22e224f9c459040a42dc4f98b87171e2e742b58659113a245c49088b3119e5074a16811d16de0f8c21f93e6947f188caa249f38d12517c0bf946113e628fa584cb090cf625bcbdb902b8cb2)))) (q (q (ReplayFast.packedGroup 6 0x19415e46b988e21a240f5821f0d72028c2f15163858611349e1911e833b06747118e39036638f28a5c33b1279451e842893c850f3eac71d82871f35437659d885d1789423e21a82c52e25421684390850f56423a843c7a70f62421a538c699122a245c860888b03ea29c2864cfc303b53a0e0f691629c6b44dc8f685fa9c1f020471a4a338fa201443cf4a2794be036c06f8a2681ff03fc16f8a331c3e040c7414a3381fa03e47074a1f9466217450f40ebad6e03ac0ac50af85e21be41754e7b8b02452a6d1c41306c132ee3ef843a814f009489380a6995b037464b4b818cfa1a6448a90c1231a31e25abc2c519751f2e3ba86c10d7e018c3e5472d8cb63464308979685af12dc2ab40d181a20b5c8cb872c9643185453d472d81a235a473d450f8d1a51f2068c2d701a25cecbbf40d181a20b5cbbf92c90a1e43c43f584b913960aa439995388a1f0344bbf82c30a1e0b5c229872d2e42007c5848779047654bca7695370616571c23b943f215e368c34c40d185ae5dfcb9d977f0ef22d5c28782d71cf619c487887eb0fe215cc31180d1170232b42b2908281a3188c2b9933503d6034459092690e4a26c4b7b878b0c9a02f42a24e7b8a1e1cb48578e7b213b183c6814b5785ae5dfcb9d8b569f6325bca59891a96af143c5ab8ed78aca33f25abc2d72efe143c76b877b0ae632b4344946b16ae2fb42078cd514f60f647d54f19a4f22fb25c0c0f117023b7276bc50f2db21cb48578e7b8d36368e48a89171116239c6818b0319ea1d7467e4d1d8cda39ea656c0f117023b6a647c4e9099e136c2738e131db23b5c76f80570e2200b495a4bf98af23f525c0cbf926ca2e025fcc0dd01be2d4a5dbc4ef008213da5bbc64126312da60c9818b24612d5eaa692d5086254ca5a8c0652d712c8623a8f1881a305fc94094490ef615ccaa2854516424cd422980d1246210c486e4b21817a03ba53ec453268926c6392871909ed143e16b850f2e76143c16b868d1641167619e8327066e2f0a287c2d708a629f432d89b10a1e16741618b5116d21dec99b82ed015208ec338955b0dca2d5a5b4c59d05ae114c2878b5114fa196c4d8801f16121de411d80a929da0c2c5abcb2b2db65d925a8c68d0a1e167453e865b13620b5c4238dd106162cac5a88d69171d2d4619e950907ae2dea595c46116f916762878a7d0cb626c422182d708a616741938b572f4a0cdc5a88b29068a0fd411d916b06fe1f8c08e90ab111a222c47c8917249e18de31b97b68b3b2cac2878a7d0cb626c446588cd111623dc475954f2e6625bc0548779171e43c43f1859d1721143e53e865b05ae114c287896f122e222cb9980a916d22c2428785650d1a211c7f08d690af12da653e84430cb6143c4b78921119e0c9c48b888b2e6602a4aa782d708a62da4646877b2a9a43c419b82f105de10c4162824306ee5e944b680ef2dea2eda5b4ca7d0cb6143c4b783270ed3245c445954f0d1a211c6b48c8c8a1f07ac16b84530e5a2d845b282c308ee303c96494c109720c54a9b87690a1e478a2cec60f2f6e1a6c31b855b0b3a126c2a14b65864e325a5b0c33d1a6d2cae346977714fa2d84595891696c34c9430792529657222caa7923e961f0cf4572c32719512ab668d8127150d29f6396938d14fa2c6c32b97a7156929f653e82d70e5a2b946078aac95cb5de453ed38d0e5a5c84bd38ab5271a1cb416b845303d629f457282c308ee2ba696494c109720c54573c7792a6d2b963968aad864e2b8253ec56514f92a263078aaf28b62b6253ec68d219129c655a945b15c1288e32b8b0e92a719c42fe47478c1e2c3a2abc67b09fa15742ab42d78e5a1d1c4a982d7144629c4581865b12de245c44590f72b660474af18cf494e32e0457c867d0cb629c444589170d3242bc2b7839f19f529c687b95b319de28a608e95e294470b5c30d858112a61d1c0f5868914461594514865b12de245c44590f72b6651e408e95e314e25bdc90e84b70e4a19b432985bf09f61fa48a380d32655288e3a38cfc85af254c3a3872d05ae288c581865b12de245c44596211a05288e67b8b8115f2588433e888b122e5eda16bc9530e8e1cb43468a231452196c223896f122e222cb109479269e07e453a80a905ad28a639687471605288e67b8af90cae5884445891721061a5c3f38637239d254e3a38cb88ebb196c0f0867b1ace02cc27e943508324a4448547478e5a1d1c2b28b130cb62ab439687470aca2c4c3ae8a2307c6254c446888b116a232cbbd841b1bd6573484e95e292a7186c2c081eb0ad615948559479023a578c9258a7d0cda05fc9ae89530b7d288e2b5856f0aca0f8c511888b11965dec20d84632886323c69487d91a21288e32d868d2e665884a3c80a91a222a2416bc62302fe0b5a3aec7470aca330a3a3c72d0e8e1d7432d89b1144628a4572896f122e222caa790ab023a578c5c74ae58cb62ab64d88b989453196c4d88aad12de245c490888b119e42acb1094791c8604745148b770c460cdc6d183fd17f12ab69738b909447196c4d8844316ce25bc48b89211116233caa790ab039a2d9408e8b612bc62da468c8a230c46368c1fe833716551d763ae843f07c62ab457488c92182551c55a4aad887e2b941f1868d155a19f4a4a88cd11d64e7c34c4ae5887e0f8c5728ae715d3525455a4ae78cf6) (q (ReplayFast.packedGroup 6 0xcfe3d0910308de0b0c17b844d08f20b4420682771c6a46c421d89cb2d6600ac83282a12b121ee43e086d71e9e3e6c027833f072e4912832c2c322da4af43dc8d8a9c6b0b0c22691eb235e1ee415082ec8fbf440c17c846f058611342bc95d3110e5af48d885eb06e20d9c175941d23b117ae23782c3089a10341a7910d2b12362cb0b45df80b6034417c960501a24ddc073915d0d1211bc10f82c3089a1a342bc95d328ee38d4418877f0b0217ac3ef85df2b7e55e42784e3585861134973483190621db49c54b6988de0b0cae949cb80da453a443d1eb20ca5c4243acb3b06762e8a17cc1df29ba064e3a994ec82f30d34134888680b7034442080d1032637f4078862305f2016c226868d0af2453487881792606559c8d48433007e4cfc0439335246109be71482831e8d064e0c9884101a1064e02d80d1089a064c07890bd2b8607ac34484712a6638d48b4847f06e20baa0c9c2f90d1a15e4284805b01a211342e3937704de11b485c847f01e645344e5878321e25a8421a819310ea4d34943802b0bf6452c6474875878e2014403926705521bf48d4419383262da406197052d720bba171d6b9235109be068937705f21a342bc850900b6171c43a956704de0b8a43ad14d21e21e0c2ad844d2372478423f931d086202a4b5095f723be01ec8728874a3c345348dc840d06ee57dc8d484eb23bf4394bed51b989d2139c219514da37245320bcc67121e21e0c31184d109ba499caa292630bf6151c0bc936093c7196c4f151d78c2a5b9a17cc05b01a20be4078868908e237f494497c09c3706a47b94a1f897e1c642fd42f981a20be450f85650ade210470d51478c7e48da70dc3231929287e76d937719590be602d82f90aca2ffa17cc05b01a24ddc8dc844d0b8e3b6c8cc9711143e4c0ca3d8f9b05f2451a50fca1f29223f54034806b09da3e6c7e38fd73096386a8dcc5f1216e444243ad14b10e945364b190dc93271e0c4c990f0a28f2eec06e8b28a22319643cb8b30943f185450f50eb89ee13c437891aca19338ec1418f9a9c6b11c46fe946b081a11fa6f9d26f192d34a601f84010d8a0934544c6c3222125ee3d58fda8d1f1004b1445f18cb61e5c55042119df203f4732405b81a2016c9fb821085474784893421181a2113402d847f08e203c42368431085e09dc34680f3277a25ec2ad85790a1242dc458878321e219c44e582f105da02a405e85290a620844048808909d2134c1519231265219dcb3190e52bc604742f842118b8e0bd4108862321910bd630d868e8423156c17a821092f703cc07897111a521e0c176897b245a2a22694cdeb198332b476d4cbb9e9e3e6c7de8fd71fb6017c96548758d3621d40854a71900e0f0a4f9c5871015267636a90ea928b1c94934479d8cda1604a3985bb022220b498546b980ce01ac9da468f855612fc39b84f48a6719b4861883d0ea20aaa23ec615145d062e11d899c831309940c9808901d7130403c40838316020a02dc05b0c360344420805b01d60344346847d0af20624078850907fe0fe42e390f105eb5904171c02b195a323a0c4c44d0d124ddcad2821f031254ccae189df0d7214cc17840eb81a22104068847d089a03acae180f1217a1a24ad2953313be46e4b8040eb81a2016c1ff83f905a25c4415382ad09ae138c07585650ade0b8c5888d291982302c66f42e3a16e492a075cedb1f363e2c7e3879d1f79016e068884101d6034423e83ff080a1a3402d858105c615e44a282f501e2570c344920b043d0bd634680d1089a101402d82e30b0203ac2bc8945023a57342ad847d07fe0fe49bb82f50112134c8a685f7105a192433b9543015217c6538865b164a0ca457042f58b022514ae68d5f09525c14061920b25b6054c21d82f5002e0b7c71a82b90e6e0aaa171c05b0b02163c07580d108fa0ffc1fc840504ee11344f980f123325c4404482a7011e0acc15685f12b9a12a44a292311abe4974b8692db05ea1e6474182e3151215942b78a8d0d1e33046f98b109513451c76d45f1811e034422682d1249659bc8eb8fd71f16007416292412b3610ec7de96b3291e17ea02dc05b01e2016c2f880d108fa0ffc1fc844d0d1a07ac3448579293654cc16280a319760bc4299865280b717c42ad80eb01a20ffc20282770d1a4ddc2bc8211054e13ac079878321ca3f947f186db00b508461088a578cb627b632b8b1a80b73e7476e8fe70f56016a108d7db2e0a5bbc054867d10ba1a6448a89172182222c54481f903ea104c2238211034e295a2f8c0d108fa27cc07880d108fa10141ff80eb13e6055c1fc8277089a5c4404482a7011e0acc15680f323be43c491886710f0659040f682ed086a504c0af93190b1217c44f65319a632469c7ea81011db94c662b2895493db466432985f524b213ec25b970d2dde469c2b289eca3bf477c925882d1faa3f7440f8fd693e711343449377043e0624be0808f055a45a424e809b05d503ae06885d501a242dc23e83ff080a1a346dc941d222e02e4075836b011203c44f940eba22e50740688db9216e1134346965b01d63a0c171924b0af203cc7ec8edb1fb61e9c49e52e7a23e4d641764cada5ce036c65652e79732037c5af52b5803a003c85e896ca52358ac17852539fc60a147ce524facd6034291fceb51e2147b60209760a3c706a471151cf80de) (ReplayFast.packedGroup 6 0x46e63c4831f18b11d3e3a7843a940319b45005111824e327a52dc60f14b5268e0d289a2814f277c05350bb88b242ea828c3ef20a125e630d897891ab0f8446a491d88ae2472152c6f905493b4632d8ed08fb719e488847758eea1f6a3e7c3270f9d07662ae81d8a10f1ecc84342a388b20a8a4ffc44713fd14de02285369a5b11cc69640cf8806033a8cdc6032931169623685a4913f11d444f4f2589523c92595c46516552c2622d8b089383016c4e0516980ca52428a7c2c3109d4536239960aa297494cb8651118cae4f7a86ec46529c942563059790a0cb0f74bf346a583421a92372c4530dc940b63409838a037196c34a4ee988b61de441e4eb588c611945af4e358882123a70fc443091f18542474e1588c632326e5c65b0886148a6d4c5690aba34da471c85511c5368e6fb8c3c9b3728746fb8a549a53196c32c8ad6972719ec5cc4a7f888642ac0d2949490d71b543f1811d10d515fe2bf82ab0f7242c2538c659150d27ce33e98312319272e32c865714fd22c634d8917111633d4453cdf7188d221e30a83ef2f0921ee0938cb4900b127410f47df893a08723edc7cf19060cd460b47cf86520c7462247cb80b61efeba687afae9e32123bac33d064e0cc460f47138aa6265a382c1031c711b161278049008a265a347c03b244917ae3f985c28bbf37fc27a4179858605e219fc2c3067e53d20c9c1df03265dca1b0c0910e7e0d821a7c34f0f3d0b8e171843285ff385484a40ff9f3a0a0c71e40d1900a5a7202dc0d100b64edc07f41e5853a0a0c816418f853a0a3c80d417b8e3a13ca07fc1e500b6034422682ff2cd603fc0329591031e5664bfd962481ff034402d80ff03ca0bfcb3585df0ef615cc3e987cf02f613b426c84e5018602f48a38b930bd63f0c3d7878a8bd7563c94785fa8bbf034402d81e52cd63b9c8a5914c85ff0bfc078805b2d11079602d80ff01a2122c23c82d105fe03c424380f31dce07947fe448b8ef6597a1d3c4ad09e50bfe02d924e81ff034402d844d090a11b4238848701fe3ff417f939301e23b9c311810101fa559c7f08e451f4a134c69484eb1fa646a46cd42ff80b60344226848508da11c424382ff081a03c477380f901fa3a8472287632a3d0bfe07f805b1ffa0344226848508e2121c23c82d10916079613b82ff01fa391415982a71fee3e943d58705114e07921d0c9f30bf5097640592692951090e50f874081ff034402d80ff2cd603c20ecc67b2761063e8cd91ef05d503fe02d80d1089a03fc0c7871724a21e7c16382f105da121c202868e831f034402d80ff031e121c226839301e64a3c1d386c4831f034402d80ff089a0e4c9c993cd1bfa063a07fc05b01a2113407f92510e2e0764846964b0f3e0b1c94841d981fe1c5c92882f900b6034422680f30f7e4a3c3cf82c705da0bc40ec9629048611c4b8884ed2b1e13642fd4243889a500c24041d981a21134176805b04b903fe02d80d1089a5b4402d85df01e64a3c07f83a703b2547c8cc87bb09d20bbc2fd80672d7107662ea80d081ff177c9e680ff031f5c44219855b2222437207fc05b01e603fc3dd81d881ff034423886890446063c95a85df00b60e84243840d05f203cc9e687d32806156c16389df0f3e090c39082ef0152011c27a86010c3603fc34d8a45122e301c44589591591177e068805b089a605407987cb246a6084b1e8836874f134c3908a32874303442ea80f2869f0b1ca8d425d855e121a0ecd68f0212040470f417b9d6a372c91f405b81a2016c161846f04ba37f40bd834f10f6362c12e817b01a2016c1a7887b089a0b0c3bd82ed03b2501c6fe846f061a1f043de91d32b720e9c1b0c40505790d3e068805b04ba05ec0ec8dfd069e562403791d30f06447a1a7c0d100b609740bd81d901a642dca038dfd08de0b0c22687870f0643c4b50911f05da1f8c37e88b1080a02a405e82311f8644348e987f5010a01c42c0861d0bee5bb425484f10c9619dc08e855b08760d041a786330cb62ad45778b130ab223c447a88b311360d842098212869f1a6448b888b116607d455a8aef1b464c120ecc46f058611348f591af03b221ec3bd87c1017a0bb41a7817984ce05e424b843a869f1c8ca89971083b347ac8d78723280e0b0c226910b0f06443487896a1223e0bb43fa884f1162101413080bd2a2618740a38fc303b105ee02d817b01a2259412e417b81a2016c17c825d280e37f423782c3089a1a34a08817b2d7a46c48b18d8b16d20d3c361910d067f09343dc82ec82f71134a089407058611bc8f591af2b8e1c8cabb800b02f65c4212ec0d100b60b0c12e833f220642e41fc96a0867f0974068805b0f06447c061910322ba58143c1911f058611bc6c580c3089a0bb4886910b21e25564883824d0fea0a842c091af2362474c2f5807100da574c32585fe84bb034402d846f0586113417c833f220651ac85c83f904ba0e84b5e916322a6362c3ba87c10f7a0bb41d3d31f2c050e868d783a116d1097619f80d100b6440c1fc90b928d60e2c17c846f05860bdc22682d10d1a15e492595d3074e221c8448ee9069656247cd96bd00563d3c88591ad00be1c4c12e9163049a53bc45491d905da3e2c8b3941d0fb636a48028fbc884709a4538433f81a2016c17c846f0586113434691030bbe37ac3ef833f06e25304964842322d9))) (q (ReplayFast.packedGroup 6 0xd144b0851f302a4a4484793bc8a3f2b24a1a8127023a147c6034961810246941f8811d037a5e7c0af87e32d462582985c46d0cb22704305856b0cf21a5448b888b089a1a3497393dd1e794b9e973833b16494b9e87b833b19994b6e4e0860b10d21a3442098230a394b2e305868d257f2104c208e00a56b06fc0de811d02be09ca948c73530294a3e0b588010bb149b66768d451746182cbc752458c165992920cba3140632a291fc8ff16f947163f19064a31b51dc8fa941ca2f72034871c22919a9431e4008b7c9da33d446c8c16b02ce2df22e7c5cf10ed292e5c38c85140634224dcc6791371280e23594f09347118466d49358cae148a434c05b10d20584496c33118a1242e92590c690d31c340b08cf4909b110c32d867d08ca3b4434b852313464042409c8f321651ffe2b794528eab02041ec81bc8e1b0584947805b1a4e164e19a8c508af7047428fc7f32f3d105e48a90c1231a336cb24832d17ed0bf662894551a290b5e8bd869a84bb292ca298a12848333546818cb9079e438a0b0c16104820bf412e915d05ae5154a3b8a1c85af0904547425d80b62952120cdeb0a3e0cc428f884d00b630e41ea84610e1a117433a816105fa185444383370d36106420b843f176a245448b8919185e239c4428c0118c244b430a868903d6196462c867b09fa21dc2bd86530482057c0dd81bd0b26040c4854241930e1a2423b8223125a0b5c07389350482052c393825c85af1a2411185ff01a60b5a386c51f00b62134409451f8a3e492c28f81610cb21c346dc8755016a343c3ab87ff11621a623ffc91711ce1fec67e47559b72016c623470d8a3e016c34680cd0e1a02d4b30470d80b619649b48ad32ff25e4c6178917111625640fa8c61023a36422cdc5a506065e6228fcdeb10d221343d0805b02c21a2417e84770cb236e46238cd513922c841ee80b50d360cb448a891712322fb489688b311ce221442c851f1a061d5479b8cb9130e166c0dd815f044624b439f80d319fa052c12081d90aae1fec16c870d1405166e66a83dd16421a6c48c88590eaa245c47380b5065a272467e87fb1216166c41588270ffe000a79bc3dd088a0d0c09596468a3f02d41ee86751b721a240f5858f0b0230043298cb909f611141a1851f0a361d4c85887e306ba20ac41387ff254939763dc85fc9407000c79b486980b60bf4b028868926b4afc9368506916319ec67e484da8d60582409c81308822132409cad31872110c409486996061854458484d8c2a221c34d84612489204e230888682c3204c0b08a2e9027204c33e81610cb2016c2b58699122e2a7c52a88e70eae02d49c48a8e90270584947805b0f1b29ec2aec33114a9143e3c995d086b3055c74242bb902620b47ee416186b20584920855c82c30d6402d8659122e239c0b08b4f174602d43ab93891731058e12f82ba82c30d64346856b02c2211c287416186b2016c17e856b122a430433e918d122e239c32c82f702c2058c6708c3909fa39720b1c33508de245489690c118b20374b3b820f0f0e057c19d8bb507f2097ca958de682c315ac33e891b10e6245c4738915225a430432c8d37140631ac27e944f01ba59dc2ab80b5083a083c085870d0a3e21a40b1816100fe1e3449a884c88fb097ca1383bf02be562c1d9435988fa016c1ac928f0f972d3c1988b8686b315ac9478915218219f48c687cb03d2016c17e867508ba445c6f8809d06b229fc66a8e35866230e253fc47323890d6649088cf0cb238d465c8b21188e0fa467e8445016a19f448d8873122e239c45989152182196493780dd2712106c107810b05b2068c1ac47cb8f9611f691f867d0ad611f23e5c05b122e222c3e58921119e245c44589152182016c94890a914fe4aa61988ad2a5234a3c48b888b00b6229a947d60505f91f463c987d08abb157423e456992ce2dba2aec55d0ad111f623e869aa50f3a0c3f2526d85960c4248fc7530f62247c858526784be4aa4427491183d21174239834508760b248db867504d2099c2fe837b0e26154c3b889109c6b11944b3867d1c6a30ba768c44324ce3b44a4a8889035a4e0a933d0ab08863b440d99494a4c7103cb6d8fb8914f229c581525d88223ee4928c6a707ca483a927d4b11bed491648b888b2371490633e923f8cb2523291bd1711bee30ba912d171196115a62b48b96a2a70b0cbb990af22a547beb428916918f4ca401246398cb223ac4638638a03723cc80d4aa382ca0f7496f42fd85fa2a8c64651df8cb62c32551c2fd00b60c746284a4d81ca345251ec6150c1e293251ac0b515451d3e3a78506941b283451e812f14692b2e5658ea0a3732bdc6fb8c389e2304f40a880249b532c4c8c58ab48fa31ccc3e84b8187d260ca3e5cb4f1bee2ad217ec7cb05fa2e042ae86591b522104788513586f6542a788ca8f1732185433e978f0d2e338448b846d211a222c89a8cc322e22c4a5c0c5690aba58fc69b46118c2234aa17ec7cb08a2196402d91b923be4fac6dc80f10d1a32b478885790f763c6c17e8a5f16be30841968b812c962f1217ec2fd260a0c745a751dfa372016c06693691d412b2e05980b5159546e63e5868d108215e48dc8cc181e233028dcc68d0f9621042bc805b1b72033407991b923be32a28dccfdb1d2a46e405a8c6aa3c30c741948c6aa3bf325c570926d1841) (q (ReplayFast.packedGroup 6 0x107463041d982d25d340014169800621a423c81750ad60cdc32c902d038a05a40ec839d0a32116416181e908ee530460d833d182647f411d89232a761dfc28a95dc8a3311e40ba860b0d1a06645be816b1de218b47a8439d858615ac6c38921119e245c45989151176196481681e9248e0cf41ce84772ba60d0428c8cb108c2265228cc675087e390c676801f2c463ba21cecb2b0ad1076623c81750ad6361c48a88bb0cb20fbcbb8860b0cf2148c1938415132a31e20b4c00310d211e40ba856b1b0e0cdc48a912d0cb240b40e2816903b2146419e839c8a330b0c23981e923fa453c8c88514873b0c8460941d99676453cb4b80d30f0e07645cc4169838a1164001886908f205d42b58d87066e245c47b865902d23bc41938bc5073a327a0b4c00310d211e40ba86590ad640b46c38921119e14640e28679067a0c9c6378ca912ce108433a81691dd114665b78eb512cd123e220843f185d1076432825f08ba213c189850f059615fa1cec34507ea08ec1bf94af22d50c863bc841c838b000c23c865910d215ac0ba8d87122e222caa7833715924aa419081c5091e2b8419e8c6316490c8623c81750ad6361c48b888b2a9e0cdc5648659205a2454896860b0cf214645708321073914668a796971626034c9d0448f8cf2182c34b89151176118c24784150886265457b448f88c6123a0e2d247038a19e43058697122e222c28c8461244a2bda28cc6971242233c4b3852308862bba0e2cf9303890c8634b891910b222141a2845308c60c8470f8ab5159211d49a4823b07ea21ac8b5439d8cb2118c0e286790c161a5c49088cf12ce387c57741c5999259e458f4099847645b203ec30b0dca1914aad400390d202640018d0f00fa07fc0ba860b0d1a211c0e2407d813221a40ba946900fa1964305856b0d2a245c473888b2e4e176c68195f70ea64e2467e407d8132196443481750c1651a42b58695122e222c9a380031a1e246442c8915225a1a34423833b1c022fb43f1906519aa01f40ffc335188d01f667e90310a323212001c65910d202640ba860b28d215ac34a891910b2221448b888b122a23f445d87a10a6e311c453832d17da000c40182f7105633540b5880107ba41940de839d10521b7403e81fe90570d141fa914d1bce47cc3fb815f21be340a401c0990a6e1eba001c0990a6e311c65c856b0cb221a40ba860b28d21a5419689171116229c48c885911ce0fa405a89c919fa000c9c447f9823a4912001c75321621f8c413882b0ffa1fe400145378cb221a404c81750c1651a42b586951232216448b888b0ef214dcb9d8d030bb607a485887e320ca33541858a4b21763c622edcb032e4e256229bc7790f42196430594690ad61a5448c8859110a245c47b88e71116245489690c1268e32e485887e307d24194b4c8827105633543fe87f90a6e33f492f84fd24f2155c40181bb023a4a946bd89968a6f116487a80b905860bb4239841d02f22e1cbf6830e8a3f211c28ed1970a39142e42c952888cf3a0c0ac441d858611d422c81e921ea0bb405c817908760c3c074890c838b610447741698cea4eac3bc84590c161964434868d222e51dca0e80b91bb616d42a88fbf1b823f547f28f510a164bf43e087c90dc605a42e88fe71fc643647e48d611f3902662b58869013216ac305868d038a214428f43558fee11f20e2c65910d202642d5860b0cf215ac34a8919110a119c346867510a210742ed911725862194a3b85372e8e15e408e92c102b23f547c5815f038a163c2da81bb1f7a3f741aa82928bb7196475d896124da176c79e4ebb985e278e19a8ccc92c31964305856b0cf21a5420e8961123222141f489e31d763cf619a8b4e9d770fe432c860b0cf215ac34a8919110a2454860935502ce49140de811d066a01ec4cb8c210a6e50c24f1c3f90c162e8c9208167248a097c0de811d00f6265c29b82b492c3304c48fc3351769214604c8869259616aa3aac1670379119e43480990b56182c346856b0baa119c28fcef10c5a2fe2233c869013216ac2ea86590cf2182c34b891910b2245c473851f101a445c01580a91002338467684671961176e33c860b0d2e2464442978f19620fa49e892448a3f16ac2ea86590c1619e434b841d1232216448b88e7222e21e40548bd118262ffc233c3e9123e1fea20ec919110a020419d83f1037a4ad40b38ba281af20045ef40ad82d61d5204cc869013203349b480d7015a062c2b5924f18ca19e4a2689e3122a245c63088bb11161fcc6b394350826105408e89952f3e46e2056c56b015a062e5928129866a2b4a06bd3690ad6035c0948ad3065a2b244209814825352c46fb8959302e318206bc56b0d1a02b458f8ad3065a3cf422888412c962bdc40688011d7502b632c94b1246d026696d86591382182c2b586790d2a246444289171116245445d844d0a3e0264056812915ee2b2406b8634825311346b394350826105408e899517be60541ff818a81af60541ff811d031502b604083f1037a05ac19d8cec81331964305856b0cf21a5448c8885122e222c48a88fd11762484973896115de2bdc1a183e902d6200431a839d132a17642ed811f025210742338d850c76214405680d7013125866b390f7082610544ca8cb08a3f4b6c32c89c10c1615ac33c869512322164442891711161134434930b07e6) (ReplayFast.packedGroup 6 0x4afe3f990f123c14ad60549522a12b42541738a8ea12b147484a92abaf0633f284acd37151e15bc84a8c5928ca222c48b91b30d3542564e090f10fc61fcc695812721294a96406802b18f220046514a5d8c2a182452e52919bee293a898c67122612c56304860f162949e663288011871499e690880119b5491633d8b12a2631fccafb85810a5644c24f0c67913c144460c392d293270b14955451d864e31bc193974b13821474a1684790d1a264c42392671ad249e49d149938ef22b84304865b1bae245c4459733066e02a4aa68bc48a3b5d2c23c868d0a3a497c4c992448a3b2704304805b08f21a3428e88472e762b843048dd7122e222c855911114bd49e648b888b15c2553c646526da8a2553a933c56f0aca325292fc2e714bd493eb208a3e962315bc2b28b10a48b19d492249938ef20314a7e954d1325242e2bc890aa48f19c4922c783211d49062b28b12a46f11045695227807647e28b5c4570fe658348cb4c198ba63f4a3edc56518310dfe11d845306fe45ac08e87e30fb543462b28d8691834344460911c9abb19ac6ae417782ee59b26d8c429258d0a5e6e38d53052e36c2912cf2d1e3e06ac711520f80ea065a8f9c71f05513cbe0158f2d10323cba8a9c1a122a51dfe3bf87ef2161472e218843507fa0ef28c8c66d0fd23ba2619c66d18654616bc18d0c92a7049c32f95868847115c93887eb0fe21ddc25c842326a6254a8b8c8412ff545961a5813727911f7e34487de8ff304940dd87f910a1458ebf292e295870fcc1a297290e82532c38c8ac2a2b3560465347f98ff222028a9c60d1a0926d623089b4a22b1fccae650d98596445285dc8bb0555423e22b92e093cb20344f28cea824709a4924400982460022828c3ef2f6940b621d8305078d3ff63be89529fe711cc93348af915e0f1a362c45d0cea4fc43624a7d8cc259e218bc3f725aa08ec53e8317058a3aea10acd0b230a08527f8c7e31dd138d62178a01886a0d24aee4147804a051c5004ddb89fa376a604c7710fe923ee4169314917f211c71a425390020f6c0b88d0b117e094a0fdc1fb11f630227dfd46722e93e4e1e5969a9d7704d40a280249cb719d486a93e91c6b4fac9bf8e00933b08ec201899c9c3f10c42178403277938562be86051411376e33f9428946f0f9c9f648058d122012508ca11153a4f1c51b4dc183260b0c237844d22a63f7c4df4da3908a59aa51bcda3153a345c51b4a6187f2489a51bca55063a297a1efc3df07a645921efca3707be29822dfc6630b7d368e54e8a11278e1e326bdc42b059237c26b0c3c5107531068f58d8b2d7a458a3abc6610eae02dc6fb938f27c5284654e8c41153e345c4218a109a2f210c9d24d1191263a82620ca9f067a29ea40ac02b102a3fa440c8ff29867116c41e95f72c252dce3d68ff096e30db4b0946ef88b61dfc377883c967b116c3bf8062955b104453f840e94eb0cf451c4a4b858611cc8c84a1181e63ff468b8a5e941f284453a812f14c524b61f68a44917752ac27c46a78d4e0f9c9074893816a02cc507485fa24e42d204cc4530131214642891708ff318c442f457b934618c4bc7441782d6059c5b94381ae8e57ec0cb43558aca224a173c00305ce33d420b923285cf21a400182e719b623fc69042e790d2000c690860b082e349c34682e7161a37ac2bc8fd5067618b45fb8ef107f232fc1f48faa85cf000c434841706aa2e3c0f5845108da3484693865b289a245c44588f722e232fc1f9834526920b9c68d8aad1de650cc62887e31e2a45ac646832517ed0d56690816708da182c33c8d27070218c42b7869b122a0cec86088fd17ee4d542ec83f906aa32321c0cd2107022c3433a84510dba280c48c8c8d110a472c96183c90ff10e0632d944d29e2245c209888b1a3245c40fb8d1b0af632fa173d5f70fe61d241c082e722b1229e0cc920c882f000c4538417205622ec4fd8cf510d234847788cbf125a23344758deb274522ee00188a7082e40ac4348d210c1618c43468b8f02ce268c45d8cda934711a44008dd4917734841ce8cbf12ba4afc67a457f8aca344220bc8690006348445386dd122a248486088bb119e105c67a975f171e24b465f857f19b60cdc198832717ee3144ab18c8c925b259c70a89a3064224b220bc8a71082000c2ea8c5110d2348436e867913f6105c5c749fb9082593a453c00323be000c58688690006229c2218d210dba245c490888b119e42ac8b89561023a32fc5568cdb2e761fcc628890107ea0cac5fb4995922e222cc2a48a78006477c453486b90d622224b0c0b11865229e00188a712c233d4434868d0c1626524e4c2c900492656420851c92c31b7448b888b161a45c465f48a790d2000c690486b91fa437a428c12529fd20ae6d18af8905305ac0b38b7090070efc1a581968dbb19e4a52469587ea56b22edcb5d06662cf22bfc46113f65e922b4c46312cd14de3168eb68a33020472d448f8826359a1cec345029e4ee48f983f5123907163468c4082d30a849e0400390d2000c23c856b02ea361c48a89211176233c0b481c507de0cc461c846113f6587a0ecd247091e587c71a41c582d207140ec839d08aa07a433a8df1083b0b2453f439d80060fbc001886908f205d42b58d871242233c0b4848f03b20cdc48b88b3038a0cf423d833108362ed46178c6b20a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b7a526c2e708ae49c43f9885d149a280c32b831b18c12936173845724e21fcc42e846315be0b9c22b92710fe621742e3868d0c5a1ddc305950507de3eb242ecb87140618ce32b8d028b3f039428fc5c705fb1a3442382fc82c3047423586790b8e280c0b3863125be37541e487f726a25d7484540e5938218cc072917101ca18cc0b080e1015e2104bc1831705ce147c527859f142e37dc54588888c67270407080af02c22e7c2d58633163a196c4d78dcd232e34e2319c6330cb62b62319c5ab163a0c7c5684325935e0bf68cb81c482c3039417e83250a1245c40b04325815e0c9428e82fc864b039417e80af01c214240b08401145643fc2438e1f17460c9459d42fd90ba18cc072978300b650b417e8b0c90bb293431980e1015e217468e8a5716ba183c56c8d3e90bb4354989865524962172319c6331499305e48b888b151e34ac5898ef318b118ce07280af01c22d6443491150cfa305c31986571a7e34ac3c485632541305e8728b5d88d61f6a526c0e5015e03845ae8a4c97872e643c48ba2971300440ed4b5d971e5e0c02d8b5d063a2d0a5aec05b26262e8c5a78ab50ade196ca32888b1a3a245c44e4a4d81ca02bc0708a4d16b35e0c4344a81922e222c51481f6949b016c515cb4f063e2e8a28fc003145503960728174862f0b9c54040e5862e02bc072851d8cb20ce2072c317015e039428e88691a3a5c848fd846b149a528219cc56b10b90c5e07080af0672039428f88691a3a14745c4846317265ba43bc83168a3b50b443440e58a3a039256dc09b0049039656d80af08d61a348b58d030cae183ca5080e519f92b6e0708adb173d2d4e3078b46862f2ad45ce84430c1e148c1f683d72dd22cec18b8b7c9653196c32b8aae95bf2ad4517929d17392b6e5c3805b2dd12b662b7885c943718543078a1b1a3a2c6256ac65b0cae2c62552c7471a3a185450a4927924e3474841451f81c22e1a19cc17500b61dd2004c4650cb619f430797b7288e372c808891700b20f5c4458008815f31bc002c51f01c200145af80af0672112c4c1d30325490ce6a168338800b147c00280af815e182465140af9a3a260a002c00501c22d7c28f868d154a50b4694916b015d2a9664284650cfa147c34b8921119e50b45528cc10ef231e418b8ae115aa2f12552c1cd15c10ce633e805b263902be32d865715b10026224976d015e07dc0178008800b147c070800506722a9456d860919412b6e33e860915be183ca168c9915b6052455f8c8918e603ec6fd4adf8c1231fa552c0e10a3e0014552833895ab0fb46e54aa58a3e05d44ce8c8308ca4e1456f8aa5202205c4676833706620d145e180cf183d2a9631886570bb632741ce8cec933b0cf464245db82e2268a19ccb5316ba2d64304942d154a196c6eb8917111642acb998339023a02a4594899d0bb500160708b5f0a3e347400289838c1e327a002cca90a3e3654a16867d1a3a321c34b8921119e245c44589152182171c0d08005190a511c854833900b22b848559733039a047408680a9005e025c0b9899d10fa260c42440058cfa31f463d8ad5000a305a6cac68d248e32a46428c7d8666308249ac44112692976bc182e68a3f147c6374a5b82e25c0a28fc0e10a3e497cbc18a5b24bd15ee0b386150af5296e5af8c7d14b6016c85c92a494b7296c660911514b9330633e931c94b719f452d931c98fb42dc5e0cc2114b30cd465447db995a528228fc0e10a3e1a343ed89c11782016cb9d862d1b29291e22b89328fb71f6c52c82e7148d296e30a8a5a8fb7330463e83310fb531f62b28c7c9b2b03c46568edc998315cc660451f8a3e1dd2170c2e105be150a28fc68d13822f0402d851e9783171c52e40e18a3a03846ca8c6f178232126cac0e118de4c6499180e124be297c6ca8a5d257e42dc52e93291382355448b88f715c2196c64f89712b814afe6ca92bf26164ca634d856f15be5134650530b922e222c57094651841365602d8d9519524c2c6104d95889636545704a5994b2000c63d532381c24c64bc1925ea63b2b84a2c8c20a57f14f495f92a4a633038428e8c84a5b7203498e40e1a5b6016c98c80e10a3a32e4238844d2cd626bc23f930320ae4c76015880119614c66070851d26320ca4666531994ce0b9cbc18cb8a61715bca589464a5b7038496d80e1261630bc577945519854c2e070851d13f632e297ed1f522a25672973c01d2cb54b6e194831d18594b3e326866b0952170a963c56501be1562798c5731e61294e50d945914a50db699894bc81c30db428e8bc101c1425633c860928b249e2070c68d212a211c6878cfd01e6038284ad74f06464b3c5f64c319862183ca2c436da12a14741b6847125b62874b048841258d4b6e1b692db05ce5e0c970c32916494b6e17392d5af061ebe85b91e086db29ec34682e7160645ac681836d248e1dd21bfc78919f90db622b92710eee33f42b2832317da1ebc9d6836d06fe2702386cd950e194afe23883f32dea51726cac6732586365410350958a3a425495f82e70cb625bc5438915122e02cc44588e70ff61d743a995f715294afe95f8a7b25975e0c963c329153d4afe18e865b12de245c47b84570d1a4afcbc1927122d6311c3f18d032b82270295fc61501e6196c4b7891711ee1a3495f91e100b62704878862d0fc63f9c3c495c11a7d) (q (ReplayFast.packedGroup 6 0xc4c1358a048967196c32c8a12891b586c48b429d85320a747d7421b88ee572410d418f831e394a192c03f2e0d07960f28e60850f0c4c18787171409097604996b92add066e0d291e2815b182c19d832d015a30da02bc19b050e19e42e381eb06a2058402b81c51de20c9417383bb061615640668d1104b90eee2e3880d23ce00aa192c325222212a4335847704321fb42c191d50b8605444d485150aa20eec93a43258b8e20348ea821884433cd40d78e44843315cc3e8838d1e6225a202bc19b09660a1c0f5835102c20864185822110ca0b9c2ac86790b8e1a34066825d11263a543e387c91d363a6436d86091d2e18b426d84cf09d2163c7488e931c16015c14e85ee84430d440b081eb04320c2c0cd84b305ce0a1c33c847704420c9431f848d0ab2033412e88931d2912363e0915b0a790c9622a81eb08ee0d148db8c1b0cea244418987931cb908660cd84b3050e171c1a881610432306c77882e708ee156425187c1115508661a88161033612cc1738559050e19e42e3880d00560864069832504ba196434c89150b9e2a3a192c2c315cd086622b835102c2066c25982e70ab2123414386790b8e11dc110821b0c7e0c947d0949317e6031c12e88931d2a1f1c29e95f70a1e08622e7d12d0cf2033412e889309fa155c6b78d730b9d166e4e495c68ab315948c4453d8f8e1f042fe82cb0629147e7b985d320c112ce1a88161033615cc22b877724e219c43f887eb09721f349a987330bf91236420819a872f0fd4b1b42bb8e6e1cf4154419b8336147c1434219881e12320cdc19b06a20aec0b0419b8d1a211c0cd83512ae605820cdc68d108e066c1a88161072e15e41738a85050e171c23b95e707e62034251802b0fe657dc3368219043e3d3c96986470ba6173428a8fc71faa0544ba9421986a205841cb80e901ce066c17382870b8e11dc0f589f904325aec4b69163060610ca251c68d0c5a275a1cbc68d108e112c0cd82870b8e0d440b0847703d60e5c1f992c1064a46dc5f984a32bee5f949b6980a89471a3414385c703360b9c542862d1c9a2fe21cbc68d0946211a0cdc68d108e0d440b0957306a205840f5819b0ab2166c23b83970cd64b4c28a81510966087c32385ea872f0a1c2e38e4d0d1a18b41a881610ab203a40cd880d1ea200ac2e98fc90b6e4b64b1792531f3a3f9c7f183971335066e1a881612ae6066a10cc44b1cea16947d0419b86a205842ac80e90a7a086422582870b8e11dc23f90b91dfa5aec0cd85e50cd61fcc96790e88bcb0a1c2e390b91f420d440b080e908ee07ac346862d1c9a38f44fc91f902063a5a2acc35102c255cc14385c70ab23bc425183f325823e84a4996bb1aaa167e06397048ab30a1c2e38e4d0d1a18b425183f325825aecbed4537a24a14d4a8244a386a205842259606891b3e84aff8325886a1232143c35102c2167c225939b050e26ba149d0c91f7a0a4c7c542878b3e2d6434689c1050e21a42d589af019a31348cb8d050a6d0a1e1438324893b1d6c56442878b3e0d440b082870577112c23b8484850f07ac344835102c2167c4e0855926ee039c07482bb08961c343a1885d050e3f5215dcf1122610a1e1a881610d1211dc10f89c10b3e112c386835102c215649bb8601222a21740738509093a17942f39573004e12b401582bb09da270434d8fbd1c763f1c48b80570e22222c25e89a311ba44ac25191390db21b9c7c594cb1fba0ddc14342bb89e6564c42e854305763f5a2acc55926ee167a2acd1150b3e27042ac855b08961c341a881610e861a6c48b888b0d1211dc0f59573043e268caf3872b24a63f8c181829106e23e32395c4eb22fa03fa1d0c3a10bed15661a88161222a156c225870d0c02133c273869b122a44b460b867b01a6156c3388689089611dc0f5821f0bc6179c27d85010a4e1564ba885fd0f0e1cac18191a32bcd268eb8f8ac90eb625b24c3c33b14a525b6521833514611d6e3ad8127180d1d6e56481f708922ed22cfc17512da167a3a1ca3d234e5154b9246e38aca2a3a2cfc59f06a205840ba868908ee087c0f58a8d0d1a21a4338908f108e45ac7f08fa30bc643947f6459f82ea25b42cf44a78dc61d0c253875a92db21a422b927106a205843f887eb09724d4c1bd87770ae62a0a2cfc59f02e9218627384db09d23fdc7e28e45233e48f4a5a459f8d120d440b084770d1a21a42cf821f03d619c484786150d1a211c02d8fed0bc63e8c7f0885d8ade2c9463586dda8aa34da2cfc477130e512c28a95e512d905862cf90b902c2167c07280af01c21b742e3880d03321a34c0b88410c5a39347bd909f0ba641bc89b886114dd1b76517945b218224548cd8a950dba3bc450e46dd8cf2171c32d8dd70d3215bc54b4691a64e05c4860891527465dd43188691134515ee7918e3082c303942cf80af01c2182c22586dd140615ec23683f302c24f643f986570cb619549618b1a8af71b7442e8ef11406196c2bd8af690bb280c32b857b19c91b76173978317461b741738d5510b91b76173978305ce28ac59486dd156a245c44588f7173a3bccae08971169d28ae17390b71455217618f8b4e8b3f02bc072859f01c228bc304885d0d1a5b748b58a7090bb171c72696dd0cae2a522cfc59f01ca02bc07082e708ae49c43f9885d149a42dc5458a03109a27b2545c85d08c6) (ReplayFast.packedGroup 6 0x98e239891104c50b8ebc18a7a859700b4bc1828114f60a5c232938524de285214bc057145d0a0630a82970cfa00b41a8816105960fbc14084551de24c4408e96fb25ee057c0b282e30cae49c46728d3b06f2108a171c67d07de1a5ca238919110a03f40df428185960fbc14b8465109a19f4140868d246e148c8b589ec85970a5c140802d06a205841658ef1262218cc33e978f0d2e245c47b811d08aa07a4938815119aa340c3f187eb06de0de423989112866352c1df88071a110b2e14082cb0cb62c0a165c68d05020a5c33e8697122e222c8b58281188e2c0c7798d02853311cc1338780852f0a0402b87ca85270cc45a7428f922e222c55a9441169d0a06bc1802d805a21a417e90b9005a0b9c434826f87762a62135c2e7096621a4bb1869705ce245448b90c1111609ac1378a87264e46e2137c869062e4a4450b426b944a282c6fb8a2084c7201c84541f58cb6515c0fa41c5a25255dc39385fa82a31afc3608ffc815b1a743ca402d805a02b48cb40eba3625b12056c02d015a1a348b590b9222a26bc30583ba815b00b40e2868d00ae45ac85c880d135e066414b84a92bee1dac2258a3b23aa0aa496983bb0ea6077c1a8816108de11fcab9858f0d1603ac056815106ce0dd42d382c90a4e009413591a909da0a4c13781672b9502b602b835102c21a34016916b2ae642e40e289af077603ac40684a923aa57dc2258a3b0fe611bc778826328125bf4aee91f92562156c34d8919110a02b2131c7f32bee015c1a881612d7a280448e83252e0903ae4b1869b122a430459d879702ce03aa0e2d115005903ae33e970317ae037410740538ce6481c31e402d8d1a014c42381c506a205841318fed01d611cc016825f229a179c34a402d8d1a014c423805704c60d440b080eb08e607142e3850916820a04069868d108e015c7f68dd12d7a460c72282991f7200b47f0896305060a3c7d28f9522ee0dc214cc29905950a06346884704c63fb40e285c70a123b9c01681011fc1098eb6c8331147903ae346805700a6211c7f6828101d60c147d282e304ee07142e3850906a2058417b826308aa19cc988820706ea474c032807105723f4c27391871b090c163468053108e015c0e285c70a120d440b0826104c6474c6b542e38d1a015c02988471fda0a0407581c50b8e142413196bd2362481c0128065239e391427382cf82123f82075c2770d1a014c42381c50b8e3744284835102c23b9c13184550ce64c4410392070aa6098404484c11f4a03ac7e985e3247614a47f042818d1a014c423805724c6103c7dc828101a60b2c14c828d1c8a2d447ca42cb8f2e511c5f642818d1a014c423840f038a171c284835102c23b9c131944b2622481c2a984c11fa60a049a5968685033ee47d2831305024984886910707210a5e76883ba80a742e40298e4d0d1a18b47f6835102c255cc02989af00ae0664726868d0c5a3d441dd816710e9098e3a1885d1fda3f84016c4cf09ce136c2748fd31fee3f147228709005a218207fc36d1251014e1a8816100a603fcab9835102c207a4a2580572362098c237844b07e65bd44e48a7e84c70d440b0846f00ae098c8bb830d1b164492131c0572362512c8c181e906a2058423795e7224a507429b89052a0a14ec6388367059e098c1378e57151a572c0b2856f19d9098e4b18f9b1c763e2c7ed8fbd17de356c45440ff80a60d440b0846f0896015caf390b92ae60f2407f917700de1d0c42e91190d3610ec48b8c170682222c33d89a3130e1a6c48a8263073230e41978cec84c70cb42cf40ff86a2058402b957300a61d0c42e96bd04c6460c07f896c84c72174b5e8369230603fe21990c909ce03fa029c35102c211bc2258053090908be117905c80a742e4029835102c2143ca2595e5052e4e641899353086a0b2c1ff826104c60dec78e42cb86a205849a995e5289619c42259129151a0b2c29b8955151d0b2e47d95d70bfa09ac2a9429786a2058428795e52896014c23790e5070e0ffc171830f05960c1414b80891e390a5e03d835102c20b8c02b87f10fd60a5c54680670d361c4c48d80a910e62a3c24e810a870f143c0f4867106a2058423795e7224a507429b95050a7631c429783670efa0e1a287c05306a205843a19573151a1a6c60b867b130e291224ec0dd145d014e1a881612ae6014a182d1cd05790b8e18282611c6d0a5e1878287086a0adc1be9413004a098404482870579014e338835102c211bc225829700a61d4c3be8a01262a077c1f9843b05920b8ca25863d224a14dc125853b0a5e0e1c18994cb00ee09acabb84f2870f1d4c0ef91ad060a46a48eb914b0bc61774a5c89631f8e00ac7a789131f350b8e1a881610592014c3be82e30496031c1c381552c2a5c12171c0530efa0d440b0800b064a0b8c18994cb22520e9c29a970485c71d0c029877d00ae0d440b082e310ba0da634d88f309390a5e85c87eb0fe220b41a8816108de112c02b853d2a0a0de41b483770e861564a0985c30b36143c8d6885d0d36245c445849d23520c141359577052e10ea2e1c7430ab2142400595c70b8657ccb8845c3940a002c2e3855b0d36245c445849d05c60c4c6528729005617ec60b8c8f065a03742cfc33b16990b8e8d6830505c512762f8849c8ab3488cae4958f0592167a29ec35102c211bcbeb450fa732))) (q (ReplayFast.packedGroup 6 0x379a010c009285a03d40918b4f02460084017826280b318244f7402fa70a048c0108135001100860918ad30246115c0c184430cfa196c34b8921119e52541e48917111642acb99802f288e025c48a90c12152043408e815f00b200240d080fb02e6171c0108c3882e705cc43e89991091060e09182cb188d048e0c1812301ea0cc4004826b170d060e0c180f502460ccc5d14183824603d40049407170d048e0c18281066200241358b0280430d14239950f0042048c1de426b88ae10041b3418384d60a040c18b1a85034e14135c26b0012501c581426b839a0024a038d02839b183c36841838cae183c23284410cfa1a5ca23852320222484199832b01a60f240af88cf158e58dcbd28cec826b501c13540278012009c22b8281026a34748cb866d135e43540294135801250b4004802708ae0a040c181cd026a10041b382970c1e0b8c50d833b15810b8e30782e30cb60db2171cbad0676317a14bc67d0c12183c58a8c5b0ffe34e209ac0090306073401384570502183c09a8469052e4de40a28cf6852f060c0e68331052d04d609a938515e50a5e135938504c7183c56741cd830603d45a9832d06d1060e004942d039a19f413180090306100422b836707e62454860802705020a5c633945916250a5e33e94590721098e0e6867d0012060c200845706ce0fcc48a90c1004e0a041cb8c6718b1060e0e6867d05c651640048183004e115c1408263052e2614234926f15f10b8e0e68ad30cfa4e14b9141cd8012115c07a8b290f9610041b382e32b961a6c48b888b28822ad20c1c009004e115c14080f5070e19f40e69459030610041b383f306ce11bc1ce839887e71a6c34b856f15a90e7648a90c1264e0e46676833b1575060e0ba818304c7098c1f683db130907361c38009004e115c14080f5039a10041b3846f07220e664d7848287230e4448a90c1264e0e5e5d3833b186d07360ba8183039a0e466eb919b159d073633e8915124243044679327039a0fb44c24281868a0fdc140438781ea0b2c5a0437792de2d121b6cd2b028a51542348af285c703d45a742cba80e0022140c30d2bd903fe51a90071685009e1408009004e10041fb80ff1a3a0b2c171813508d250b49bc8145124d0b8e0048027080250b416582810cfa5c8c58142cb8502002407f8d1d285a4e144f680270792002420083f701fe50b41408297270a5e9c55242978cfa11946e580091a3a49bc51186970a46248422088cf066e0732140c009004e100407a8b4081ff0024013840101ea05d43048009285a10040ba867907ee0f2414080ff066e0b2c4c240ff8cf203fcba4428188022d020c1c67903062d0419b93790d2e245486093270502333a0c1c679052e060a165c46902e2176c3189010852f03fc5e98d8317c903fe33c879708ca4044291817101fd060e5978b35164e2cb42308934828b159406e9304826b183c66740ff88822e9a013c0f50012009c0ed81dd026a051414b8457061a0b2c0c180ff24ae1afc38e950724290a5e004802703ba433c07a8457061a0a5c004814101ea58141b64297801207740a085f1219e0a5c171836906ee15943a39385124d0df689492570e3a13da171d76905c61a5a1bbd7690c1e2ed4a298ac086db17c44b1889d05c7245486082e286d3183c59a436790825862186c3452aea0bf475d42cb833e0b2c039836c82c301b4aef40278012009c22b942d061a11bc241862302c10c1681a85d32095009e182800908e60d14aba845705fa3aec48087eb21fe0d14004957505fa3aecaeb802728fe4bec23982f703421a3424b8d4b0e0609a44238e451f7224dc7d243178cfa2e4a182c0092bce0c14a16830d8c460a5a182c0f500120d14aba845705fa3aec48092fb28fe1fac25c8473092e352c134985a85fb07bc20e42e396762f7c6338bfe859748544948073033e495c007933884c72aec1eb8abc81eb0024a1684770012098c1a2817d01ea0fdcaba907f04d2517c86694630c8e039c75d81d3023626a401f92490709098e13184770012517c14bc05302e90a066188af0839b2ea45d381cd156d09ae3078c3e84c711dc87f800882c3014c4d7405781662582029c80d0056200484a8af680130d440b0800900a6015c0c9830a80a7002402d835102c2015c18580090d1a014c6aa8e4d1b85015e00489c1005a0eea029cd550c5900b6173800906a2058402b868d005a016c161877b1246114c9388d5500fa0ddc1be862d114d00b6173800906a2058434682c3248e43c43c18f592bcd0026004802d05ce18244348a98805b098c016839d00a5098e0048057005a3bc4135402d801221a402b976305ce272c1a881611c9a00b453d8697122a248486088cf145e2a6452a8465288e4044993844101a6057c5379495072e24b2016c00910d239341a88161005a014c113c8412fb9014e004886900ae5d8c17384b30d2e245c4458d9b150d0026016868d00a64394346802d0012014ebc1916a80130a04016835102c2115cbc19271148e1ddc0a887eb09724d4c1bd826314f60024988836f06f226bc02995db07750026346862d06a205847f2829704de09a47ce82270012287452a865b132a375a004ca4f142e0024548426388ae00b4938835102c21fac0a884b926a60dec14082cb26220de4131845724e20b8c988837914de15cc37183d71f55) (q (ReplayFast.packedGroup 6 0x195c07a8053000a11440e688412f0612440f486c5283a445cb3997dd305638041c98865023a02a404e809f1abe10ec22f849d1f2a3b9c0a280db015e08cc5dd449d83d2380433a800527d61dc43fa919d0cee1f8c3a98b6f0c1e2e3c2b593f50c72245c45b88e7281a1fec5994491839a12743078491088a03d4bc180cd1082195c19c96dd2c0a2b2c56b449d839a03d4bc180cd1082014c8038ea0892303d432b8053072e183cb6e9605015d0e5e0028397154d073632b8053000a0734362941d023a278c19a8ba30cfa183c3f397b7122e23dc87085ab0c463fb47c68fe9105a0b647f241cd80a600140e6833503062c920e6c49115da07345b644918ade124433e87ff15dd124632b8aa70c1e0b5a165c6570cf20b2a246cbc316bd0ce632b812f0671108e5c481dc8733158c695437d80de0df219cc67d091a1a5a0a1cd0b196102de33e8659016e5cd207ac423188e03d49f48423213a1244029842302865bc41cc943f0d2e24548608b8706720cb464291ab273a2fb2248c143084633d2220c7e707a22302211c49d084619f432c8441092211948df44418cb2108c1988440893b108c232833102860014612977b11924304a278c48892315ac34c4441800a5e9c613442386620e421cec6790c123b4a1ccc14301ea001434688be8287050c623805301ea050c211943f07325edc4628d02873303d421188c5028633f40a18d030cae001407a842300a60e64a1f8915218254f4642839d1972111448b88b308ba49c43f1814518ce106c66a8441146e2fb21cec8c502ea1a4466a845d24e2519c9248cfd073a08241968bec888311cc1fe825f01a23ae4b1844238286107619a8d0e82c70ff40b1439980a6050c5c343778c1227620a1c0f506ee231402980f506620ddc2118b4f08ca1a3442393eb028605d41cc88c92182551c20e4399800a5dec19e8c2c86ef0cc4211805306ee19f41cc88c92182551cbdb8c52873319f4987800507310dde5a3865706ed108e1988053122a24844678b4f21821194aa38331000a5dec613441d8c1227644628d368287050c8ee853b132d0fce2358c84873b19f40af818506aa05d21ccd7b718510db62b5836c872f001459f945516cd03d607a8b0319fa515462340f580a64aa432d839701ea2d3a1cbd2a9270a4aa40299455173105be32d977481c7038c0b7944482e707bc0b9439180a62d3a155c82b19dd0a06aa0913e82ff463c2a1882d2f3905ce33586530a0635720a3c61d0b021a240bf85f7245e1c940f5916f0a020aacae6405380a605cc14081471c1237f406689af2001051e140805302ea05cc344817f245e18742c085f703d619b42f483911caa459403880a3028d0e46344817f245e07ac30e85810bee19b42f4872510161b3c28380a328c10a060b982811c12014c1408dfd13a10a06029817528d605cc029828102e9014e0b993e900a509f62b58c50821b222c48b977480a7014c0868dea80a7043433c805304fa0e1e32d800518a230bc1b6c8df0d3109f656980538cf2514c13e84711b02014a086c05302e61ddc0864369800a30ba13ec33116050436314827c80a7014c9f4817280a70da4238812300a619e4086436980a619e42e381730d1a04340be9463108e3d6c3148fed0b9617347e9802b06cf1c9493b432ba8a207da029c5c70716014a171cf752102172c83142818d1205fc30e85810bee48744a295cc82e70a040b98c9f063a318214bcd03067a34fa147c56b0afd05ce0b98005006b124423b81eb283a19d42a4845d026637c4164843b26e6268401a428182e60a041478173050216aca0e811d052e038430186790cae37ac165c26b0d250a5e2be86030cf2195c0028deb0d26245c47b847703d6507433a9477222e152422e811d026637c42d082c90fc610ec70090b12a7e00d2147c86528c10a0632b8173000a19cc14782970b8e37f4a2f946b050242744588c4719fa109c66a87e7088a1594856834307a21a4c08e91ee852f0a3c0b985ab13725c7424880e10cae507408e8297122e1a4c2b78565255634da14bc8f721c10a3eba6849102e509ae94290e08307588444589170c1e18dc50440e58fce03920b9c18302e63184a2a8d2a83072c6c0b9c17304d600140c1888b122e466c1408657052e05d44d7828f08a20e4a14bcdfd24850a3e00281831116245c8cd8c0b19d10a0665c8dfd199109ae0b98657000a060c445891712de098e1988c58830758846f18c2e82e705cc5818dfd1ef2014c58f4173830605cc2318ae084130ff4a134183800a4aa45778b030cae600c4dc8b150d2e246442c84512c0a504459287e719222b220b9c0e1087e491432b83e314d504d64008af682470fecbeb40e587a2447202cc65923bd009e3ff8ab480432b64635400586a2008407080050012016455f80e50b8e48fa002c351004203940028609024500161a8800900b2366409a8abf0042001407285c70cb6009c18d8691159904d60048059080237a421797d6821b043461c412386a20084b6e800480b3008402c8009285a27b41a880e5000a171c58a867901c21a5c48a90c11b51016632d81f106a2008407285c701c2001402c8b9b051e375a02cc65b0cf260dc2e380592db9009e578869115f900860138021214e0022086cced0ffe2bda07dd26f1a5503d6bd38c58812f0304104402f868a) (ReplayFast.packedGroup 6 0x1a6206cc0211382466c05bc921119e0084057807f0baa2e1c19b853516761c4c5b740af81b201fc057811f016e27041cb816e816f05bcc119783004202da0b7cae1270a321208fc0af01b201fc1c3811f02de0e5e42097830a4a44220b7c175073e149208fc07f015e0e1c010811f2f0605ba1c3c0af01b201fc4e0982302df516c8608915064e03ee0b78b02815f036403f80fb015e297c2508615072e37ca057c0210e8638244e08397015e3234642865907390ce601c84a681f7516c86088c90a3a036403f80fb023e5e0c140d0b70f7d03ee01087431c125cec65f930f19e9036603f80d901f65e0c3df8a572f060e5c4e0805b2e3a5b740578ae10a76321207dc07f01b25e0c3bb90b10fc603ec010839721ca4c9432b87da81f70e5c4e0805b29fa0474373971d01f5036608f80d90042270414080af070e0ce464f428180422704b90870c81b3036408fc2e7150e147452f40d98cea14942d5867d20565c7434b8921119e5b74395407f80fe2e8c03f832916bd035619d8b3a81571a344c4407f88d632a43aa846b0e7a32a43a38c9f0ade2694057867d050218c432d8ae10e86297c30581670d36245448c90c111fa22141f480ab239217642eb868b0376036406a87fd097601fc08f88e285031cf42358ca90e8e327c335856f015e19f434c8915122e2484860888b119e182465691c914be0084395878305022b823a3c7470eab270419a8c208e8f02bc2b7867d0cae1a6448b888b2c422b8485b80af004215fc52f446b88d61cf419487470cb6195c5928d3f0e862a7c30a926f1a6d1d1e23581451a6d1d0e4b580208e7b1cf429280af05ce19f46468ca914be328c6fd89171242222c46790f715c219d4395c0af0a6a321470492c30e56327a39ec51d0652349a395c11d03011c4e6be80ce8e23430c95e470d8c125b7219cc60306711b9e32b919b0afa180c9ed46e5a2920082371d0b700410bd617a95cc8a2712a428946dd9e4e3cb4a7c840a8db70cf41988c5e8da3195c21f97370a46245c20d88b32d5d09ae41481748303195c13597b682ef0ff40bb9127030250da292c86900b60082140c4472b6607e408e80a90c52550c14085251fa918d62b288868aaf078c33c80dd028a02ac27e8557084217444364513a0ca18d428987e3023a530a360c2c318811a564e080208d271e244e6468b8c161d52338d01b2c4109f6b349393086209f231ccc672a8e335231bcb030bc6340a319c135163d1876a20962118c1183e33796c88bfb3c3c76385d31e0917c67878f0b0b923c122f7c067032d17ae23485e7888e49322f2cfc3282a00922f1c6033009177e2149766851f0a3c5a745dd8afa182450445db941e170c43d45cf900233522e1c12502562bea2d3cef50b3f2c0c4ae8ab48aff19e4b9b86570fce4a14b4c45638a76287205bc2e7150e182450e80b714a90e7621f839c8a7b10fc29e4559922e507447b948a8aa70b9c54f4549ac42346a29ec463073914ee223865b073914de87689408a6b3ad4bbd453387ee1b92297c779186505ce0b98d5c861b0fdc18645298cf64b1a289c60d251d143e23994228897112c56144db886a2dc2096c649025912ce21f8f928943068452e449d8cbe57021f9c44f0e190f163649134872f11941f9439183da292a04ac1eb01290d860578c6c805b06840164355817a264a001c50900050b9e0d082e6863f186c3ce427d88b65a7a096c6430a25048622d853281eb07b490d40e38e4a49fa055c67906a9009e0e1899e80430d8433e80f50042009c704827d01ea5e0c18f802100a6009c00280ab185e038c33e865b2bf21a6448b888b18ca28a4ad940e38cb6001459f8b451692111c540896e81570014013802100a60c7c32d9775122e222c5a785090b1e1824617899918b256cc7fa80e3095218a408e812d024202a405588550502170446c882d0942417a1b0c02707210c7e01380f500423824569402786c2009c18f867d1bd6514a1b0c0f52f060c7c36e831f004e19f43ff431f86c20c7a1c3cb0d0a3a2b8218fc31f01ea00843368841281e1d9422888390fde1fa415487330c52009c704867d161a2c4c32c80b501ba3ec21b0c31f2f0603d218fc02101ea11447048b25063e2b847049411065e2b22013c0210c52009c07a800508a221043368839281e1fa41e28733070e10141b080910e52177c15f438781ea00847048053004e5e0c80380cd10820e5c3368451000a4fcc753828f84662cea013c0f500423824029828f01ea00840298b931c12009a147cab328aa2e5a0e6c8bb0e8213e2010c1cd18c200841478657039a03d4002845110825e0c24e81e9283a445cb3997dd27d638041c98d5f2bf64c04136843b08be590430796dd1f4a00ac60a901086d315aca28427d95a609f41c34021839a31ac3078369093a03d4227828f039a1f9c33e865701ea0084a0897b71e662ed21b4c1cd06d112760e68369030607345694339888e0ce2248c56f28a100860108c20851f0e440e6c49101ea0a3c0e68053000a1b1442097832ce658144328b9d1f2a3b9c06d80af04662ef2248c28f01ea113c0e6831d09223274a08832d1809124607a81cd051e0c742278c9f28220cbc603428f839a03d4029849d09225e0c33e8b1b051e514a248c053039a127433e8490893b2abca2a8b9089232c6c3ff8d3e839b)))) (q (q (ReplayFast.packedGroup 6 0x29bc19e8a9f06421572180c67500fe2a1c32c852513c215ac34c891711ce16ac018868d14f6448ca0e9605151e15e40548a9f27c6128c3a98609216216cc7ea4145828a01fc018841f14aa0c041988a7a860301fc0188145083e2954bc18335153d0346237867307f2097c15a82b708fa03446f78807140a0aec27284eb06221d1434e414580fe14942d58a870cb219f42b58699122a245c89686590aae2a3a086d697222604346c5826704d200348b690af264101fe03f8031004201540a290b7171d051603f80310042015434a86590cf215ac34c891910b205145c38921119e11640f486750602007c7748b090dfa02e419b817916762df46318e4316dd0c0603f80310042015434a86590cf215ac34c891910b205145c38183867a2e8a0a2c02100aa501c70489d316de2e740728b7c80ff1b8c03f86590042116434a803120563824307877f19ea02e40a2869119b50516010845903d205e4919407f828a01fcbd386950d2200c40f4802108b22c2405c801f0cea3ba437e8ce102f30b0c2399173097204320a2c07f2f4e2d82070ccf519aa15ac52d407f81c201fa086c2c308e645cc889826902f2143417640e183c61a540a2856501ba25bc21084692e2a245407084fd19ea274c66d40e1a25a19e443b85d10b6101fe018807f2c0a33f203fc07f1c1233f203fc6750d2a0084018868d1bd615e467e8d2b0c06440c96181cf1fa901663bc8ee905865a5cb094031821a060c2508301030600c403f80e115c2325c654865b00b10c060c1810d00620b9c85b8c2109422962086c10d030600c403f80e115c20c0464b410d821a0e1c0c182e7006201fc0708c85192e10fc1f085651b0e245c49088b3119e259c20d87bf140e5ab4a7e4397867a32a21c3c03106db2674654418383061a540188a5e830700c42e3818314be00c4010844d1305060e1c3818306da00c452f802100622b8403f80e10cb6325c4b78917111643dc6468ff50152347a1c3c36d006232a452f8c8515c2325c010865b0ed242ca0c1c18306db00c41b686e514bd0db6018807f01c2327c1b4c657233615f43018558830700c403f80e1193e177457040af9bfa0fca02cc81328f100c601882e700b25e0c03f803100b202bc0c180e1245a0da4bc9922d05ce07ac48a8917225a222ca3c8b25248a2c4c58f80df0d121a4c8b743699dea4b820fac3f91591060e17397830f5e0b9a057c05900620b9cbc1807f01c200c402c835103420b9c05781811382295c42e818312de184434d4183922a245c896888b030651e431d8b2516261e2429441838306295c0d0888b11ee51e458d972528e9060677a857f163502be2388673089e449496188d125f9016602c80af06d206040fa436980620b9c1cf8174830302bc02c803105ce34bc3df40af806201fc0708369030202ba1b4c05900620b9c03f836902ea07ac344868d22de211c2818e0127d627a429389972d1a16cc35c836a86d300c403f80e1063615a419e88cd1a6e23ac868431b8652343a02cc10d00b207d6018807f01c23bd41938b02830704ac0928b1a83033bd409acb0301f70cf4592405980b200c4173807f01c2117493887e301f60364086c9c10f7d03ee6818d2b08c610fc31a40d982561b9a02cc03100fe038414b8059015f27043e7405982560b9c37389710f9d00c6018805901b203ec0868a7b08c6157453d807f01c21a346b488470ac602ba086c03100b2036496540fb8062016406c8a1d00fe03840c18a9481b30c9c06c80fb00fe11c4a8c80213092270407087832a8602a409a865b021a3fd209ac323159103ee01089c100fe03843468b030cb61e0c6b4884701f6245c44592b51fe9036603f80e101b201fc010984914ae270433c805b01c243c4bc1971d0fc61a5c48c8859026a178c6038c911a7d04d65648c911649036601089c112e218da02cc03100fe038402c816f0042270429e807f01c200c40b7813501b105be02c8525143a2a1c4f0836c826b01fc0708021138219e408f807f004261246f5805901c21a34c11813501e615e41fd8fdb1f560f9c609878917fd04d603f802113821494070880d2eea00ac48b81351116111c6b39266823f2c0cb938cf50cb60da47fa40d98a4a00c403f80e101b22a5450e8a8713c239342b5867081b301fc07080211382014c226930300fe00844e080e1016f19e452b85252e3a203434b802b122e04d444584471ace1522029c6791606340cb93812f0c0607d2018c0310dca014c19392d514f5014e03f80310dca14942d58679150e19642b58699122a44b41938a7b151e40c44fd8552806301fc018832701c20d4485b805314f6596c8c690bd258100c603f80e10a4a40ac2d5853d205614942d586791bd61a6448b88f7122a44b405b85250b5601fc0708351222e507408e80d90baa014c01840d99bd619e403f80e10d1a03cc2bc8fdb030234fc3c48d2a816f14942d5902b14f6340c67a8cfd0cea507401086030afa40c408e85a11fe2343a057c39f153101fe03f80af16bd01fe06c80af00fe02dc51784a1169e0c6c5c340d9804202de4e080b7015e01fc55a80d9171e5e0c1938b8681b3196c33c856b064e1a645c38915122e608c44588e7173a1d745cc40b7815e02dc51782e700fe12845c390b72dd102de0578021138219e406c8b9d0e862e3c32c856b016e) (q (ReplayFast.packedGroup 6 0x29ea055c00300fe025e30a8a1c80ff182434a40638c5a3cb2016c003005a018c055807f01b2000c4e08ef51bae479c0b78a6f123243c41e8850a80ff00b403180ab0cb601fc04b833114aa4e1c61c40ab8cb600c4010869500b619e46eb89171242222c4678ff5015202ac88f880d0f0643dc933802a815700c432d8ff501522c240019779023e390caa78cda80c700b40018063015602dc06cc0d92052128442e40d98cb6000c0b78a552f062a3416b40b7800600c44e080531dea05ba055c07f012e02ac0ba946b270a0a4a055c6791dea516452a407f800600c44e08ef502de29ec9c297790fb228ba031c031005a00844b280310042196c34a8dd7122e222c7fa80a9161219e40019779023e43dc919402d805a19b40018063143a0b9c05584a100fe2c4457b83e90d360d0c48b8919116621640578ad3088a02dc068c1bb163d02de34d891910b2221448a88fd05ce19e428940af85ce27048e290f08157000c0318a1d16060cf459292a905ce000c01889c10fb2167a03fc003005a018c50e82e700621284592812900a7114402940638006008434a80ab122a248403f90c1119e2bdc721932716062ad4c11984900c62c92055c00324821a6a03fc07f0042000c0188337067a2b245928b3d2d2e464425c407f8062008400189651605018e19d8ac880a70b0cb3f96a0805b000c52b8053087e00b403186951382495403f80af1116232c72181d914dd01fe0018af708c249142914063887e000c52b867901561184951402d80a611e40018a57005a27040ba946b255202bc44589170d2e19f4149402d80a611e4001868d005a055c0318b1b143a04ac2d383e10db9018e77a8062805b000c52b86790d2e245c4458053005a00c4010845b05861e0c03f90bf1fe901fe0108d690006295c33c86971242233c01897810fb24c3c55a4053800600b4029807f1382025cbc180b71116245c42e869a816f00b4029807f0d2a270404b9783000602bc58d8a1d15ee2b4c588869b122e22cc79b409780062c0c62388b128b101fe0018a570cf202ac34b8915122e2464860888b10b24c9c9af818100fe11440188021058643c43c1961301ca61245ce40538006295c01680531382025c44589170d2e1a6c458978310b9025e01680531382000c9af9783012e02be4e0800314ae187204bc0030315014e0018a570062171c33c8697122e222c9af818100a601fe50e80638bba2a52029c45100420b0c878878328ce584c03192491a5a1fd2016c0032e420b9c018816f00421a5433c86971242233c01680531c8602ac03f8b09003e011419b91d9229e025a055c00315ee1774672409780062b242ee8c0680ff1a34485402d80060b9c0b786950042116c98180b6800700c403f8097000600b405582e70d9a0cc461740ab800601fc0168cb900fe128404bc00300fe00b41738031199a107c19a8c2e800701fc016803105ce02ac36686c508ba49c43bb87a10342000c0a2803100fe0b9c05581a108ba49c43f186cd031202bc87280d9012e1a6c2b28262812f01fc17380ab01a2117493887e300621b34057843f07c219cc48b89211166233c23d81d908363954b5780e9023a025a06cc3e1173a0c5c09586d081a3117403f82e7015649c43f1802d00621b3436287770f4202bc0d080030b56182c06c8a3b0fd212e406840d981b20b2a055c07f05ce48b4057847901550ce619e833118d50c0619e8c1283b300b40ec418980fe0624057895d0b560c041cf82e6860302bc03f867d07c210fca4a88cd11d65cdc01882e703121b34165c33118c10626165807f015e0f8421f867d08ca5b7c069895d0b5601fc17380312bca02bc1f08479005a0684346884724ba3ee420595e303120daa165c0af00fe19f41f0843f292a233447597371a7e0e64bc94241916606ea04bc083012d06eeaf1968b2b99051651d87e909721854068d41d0b66163c46d8f8d1fca0ce47f340af80fe02bc2508ed700fe02bc17381a1164200c43668c470d36245c45980d119aa090479b85ab073e340a068c07f034202bc1738b2107d2117493887e30d36246442c88270fee00c43668c47006211cc34d8919110a245c459844500fe507408e832d06ba06ec5f683411bb102be165922d01a200c403f82e7083e05142d580af06023cf45d1430180fe0c044f98cec860301fcbc9803100fe0b9c20f891521825fac19a8c38828b171c4068145045233b20a2c03100fe0b9c20f85c7066a203493c802a81a305142d580af00fe00b401882e7083e1b141808c6b1746185433e869b122a4304068832d18250c060a285ab015e01fc01882e7083e3cf433e807f005a00c4173841f0d8a5e4c19d89152182034448f414580fe182c34d8919110a245486082e700620da41f4857f1a7e05145d1830123910da603f803105ce107c1c38369028a3cf21b4c07f00620b9c20f8369066a31821c3c07f0c161a6c48c8885122a43048e483e9060303f4345424199aa01fc1738673005a19e4305816b0d36245448c88fd110a216428982408597343c2b7807f01560b9a0a2c44f13a901fe180807f0062107c52a8331060201fc0a28a2f0012299c0188a7b224a51dca0e9605015e2a3405d811d0b560eec2a88609059626a409d8a9486030c0403f8a870cb214944f0856b0d3224844678145145e002453380311c86) (ReplayFast.packedGroup 6 0x25fa09fc62b045503060608023006a04c69cb8133027e11bc70481311086380cbc693f9276e4dfc4a19142818303040bb8163006a008c67393c70525058e0bb83e3087e171c01a80c102c620349f493c7222e00b441f95fb1c02519c89d883f0d0200ac60c90dc82ef058c2e785c702df20340154163804600d406084730cd207a422e93e9278e00b441f8d7b0516380460493ea8183058c06080350046339c0c1839b067a33b20b1c0c1006a008c6738b8727d233542208d0281834fa401a93a7033e2e8c0cf80c1006a4e9c0b7941d222e1b1408e8163169e2cec0c08b9c82df008c23993a70cd2171c0f48459058642d48568177023a2e741f187e7038624fc459816f2d5d070e30287e719222cea0cfc0c107c610fc0cf949511924304aa38d36833f0cf4060416f8682574a060d3e91a0605bc3f38605222e00d4a0e81330d8a51dc01185c702c6067c06082670386073c0e58e5917d9070e23995752d9a10d41a6928d1799067e01a86c502c65074099845d004611cc33485c703d253246bd8df11cb622ac18789bf22e6027c94682690b1a194c6f086a105fe17843ca41638046171c18383fd033e030404295752d9a27ac0b1419f8046097c183941d08ba11cc9d386690b8e07a4a648d7b1be2012c72d831922e6027c946858d0ca608247da86a10d460b54278416f806a008c1ab90b51a061f9c2e3817704ce005c0f4847308b20b0c8b98fd12b722f34885816f0fea393c5f6417788e65a5c9158176806b047c00185c7006a27920c5c003182106260018ba0806b274c01a41818fce181445c4171800631a20b7c24d008a04fc4cb4143a7560d6a01ac0230286015401a41438006050c60e414591924304aa38d348287000c01181e908b20b0c5d0900911de1de400f8b090736584c11f80b902f233aa011c023028a507c6378145004605bc7048707283e274c5b79355112e240c0a18cc682df05140118327283e32e20a2c023026b039408fc00319950396001823480a7000c67540238046047c383805306a203941b6411f8006329c029c32700a50396334868703d24fa488b9477107e4f1c4c68e0122fe4faa029c05300464e9c2e3880d0e0e438a029c32700a50346001900880a7008c068800300a64614a0e845d0cea532403f847110824b040e1848281a3000c2e3835b01a2211a070c00301ba036c64940d193a62792057c0032bd1008e05780d100464f1cba640af815e03660018ca681a3008c1cb80af864e008a055c0030d7500b641f983c804700b40558673258604ccaa9802310865e348a18943090d008e0018e091a7a274c01140ab850200b204bc0031a69016e001835a805b00b402d844f01e20d442e39117283a51dc0998097108259cc2ea8393048e57ec0cf8cad1dd63b3c0558171051d02ae61c823317bd025e0788cad012e210c7734097800603cc2bc8d471e1a329a02dc0f1222e4fa4054805b00fe20fc9f58753170e340c67a8cad0afa19742b08d8f2de501fe0018d0c80b703c433f8b87190a340c67a8d0f195a03cc0f1837f0afa197427e902f1b1a230a016c02d00a633f422785c7222e210443297472bf60e4c0cf8cad173233840b88ece80a7175400193c71a1900b60168cfd1c120d444d380338006595a018c00319f100b601691491a5500b667e89d3173211046704023800633ac2208ba08013210400440218cea3ba41908d5f012900268b8827c800b0b0c2298bf300660baa001c003004200b401880050012303c161847703d6114c5744009812e014c230807f0886196c01080090d2a19e4002805b00620b0ca03868d00465dd4b8e89171b96222c1e981f928560c02029c09700fe0084002800900620b0c01680530d2a501c3468ced248e0ddc7f58cda812f008400280090062501c161805b005a014c8bd869480ff00840048031280e000c09a405388a64d22016c021000a002401894070d1a1a5433c805b005a196c0298533248e35544068b092e3a00ac054869710ce173a029c02d0cb6008400486950cf200c4a038053171e2e1c2b5926c80a700840028193005a196c0108005001200c4a03869506164e14070402d8042002434a8005000600c455a85330d222bda010c07f0042000c029802d15de32e4533865b08860b9c661867b0aca51544b7872d185e245c663877b11164ad40fc4021804201fe02996050061008603f865b00a600c4010802d1972330c4b7891711165ccc0548b0880a702ac04b807f0cb600b40188ccd14ce03442b782e70d360b5c48c8c2f10b2014c0578cb0815700b404b86950042016c226930325b5025e01680ab012e034630a8a66812f1a5433c802100fe196c0168ccd0922025a055c07f005a02ac32d8ccd14ce15bc17382d72ef230ba055c07f005a008434a8dd7122e222c04bccb92a9e5de465f407f80062bbc016c07f015600c4237802d1b02025c22390e50c1203444e080d8812f000c04b40d981b219ec8d940d98cb6000c06c95e3023a217419540d998ca1ffc54b40d180060b9c0b7407f80fe00b205bc7ef097102ae01680ab01a2196c05b8ef528f2270444588cb122e076492140b7816e1a544e0878c81a3000c57b8b03068610fc72183cb119622cc03f9725143a0b9c30580d0815700b430a80ab016e1a5454c946b145d02de304802c815700b4055807f270a))) (q (ReplayFast.packedGroup 6 0x14c41ad86030fa6211421985148c07617c2198c1286b7192c32791ad09c212e42fb880d2a1508160ef87530ca2191429f820509ce56a2102c1df040a1d4c32886450a7e15c428a426daee6030c0ef8753087210b417681ed03d2193c17b962d263e09340a9826d306a1b641ad86a514190d6e0ef8d971b3a0d6c6a7452783de07ac07681e92eb6537228ac1eb097612846a4849084db374c136800b092d1086a6d849705e508565ea8bf1042a2cc2179c439085a077c3a994e884e710b4237847f080a10040ef875303da07bc3c58439085a07a40698991004a01bc038826d04e60bb48fc94dc84e710141fd8401079207b40f7878b085a07ac237927b0c4618ac0c484850cf226ba136cdd32c4e0816a708d63050a355a055c44f2f06210405582731c121d32055c0ab12fa1032055c44f0cea210441d876510725e0c10283fb222e2194afd946704da1e7c17980aa84e7113c33a8839272e0e5402197472cb6250c01186b10d0a16aa0c6c68f2695045e6dc869113f61c1c1cc8707084242dc0b887070b56008c0c692c108e2087c08b863b0a5218fc891809b01de01bcbcc80f3023e0fa47d983f9065e062a08bc421216e06349608471043e18fc8918273008616ac0118707089e276c28a96552be2045c09c8303242618b434691530a4e0cd43014421831a4b04238821f0c7e448c1398043089e532421085150586045a210c70708e2087c22792c10c7e532489190bd084106362d5802308e2113c0f4818d120a3ca431f91232586010c2a8809d0876079c23f46918e0e033a346ce590315045e238844f03d21a3410f811708751a36238844f0c7e3a0c9614421818a0eec2bc868d0792440c210468d818a11c489383bb0af202e405f88050d1a3eac06992c12e225174bef468d818a0eec2bc8edb01d21086079863b1fb50eee68984210ac20eea345c343024a59d20bec07f01ca0f8c08f408b88e6097c0be8d7f2c6e472c1a680e727f6022c25c467d8e7e0af230ac6f10dee1f4a23dc60b0c2a11ea33dd087210a1eb43da90a08cf3129ca0b84908ce710a4acb46718796462c01845e3a376241c2f1465b9fc6172c7e54659834207c4b38465788865492001c003162d18ee00196448c6f000c8ac4635800656ba318c00314210f3600183cc8c4f000cb69461d8006597230bc0032ccd185600196428c23000c536460f8006436a305c00329cd18260018a2c8c07000c52845e580062d6a2f1c0030c2d17760018c748bb3000c57a45d7800632ba2e8c00319b117060018cd08b63000c54945a78006338a2d0c00319fd167e0018c9a8aff000c69e456f8006350a2b5c003156115a60018b8c8acb000c5bc456380062daa2aec003170515660018a768aaf000c6794553800630aa2a4c003197914f60018a648a77000c6624535800632da294c0031539149e0018a9a8a4b000c50c4523800630d228ec0031695144e0018c548a1b000c627450b8006317225dc0031481129e0018bce8947000c5d844a180062cda248c00317b5120e0018be888fb000c57f447980062c2a235c00315d5114e0018c02888b000c562444180062fd2210c0031a6510760018cdc8807000c5fd43f38006322a1f3c00315b90f4e0018c928797000c64043bb8006348a1cec00317290e660018d46872f000c692439388925d621c3cab5163e5d7c50e43778c4a17021b6c07500ce13ca1b4c06529a10d6e3d897ce859f0b3c722422184423ee21abc60725310d1e79a8f5b0346391219fce451b9e3fb219cc09b2cdd0cae7a880eb1db90c5e33490d503f10bfe30f868513750b9e502831485af184c55142cb8d02059c3038e771b12205c96f428f8de652fa145c7051d1d09f6213931a83a7000c67583d1199505060789198819f000c4f24085806a008c20180cf028216ac1a3940b1fa202e48938fc3010a074a0edc0031f5a38e47a481db03562842123c66925b908fe03892d880373d3400d802a846b000c59142338952549c41685ba84570c4c3ba41f9804616ac0fc8685006a18845f3820986720822108d7db005652b440c80fd1c7d082620e8c4683f300d40e7c1cf00fd076600194f6828b000c0a241cf800655420e1c003261905165d086391a6904ce0018c4281c7084408081091c3100d601a8fb7004616ac6fe845903d204cc161846f2822274c9db81cf0d82070c0a287b9220e0bb407197af0875070e23781e90876189ca0e41458d861b2419f4133828a073c0e180351f6e42dc01185ab1c12274c54484b50baa507488b8e0d026602e4893878b25a105160e780351f6e008c2d58dfd30c63ffc21781450bc9070e01a8fb7004616ac6fe81cf01c604cc0e18023147e16aa0e7c0230c4616aa0e1c025028b03c45ab40e39fa211648568201238e4a0202ac0032a2d00d601185ab006a0d5c22c86691fa242dc10290b50d0a188437d92cd002a008c2d581e90a0e28fc260808701c613d46f78590806b00d403f805500062e840a1c003199604c60018145261d00d601185ab00fe04c401a8188826323bca0e8133222e449c22c820528d6493a060c003028500d6b5880c12182232401a40c18006551ca9e8c92806b000c9878cca8047000c011941f0469008e0118035026203020cfc62b2da9030601a80c1030320fc09f40c1818232e419e8ccc82ef0cdc18041638d0e) (q (ReplayFast.packedGroup 6 0x74c30e96b1012e084c926889504820e5a0a2c0dd012d02ae1c587a105ee09dc39f825f1d323a3438582570f362494bf1926b1d1637fc7484021908a04fa00cc65f2cf1002600c8529073200840a280ab00120e64010814501ca02ac01a877908b60f343078b09003e0b0c054952f2d020114619961323b2166c774845f0caa1b8cbb28337088905360a38535088611aa0a3c43f088e11f2055c13301ca051c286855301562b4c291845110824bc428e84690bce144a0a3c32d01ca128c22084790156111422888410922129c97884a108d2179c20140ab90825f740558486828b00841cc814502870cdc0c540218732008409881430fb205c41988145af0601fa0a1c2c12f06039406781470dca1b8a098c39900425e0c07281f90eee05340ec81450fc65af4072807f041a007c1188143042204c42b241438286158a108c4b321ce390a106d1f9285e0b6c0b8414581ca5e0c938843d00fe11ec46490c1028907662b980912e2105361cc80212f060386372807e80af038402b85e481bf05f47dc402187320b04010405781be0e72010c39900ae0394b39814d041a2c240ec80210422182c198851d0a1a144c2f38ad2842315742ab80310bd611f20a6c3992ce60534106c20d00fd05361cc80cd0ef2116ca97805723a6053495e8b3d019e0a8415682af06265c443e084b9106e1f543118210829b59cc0a6952f23a605f476a80fd012238e20a6c14d161203c40489704829b59cc0be814c858359cc2f1414d819a02d47474057829a015c1a881f900fe05f430b83972a1208d2106c61702fa0e5c193950907cd053602b817d01ca175c2a4853503f21184a84846a80af1144880401980ae08341cc8019039e01fc19b832705b205342b285dd0582124216cc0e50ac60d8425382c185b2007a0a6c4610ef2116c1608231029a15ac22283e705b308f48ae80ce858311843bc801f05de0f9c05488d4829b0d0c1e78447084a0b0421640198032073a010c5350662154a00cc6751dd21f8c00c814d05b20084a0e42d981ca0d820a6c3510cea3ba40d0941d222e033c16c8021217a596c2d9814c803315742b2860b283a039408e85630032439c4b34359814a10ea16cc17d283a068420582d902ea02bc40685b50c1a414a16cd4770d1225cc8c6821c83b3170419885228267076409940b5a6d202d42864057873221040728399041a015c2ea883730421f8c32a82d92cd615ac2b18e4713fd0b661cc80570baa11440d084870792608c0ab88370fc65e0cb0287790ba2175c2ec85dd21ee0494223888d116a0d8c11882ef2a5e10748f480df1d7d015e02b820d08720e64b0283d280af0e64bc183590ba2175c291805721ee19840928447111e223447488b5083a4e243a99795090e1f8c1e482d906c50d660f883992f060d642a9850d21ee4da4330888f111a23a445a89ff0fc65e543a993890a250d6608f844907325e0c0f880b5019a11440d08343079e04940f9888d116a0d743f188390cda0d621e9c51d063a1792106c3990e8658141e9874501ca187402980e1023e18d41068343079e57621e9c3d30e8b059402943d380a611a43a2820d18ce036c1e947459132216c04b97830d0603741cb80d92cee0c7439f87872b6a05c23a1c74301ca05f40d092e48e87082c3a187450b82182c07285d712ce2324860954708391d1603f80e5023e10fcb5889b48e8721041cc473d886a573a396c0e50dc5146e27e85610a351cae6c891e68e2b064c6a24713849e0ada349c16702d62dd220bc693082e335a386d0c7173d1b0e36197ba8e0f0c3c86c83128e0b5f547c346fbafaa3e3c14d8f868bb711cc457447986620b4409940b5816a02c423c45c38bb6170c571468b999a049434546f78dee1bec7ae81ab1c911bee0d681b51c551bde7af900f0352392a373c61917965ad49da446380fe118c06c436186c20c9c29a43f38aae0c9c1f9453b824e14ea2f1d42d03f1165e2cb85e28dcb0c9c06c46e38a6a11f42e08c0b0b411b763be88ac8da30fd4bf846cd9ec639940d590428d931d2c2a2437f86fe343a363cfe71c8206ac7ab46c18c824cb235cc4110d711aee1f792b28d73494436544958f021252352c3df2422298a34dc86320811a662e485cb1ef91a5e406802b0d2b035c6064693882e05945c541b1a44a1a4c0d181b11ea11a4e71e81a71c511a4664687891a290dfe1bf8c848abf157c67e46438c864aba346d281283119e630686788d1733340958b188cf31fe431788508c9f16042c481588c771a143108d788c07199c95c45a38f1233822bdc5cf1a1115d633386ae8a4f17b436386528a2b110c9d444978c0e125a284c6630b45125e1f0812b2df500be1fa802e8873045c11a442d824a5944345435b9e4e38e4b0a961c84e71b2c71481af1e3d06ce139857b036a06cc71042739c5a3d940d88f20815b45540564029805253720c9c16702d62dea014c273032626440f681e903de0094bad81df0ea610e421682ed0476054ca97806f00ca01c4014426d8aea1f4a014c1df0ea610e421682ed04ee440c15780290a625d12014c5091b26354c6d98db71b76617c6e380290e2a5cb2102cd931aa6068c6d04193885a11bc23f81df0ea609cc21c81ed085a11bc29381932ee60bb406191691262125c5e6806d00de01c41368f15048a24c40ef8753040a) (ReplayFast.packedGroup 6 0x47541c197412a1506de9a6939128f613ca0cfc6710ab905ce254823302e616ec28080872175060613e914082c71f548f940ff8d6a142426f864725ad00862c580ff004210040e397a307f607440e588432f1a18ec3338e03033e1ad40ee946726fe4554abb93b701e20bec95240ff810606042c540fb8d0e2f9a041c08d0b16020c0b180a18b3a185a041c0a10b1607440e381cb0c3a03ec35282ff0c6a171c1e481a101fe020c5c38b2b066e2cc4a848aa082ef2aa40598b7e81ff03fc066817681431a9407d858b038e07440e58175014200ac00d869909a6133436085750c7e1a1c2de929b036e0fdca338814836f1a5c3978ba28143162c05093a7101902860e8867901422032052c1ef03da1e2a050c58b03a206dc05280a10cce1ac2050c3ab038e4a5c07d81cb0c8e02820dbc3ab252e03ec2c581c703a2072c26f86c1014310243c5922b0d6e03c40508310814b0eac0e881c70d4a05d43059297010e03ec2c581cb09de1a8c354922b014a5cbc3698489105a1e2c7a286b723a61aec0db85cb1f3a561413f8b38836f3d5c7438f471e9606dc7aa46bb9f763a4c7cc8fcd036e3f3a35bd4f32dd502961d583a5252e03ec05293ff23620c4cb7540a5838e072c204878b03de194c05180a50632574c3ba46a58b16071c0e884d909d61b04c06817500361b0c93241779d0a3a5c74c85971d2103ee2c581810c3a05dc581861d01f605de0bb83c912822324860954716c105de0bb8d0e8cf3134c26684d91b8905de0bb8175038e07445f68679003600ac26c872f0d333f8c2e68f528cf32fb40bb808d252e203436183f7049a49948d441778c3a162c1e4865b0cf205dc581467985fe01ec33c8cf519fa1a3605980dd0ac2042c43788712182222c247c48f289d1a2634286b5240a134caa5467988ca0bfc4a0950911924304aa38d148cb71a1490146358d0a137c26686348cab3abc75885cb1d11020e04680870396020c4ef878b03de071c0e8866708b6506484484d30bf518d636085f688135be495b84088c3b0c5c2c546178c2e15bc1948bb88c2f15bc5f5458b8b160fec30ac14300fd182e32d8f528b1701f42b2c18b015e0cb40b8407d81ca102202cc07d00b114e62c585388a3b14742b24491a2be1242301c6210d1917ae1618d7a8bcb10fc50745dd8d0a1b9a26dc1a124a110a621484da825b1944096453b8cda14ea147c71d051d0f1636783c487cb0f9407245d99aca03922ebc60301c912862509750863f116c18f45c388e640b21f5c1a124b90f863c1883087ab0fac1f083d5178d0f7e1ef86a51471170633491d1007a434a251c4a30d9916d64d7940f02e9162e34c8f770ba6425a00dc01b302114e67b790670b9a41d211fc74f0ca506be27a84f70ae23562042cf67209a06ac73440618d6e00da026c4c7099a5c040309485009a381c39480770dfe06bc04d8025010a14e4a69823f24b2212c89d423f8b12162c11f89f48a730134a428061035e021429c80770136031431e8dfe810b18c4407808523b10a8639480770d0a44ea0dac2e90f0906be26684c72e21018626384c9290a0a8426685b500c206d40d780e2836b018426384c9290a0a8426686cd021217020d7c011033901862da84c7099213342e184a32e22018400881b5035e3d022e1c4c7099a170cb8845d1820238422e1c10900c301842dac4c7099a5c02030c4c9290a0a84266819d00c216d22e0d4850542133471c45b5802238a22d8c72b1c5915be19b856e8b37166c5d5833117c1166e1968337187515be19d8323190509ce033957b23fe065a0eec6b109be4bba0d9c1dd033a18c20d2c1b3034a09ca0eac1d504ad15ae079837f0af6426a2b2d0550f5a4112291c29f06164942259c5230965155e236840c8a935d7c44b88850a7b18341f781bc836706cc73381a70356389229dc7e926cd128e25181b51c3505ee394817a8a4b12340b389808a3b1ed43d59046835b56b414f41a987e214720d2c1a5035a06a471345238f6a25ea28ec3ef17d5145e7ec87b51fdd12d60808faa89672dcc7eb44a39cde06b471744a18cce0392248c5b724ee0c3a23dc3350676128a23cc1f1019a02d44208ea088d718345c0443f8342170a21cc125024e30a2216c615096910962bd833124f11076756810720950a7e14f83f107da0f6c534429f8d760a7a1f2c45707b320fc49943d180ea4b621e6d1530a51022e1fe808a86c7028c5df435d90d634621a1c54d1f9d0bd6059965285bb5a044fe42d985fa5a0a136c77b04d90b069b48b070162312a0dbc517036d095e0d8863083371b2c0cd82728483059c0b28bd8846f0f64655421182ae076410842139cfa39e42e58e80842318c4793820d841a0fac1f28534841b120c1f084a683b3000c292853d025e16c2001c0030a7611aa0e9d74701ed06ee049806b09dd06de13f823705ba2284497875e815f02bcbc38052815f50b401a405380a602bc06881458f420022057c14503d611c411a81d3026a302c2bf8529001219b405786890b02025c3299569015e0494605857f07a20d0c0dd8883036e01ec040818b03b20e5c28084a905e9076622380b30cc2359c3ab842d111e4484474851a8377111c44588b321ee06ec1cb40af87a215bc057816b0cf1074e6fe80ce828b08d40c48053028a039408f8c0b0afe0e6c2b78343088e))))) (q (q (q (ReplayFast.packedGroup 6 0x324145404f80fa013c0368611017e460c71c86310102120c19e8008817f0394027813305a201b43088011001602fc0d98e8f0516040c27584df09d25ae41ad8faf1f4e3eb4108d6911f0d06ce3089169008606cc31882110d96186c7d040bf8016116405f95a10515013e03e860f02660b0c036861100220bdc10d8ed501fa03e471c8e8f09a613ac274958f007652447d48faf1f5a3d249a5804f0e12172c7cb84bd24725b82008c06d0022184418b807d096a3b5218bc01100fa01b418b916907bd0c5e03680110c2201f4b49401180da004418b83cb29220df21e5c06d081e0f2a1f3c3e71e150f6e1e7810105c70b8c28f85cd0b923daa1e7c423079e17342e98f06879f35d476243cb8022019418b817500da0a7c1e743178cb61a1430f801100da187405082c307960c5c04994912d722edc17589ab25da109c18843178c3a028416180650446050c18b43cb858644a426084bf29225ae417582ef084e4554889401180da0f2c30f8425081e5c441ed84a3033a0044b80442580da18c21e5c06d081e0f2a1fec3fd066e0cec53c43cb87b605d4036829f07950ff653a8a42862f01b4207829f062e3be21efc29f07b63eaa1e7c80d07be3c04080904a879720341ef904a86fb01b414f840f02ea20341ef841c862f01b414f840f079e0f6a098c5711fbe1432036c06d00aa04c432d880c80db015430b806d0aee0f2a036c05505fe1a14036839b2e221b0401085f5062e1364789406d87fa022c03691d306f9108e7848f170b963b321fec055026215dc1fe860302e90ff62e3861687bf035c19b85ce87b75bfc1ed855b2e220e6c21143db82120a7c71c43cf82020f3c1ef855b2d250f3e1be81011daa021c04591d2862f0f3c318855b07b60ff402a831702023b5419c969287fb0e6cb8884232d250f6e1e786310116015418b83db00aa0c5c1be93c701990f6e1fe833706760f6c66943cf83420a7c1e781a10ab65a4c08083dfa2d23b521eacfab079f042471c422388ee5724111423787be0f541ef823717a60f3c5e44237a42208da183c307067a0cdc59c43d38ba238ba098c3d3066e0cec0988d0e87a704c41b1437d80aa04c41cd837d1bca187405082c32d421e0c99b437d81160154098831706fa0cdc5958b3b066e2b2419b8bf708860cdc1e9437d80aa022c1cd8131062e154c2868b8706fa2f8c5f08abd0cb64f1c2b080b3084a2034759437d80aa04c418b8b0300aa022c1cd8131062e143467a8cfd016603742b0837d0d19154e286814307fa0cdc19d81d1170a2c04693868d0ac202cc1bec07b050639fc1be8ea88a1b15c42bb861d01420ff419b833b03a22e145808cd31a4e11a4633924d112a10f447390f50ea60bd21fecbed067a349c5ee8ac716722ff423089b687cf3c142e58ec687a749345ff43cb86c60cdc19d8d0e86c70c045f6414386c60cf419b814286c7074406e83078b162e120e8cbe3067633ea0a1cbfd01ba2ce2098c0550262101442184868263015431d8055028604c42d783628287015431d880c8263345c02a40af8056540c40e881b1fc5015602a8031015e00ca06dc33502e1015601885650062101402a80db01b211bc9be805281b725f40184055806202bc04582f707a60c740e8889500aa2b4c4e9814480ab0c7401880af01ca154c223888b1ace5e0c286403181160e6c01881c300aa183c37287a10aba0f2c06d800908b61de486583fd02fa566476a403181a203940fc8053273a00c409982c30a5d00c60be808b01ca167c098855d0b4214d4a21962108362224860944f006104c60a18131067a0e64198839b21960c1c0b882c307ce453a2cfc0e503f20e6c23e833d06620cdc1cc8ad3088a0b0c004884f21960e441f3c45b0ef21b5a1cdc62b0c46008c11a862b01ca047c31586290c46008c33c817501160f9c33f833d066e0e6470a8453173a4e741cd85a687cf03941b0867f064e0f9c70a859e8cff11f470a85a08cf3188c011862b0c5202bc33c897d00a519e602d8399135e0cd42858ad301ca38542a94363935e121cbc4840508de270a011c0230b5504c607281f901161cb419e813081f70b2416180c6819f1f74404408b819e18ac06780fb01150c6e3318581276a0d8c329408b811619e4587831b190919e6045867923c22f0233cc08b309219e45e2833b195119e61918329182516be952802b0646035a02ac05507320ca41e540cf8116033c06c8327015e01fa067c08b02e20c7406c408b8116033c1cc80d1015e35dc23d40cf88ee517c06785af30924e9c045867182ea2034015857b067a18b64008cec819f11dcbc4847728be4e9c067461d92be0cdc19d832d188916be23b945f274e185c23b9788811758142d7808b08ee517c9d3861782ea2034015857b066e035a2d7c08b08ee517c9d3900b278e033e40684250055022e067808b28c603a4073960502661de44868094819f600c067459d866a0cec5da458b86762cba28cc09b23a6457407744a58122008224fc0f101de01b4bd14001894a127c00085ae8a271c2436f88dd11c244ac49587310ada18b42c7849e8813428c84887a9214910063db8401206e174c82944018b961a6a1fbc44311a50bee71c8fad03563d2213ec67f268106ee0dd84f883db0664249907b308d0776306851883a3462c28941cb8cd2008c9d985aa838f) (q (ReplayFast.packedGroup 6 0x467433b869f0d0a16acb8884ed00ae149496f848c80af015c20481931efd015e3958f808067015c0518033058607a45b4811710860bdc04b878308de2104a0e911726fa044c8938579005206a4adc80710e2e0c5a019c843108200ca051c11701e2015e42188410732045c02b82f7012e036c8f594bb235d015e4218841022e03cc1cc863700ae3b8a00fd1170cea11740f480b901463ba400f80e0814719d442380c08137028c04d9132823f1624c0640d9a072139481940d1ab5a10c43a8837a80c720fc03140b79ee2173483b40b5a6d231240588b0480ff37045aa40638cce358201ad41f0069016602c963b016a0e6423d80b5016e01fc0318c330586036205bc329073102d64be805880ff016408b8235016a01fcbc1847880ff01fc05a847b073102d603f875301ca01644be83990f06045c19d80b480ff619402cc1cf01c20344031866d1dd2464422d80b700b1018e031807f01a1018e23a812301ca045c0ab81d928d60f34031407f803211d46c040558c5618c200cc0e5023e01fc02a85290afe051402a80e5003204ac0fb815728d605d4303806283ef00640a286e50642073a00cc0e506b205f402a814d046a076403f862703ee2e7430480190ac507de29b839303ee07cc317865f0152142c584805703650d6603f81f9283a5a0c1ab8327012d0d5e22e86750eee60a211fc5ad26c50836106823e868332b41e7432d822e013a18bc4f3200a13da0dac6f90369042e0858234860354bcb40819685d71994949429d8cca127c120c0a30136151a116d2e91739088e2a7854b1db1086e2af8cf48423580403a81b0841f13142db83be841b0d6432941fb8c5a35120edc443246d074621c8ad28367400c4a041a3910a11aa085c1250269025e9f58097021621040e7410b8066025e858845d03d2025c3d08009222e02e406c801f803e1bf40bc4097845a0364072803521621f8c22e81e9083e0b0c2378b69223e18c4176834101520eec6c582310f0e062404b8397023e5ac406e83e92cee042c47888f51166226c1af81a3041d06a68aa802883371f54a8a41718b963f520b4c2c308e60c2c233402988de0b0c22691eb2b12362c01496bd21ea0bac1b881688267109c4a341318a96153477f41198cd61502086c003072e039405980550c6204d4092810d1e560b7474a410d8ac2025a05ac4410806129c222813121ed02ae3d0897d0011000e08c80030ae615dc02a8631021a25f4072817108e602ac099804f041a0b0c88991411b165af49a58411051502ae2bb857300060464086897d02e20394b4b80cd016a02aa0b8c05501ca18c41b083f308c608d453e807e828f21049cd410d823225f42bb85730232039400182f900aa051c070810d0266341ca1c842b059217acb5e80ed101e19bc8a88200821b11cc22c82c30219051e2bb8573000604640708475064222aa001c0030f8215dc0a381712c6605120b8c18b064603620a3c0030f8215dcbee814682175ac40858097072e59ec4374147890e4edc0b8832d03160fe402940038f821eec2bb80e10f221e4c02a863101ca20d49f5815700063cd208cc5770289040e274960e81d303f40808e7281cf0464acd40bf88e60b0cadc407d80fa0cc419b8bb480fb2fb41968c46809f004423a804f00fa03a4073832d010202fc30e8bb315a6049c1f88613234a4a64441843d11160f64a1a859a817f039c19b807d00da1af408193c7017d040e03e806d0206199c04a845b0351040e03e93c70ea6039c19d833700da07ac00887830616349c66690f7111e040c0e840e780fa013c036801101ce051c35e8abd03d6199c04a845b06162f24b10888f11d2066c0d4c4291079066e16181eb06165a840cd414781ce01f4027861d1752051c55e80b11bc6223c4748667107e06a45e481fb0cb605d20d4c45707ca20ec0cdcbe10ea60bd45f1414780fa339c03640e786622ed4073807c81d3022c318407d811601f425d83370ab101f60728133009e163c036808b0022083403e8483067a0e6419084450822196203ec0e5066e020406885350642051c23e946b06ae05d2027c06d0116004403e8337009e04cc072855901a20c841068535010211f4092841106b5013e03e832d066e004423a808b009e187461f8a490bb202045d98c2309b610440748ad28287359c098d38f05e9013e03686bd058601f419d83370022022c0f593c708b60c2c1fe804f155a06a4666808101d304941ad407d97da0cc45da807d01cf4f1c180407d80da04cc229848305860cf4297839880db4d6c78c404f8c3a1af405f40118022013c2bb80a10c3a0b0c03e806d0d0e088a036c06d081e0044027806d0aee01f40a1829f1da901f6036840f0022013c2bb80a10c3a01b42b8863100fa066c098847701d2039c002916923b2010cbfb8fa10c3e06720cdc07d0022013c2bb80a10c3a0b0c03686310d7a56f48d891c1060e460c0cd82fb09ce187c7a48e39053a09020cdc06d053d01f6008804f0aee028430e82c300da08dc03e96bd236247048c1813108b24f14893863103b6066c312915082630044098804e80fb01b411b8011009e15dc30e82d101421af423b80e901ce01f2081c8e905e902fe55e833b160101f634385710c62087c03e8fa10c3e3eb405f807b09d6137cb5c835b1f5e08447d340bf8516010c0ce407da306) (ReplayFast.packedGroup 6 0xc4a053c0010cca1c5c0564035929e0002019c80d0ad5004e000866908b242b4000803308b20b0c00984731d06217a009c001014e00d401884110d7a043401984592b42004c1619257046e000435f803508b219a485b8207054618c4adf8085000605ea02dd12700b500ce00080350066454401880a70026099c11b840700ee043435e862501c9043600084590cd242b40008013006a0434005807700e64544327861930190436000885f0002029c009803508b207a400780170b1204ec088810d02d2495a086c0010d0a1c9c39485fe814f029c081d3c70001029e000801304c2097c8fe8031006a116416186bd03d22294205810d0206044c326843b0612029c2c480848227000435e80310206004c12f82610226203430f80010026116412f86bd006209840818113101a1a1401a8669022e57ac2fb41178002004c12f880d0d0a00c40818035081622942f9857509a60bea089c001006a102c45284590cd257ac00080850d0a187c2fc410d800200d4009826123fa1164161842f250e00ca085d3cb000104161b491d28207000401a863081bf3eb47a485cb1f5102ae03592d88067000422c93ca8027000400980350d7a00cc06f80bb0156566c088941c8177187c00040ab80021af420f80df02060004347808901565e6c26684bf017502ae0008685006a19a4055410380021a3c01a958f0126187c0358e7b3019037e00080350062102c4528631278e1af4042c175101a06640428f6910520cf40c940338002004c01893c7006619c2042c57b067a07ea019c0010c3e00040198035002600c420588a5083e18c422c86bd0cd207a40728685010a037c37791fd056a040c0828bcb0b021c64329880b24d204b429d894d02da065400a83e0820b0004342803508b247d4bc582e9216259043eb410380021a1408f81a5276a0562072c1750332203420040df80024f1c01a8669010a1bbcac1824317964632042c0010d0a00d433481e909ea012c5e5979b0a4e00548ab4033800200d400980310816107c31886bd05a219a4019804b0996132425784c7057a4c7c1448037081622940ba8199101a1a5406f80850e164082019c001006a004c018840b114a18c422c86bd05a219a401987030d7e1c6c3928721097e0af40ba819901be133c10396030625037e0d28759010a0a2437b80d70dc23da4736902102d6096a05dc001006a19a434284c1017602ae96680f5243d00ce0008033006a004c018840b114a107c31886bd0cd202ac34284c101764b3407a965a81770004342866903d21dfc2c0853b28e6194c154850506d502ae000803503320bea019c001006a189430f913b002e596a009c001072200d4009914f120a596c000839123fa453cb4b8459278e07a4161847322e600cc248922b078602ac288800108b219a40328ded040e42b41748625035e42c2055c2af0e2e1c42009d477000200d4009941c80b742d40004059a25e0002019c0010d0a186418d40138062104400084590cd2081c05c81e9058611cc8b9803506220c3c00983c3077a0d2c0b487e500e2177494640319a2e000200fc069221d006680f9625125100263e9843305a646a2000c0330156002400080890c29000630a800900020a9c01880e50816016c02c80330032007c15191d3038619bc099884f1a8242b200fd11700b500060008615001202240478033000605f400f8ed50a325a4a00fc17d0066000c25a40018c2a0024044800100b600c402c852902fa05d40b38f4920f65072000c61504ee0024018852902fa00cc00c858f0f42000c39f8fab1f5e007c0ba860d1f5a135c2718fa91f4e1c2428986df0e62446c000401f8066185439f800300b605f400c861b1296540c00f85f309de16e4a0e401f806205f401986150e7e016400c861b1296037c41680031f560024044805b0cde14a4906839d06d615842b480bb2525002601880e502fa00cc004841100060f52004c10300b600c407280330f42000c39f9701020a1b1400f8008820b0afc15c840b04be09948f8410380660306001971080b700c407280c1006614a402c810b00b610440818153236200cc018852900b2042c02d80e50822040c001840b026a053411a9199015246d40f9914f1112118c86088d5033d040e0018f2b0212388c044810702023a148e98ebc818300c4072805b082214a408580330182000c0478f2b0212388a060c003007a010cb80405b806214a4085817d00663c9c02d8043007a3a3c71c810500063eaa02dc03101ca01640be852902163c9c9058f4900b603040ba405b846a00cc00c839f0219016601987a100b20022029c203215a116490b40499d06054c02480430ce500ce019805b108e11441cc833b2cfe062a019c05b108e00cc02940e189f21bb40e640db8382040a060c1670311025e9cd8a3280af113c019848508da015c0a2805a80af445c01993eb13d2045c227848508de03c4236845f090e1d8c33a8839283a1bd40e58631012e16ccb41835700ad028e0789710812f00cc0e58117089e1214237846d090e1d8c051867510725074a388096814700cc9f58675089e20e437a8117018217543c1876d09fe4e5c01a8631000e06d405c84872f121d8c22f846d093e27a402b80979af21ad434285ab03321034406801b09a613449f7405781e60f2408e81e90c0216cc11283732c82))) (q (ReplayFast.packedGroup 6 0x3420b8c4eb09b20e4c7a783cf02e205d2202c58d03dd0ffe0c997ee87f705d41cbcfed1fa6172c7ad40b7816e41ba041c091073605b412d813f010613aca86425b83120e5c09f8487080a0fec82b825b08de03cc1ff90a50d2a102619d81fa880f04fc1a943ff901a00ac1eac981100207ec2d18c78871702841a8c30b0c390a5601597171fd9094e1298ce104c711b412d42538b8e0e2c47f4097832a098c14a8d2b012e330c8468ce107aa34c42438fc11bf20ffc2388c9717fe094c5cc4097812e0d441318195027e101c2ab8486880f096c131409786a20a54131819500061cfc132845128ce025a14ac1b50401098e67e810304c508060ca829481bf3d2406f85cd09b213346e2802a8197450418a946f0856032c100440389da0ae2200c62f1dc90ff62a78ef687c3152c2aa8ef887bf3b0c77c84170ac21a4a1e3c0030729084e150913b00ea0f1a07cc0f7099a03e432a8101042503e607c810707cd04fe0ca813e877b493456943b985de4cdcb1343b5822215121a7c34f12e9051e406871f10121f741de414182260984228814702810e3e08b836085eb158417a437b83f600aa1a9c3530ac215b469b43539a4e159c68a417182e23f1a1a7c5830faa0eea199c57d024e256432f97e8861b4c1c065899685ef064c97f42eb843a087c23b95c2859b0af418d82ea854b11c40cc41c7abfa071a09ec19f027a1b4a14ac00302d909fe1cd816c84f71c5c1a7406f80de03b2130d7833042033212ac5ab163d043e2a1810e83a31794345833303a1094623987068473110c86e420788221e0420741c5831605b20d4c5812e810616afb841081b711d4152405f839a0d6202ec091007100860d4802103ae071418692f8807306a40e6837b09a613ac01c8fcb0342171c0d4802100ba070402f88251f91017e81990372072165c79c4039835213ac269802103ae00e49b5805f206e061481c405f840e08e48334039835213ac2698021201a01740d4803904a21afc1f084d30bf6000c010805f01b640dc80e827f103e40fc416903b24d240743858f610db20e2c43f910b0f364a5481e42518352134c08f878b07c217ec27580a5038a4be416483b5105e20cc38040db8352134c06d8251104a408a128c1a907c2134c08f878b0bf602940e292f90592081c41783b481b70a5436c81a907c2134c00182510e160d4c412838b1eda21fc88582070f3641ac416892524fa41a202fc4d309d63f2a01cc1a909a6047c3c583cf0b0e17ec001805d09d6029406c802101b6098482c906720723dbc375803900be40940e292f907720b249418239904641ca02fc27b00be0e3c11c934304aa1c3c17b80f320e108e6454916704721ba41a887f520e509860d483e109a6000c0108261059a3ea41a9c3cf0b0e17ec8838295104a41ac1a98bdd10421e8c836882d20d10d4e4d98f6c859b06a41f084d3023e1e2c1e785870c9a19042fd8003039a017405280d900420e2c4038591059a0d4c103882d25061fd4068847301e50d4e3709033206e3d8480e803904fe21fc40f88a9207e459c9c087f484c306a4269811f0f160f3c2c385fb00ba029406c8021038a4be41dc82c92506081c0c29036840f20941fe40db8352134c2758021201903660e681a9040e160406d97f480bb017426f820680bb010402e86ff04c2018202ec1cd03521334272805d202a404c15c91ed103e405a02ec1cd0352133424d802100ba40dc06c82b923da061640f903e80bb100c20084e5039a06a4266802109be0ae41ef839323da07040c2805d070a41cc79f83532049100e4128401839a06a426684e520ce0ae48f683fd904241b21a9c35304f616621f9d0790f521e9484943a1839a0e82087c2ef021e0b6c62842f58ace349a0f7c11103de43ca04dc2f511ca23b48608891091d000604d8000823f047c000406380c60002175c2eb00010a7614e800080ab015400043e18d1200021efc635000103fe07f800087b35e6c00043d58cb600021e7d80d00010f3624f8000879736fc00042a1854200020d7c1af00010bfe17f800087871704000427384e600021ddc5bf00010e7e9e98000873b26f4000426d84da00021ccd51d00010e5e31d800080c3018400043959f2200021c9c6c100010e46321800086fb1424000437b8aea00021bbd7f70001091e123800086e70ddc000413f827e0002016c02d00010dc6530800086c327740004007800e00021afcda300010d6e673800086b31cec00043579b7a0002190cd9f00010c6e4ab8000862f256c00042fb9af2000215fc9f700010af644f8000857326ec00042af9e4a000201bc03700010a965d9800085475b540004289a72e0002132d78d000109868c0800084b75e2400042439c2e000211bc395000108d68f28000845f4e9c0004225a55a0002103d2210001080e90c800083ef480400041e5a3b600020efd203000107669048000839f44cc00041cd8d0a00020e5c6a10001070e34f8000836b189400041a98c4200020cfc6630001065641f800083271a1c000418b908a00020c4c843000105f62b8800082db1ad400041598d6600020a6c6b1000105163578000826b1ab4000412d8d560002091c6a30001045e33480008227199c00041118cca000201fc75303be08bc0f2803f27820d14152410d80021c8c3328ab90d920aa2056d2770b6e) (q (ReplayFast.packedGroup 6 0x23400883f10c610046002803902fa399473180111cd6152c3d6833719f5004613b8011254e038a008c27712524dd4a5e4009810218c2002c111011a09dc0be80092c2a0014944803704e60892004c277011a05f400282ff009a01bc94480852c2a17bc04b803900120104271934b06824a34a9c8e05002100260268277011a05f400282ff00de4a2400480852c2a17bc01c84ef00aa32b413b96ab2dd5002613b95bb0316007c0688008810b5e0c0ba406f82fa139401f404d80de01340be84b3000a03ca037c277011a0014944804d02fa00e449e919900764d2c0798edf06460a1464a8eef1dd90136272817d09da02f402684ed000a09dc046817d05fe00e48b4816d24ca01a6b0a89af0bde0d02026c4ed09ca013201fc7330e72042a018c5d3060a153478040199ec21cac8204011a9de53ac2a68f82800b0044002804104ee00e4046817d2696024c8c184e309560c4c03384b9023e0c4c0ba83db04a22042008c005008209dc01c808d012205f4237934b0126460c27184ab002246bc033824b0e0e17ec97582910a722eba008c18b04310016018803904ee02340be809109de02ec0028543007645a4a48934b06260db4008928d0bb5001613b808d012201a401f806522d2000400c81d7000a0f9430e403f811a09dc0488069003204cc037840f08e60d140428093064a20b401f408584ee02340be8039012213bc05d806900de103c189801906da4a3414c406f80d20c4c099803904ee02340be809109de02ec80f82d318e25ae405f877b09320a7c23b8084803309dc208801880d3252413b808d00de029413b808d02fa024403484112d72056a042c08504dd029603485c52d7202941c286d50dea577471a9520814b103c134830b071a1872037c277011a05f40349491309a19249a5800d0b8a5ae44a48039012213bc05d81b500de4a9c1818309014a046c207826904e9046e1c286f50f1e4a0c393829f07ca14740fd841c814b09dc04684110d4e1c12048c17d09ca0294048811b062626ac38e847305cd046e8b4984d0c92100a052c6ed0a8645a4a48806906261ce405340918972029a046c039022209dc09f839b011a05f40f2809109de13c437980a503ae4ccc08d91ad0625046e12d813f0add024612d813f0ade023413b931f1c0a14cc12d8277002102360e7811b042226ac117827700d213940eb808d02fa1c74138847300420244161876f06aa48c418a8b7713cd08460e7811b0736096c09f81110ade05f427281e503ae029c18941d7800243120e7c03902360e6c0be84f10de2096c09f827721d6532c2b780910f06369a0e0c31308e60c4421a82c921de4512048c25b0121046e1cd80390236070427b853109e9070608d839b022212940be81e52baa056ebea92ea823700e40be811b094a3b840ad81c1051a041c75241c1820e3aaa0adc29b0522041c751411b873605f427b4045a27608443184039808a133401c811a823f044401b40bd8722073a022c03902fa5c040e7817d09ae0e4201cc039008a024613b807c808b09dc12d804500d65242022c0bd008a024405e804504b60ae41508e0f0c61042e088810a817b132c38d817d022209dc05e810b85521a743b38740817b1354265804d82fa1bb40854039809a00e438d876f09aa05f40854039808a12dc13b80bd00d6524425280390b6e407a085d147057102f6026804502fa13e4048c0bb0b6e0242026c4cd008a132c08880c3017a14b402685b71f0903b612d860d0c6101360e684c1118d011613b804502b613340268432808b09dc0ad80ed02fa042c261804509f21294b5c404584ee1afc25f84c3008a31c426b811b82fa5c02022d35702fa04440fb91472e322ddc022814510ae140c126824b073600941b2893902360ea4152840e821709dc0be811f02b603b408882a90df207dc8a3971905ca19440a2839b017644ec93b81c10b6e042c17091af1559042e37c81f702fa09dc172810a838309dc088817d02b603b408f82a90df207dc8a38145017649dc89d84d705ca4d340e0810ba7fa0dd4085975a838309dc088817d0df2451c0a2839b023e091420880d1048635343cc867b1279047e088811e82b705f4088871b09961bcc154811f8a021a74638984c81db056c08f817d096e044413b81c100d61334b5c813f007207942db80ab0ade0c4c00080ec8383056c0be84f9009a24a20b8c5b11cd9047e08f815b89ae02ec2db8928823f096c13b82b9054224a403596b881b332b46a640d1831609b2048ce0f00a9017638a805c810f184c74b40838106033416081891d41020e00180831a0233c461f875719ed020e00186da80bb20340fd8e328043070412d813f01060e6c0438091094a008402f817d02ea034402e8c1301b202bc26c801a81b344f491586c324ca252c305882d104a5612068c13f04b60344687825b004203441cd817d0e5e036406fc56719f903660b88fd681a30e6c252802104b6017c0ba817d07da017606f8fac8043096c048813f0c3a008412d839b012202342038171094a075c4a5936b015e0294041805d105a0bba02ec7d5047e356412d85e30192027c40481130e4a194c09184ee8043096c1cd8091011a101c0b884a503ae252c6ac80af0bc6020c09f805d01b212dc417882d079e047c326815b06de0084068880700210346934907f01e6) (ReplayFast.packedGroup 6 0xf240d686a680634584329402d80da11cc09f85b7005a03ac1e887c5041d00b62db806d08e604fc24a907f0e4a033a00cc06b2b41005608b801506c201ca00ac06d022e005400c81f706c216dc89e92d90a1d00660fb801500da04fc03a84c300ee1304056807308e6051c24a4015827e00b4208845500da0e3c0298019022e005417e863c805b01b402380030fa20e3c00c8053002a00b4196813f019601e406980130062177c07580bf032d00c6036813f00a60064196807901a6004c016811700620f041a6806281a70cb40f4845526a24dbc0f640cb808e01b41c780030fa2492470040bf800604fcb0a81d280f3200c24a4031832e41ecaf0401982ea04fc0168631065a025c001840f053e066440680e5003206d401880d32b2a05c406b82150ac2412a018c03107be15347b1405380da11cc0394015808e000c0b6806d071e01cc133802d00a6011c00187d1022e07a409f81b5002a12540a384110bd611544e24015805a011c005807900da0e3c0398267002e005419681e9000604fc07585ef06da04cc39c81792bf603da03cc0030859014e036804700061f44005813f005a014c207829f29ea03a4b4982c3101d014e08b82670bd60c42023c38f02ea04fc0168631065a01b40018053017e039427884f708e61ef40b08047262e032c13380792d2a5a940e74047ad7a011c07c40cb80da0cb4016838f017e0394239800300a613dc3de816109e204fc31893170276032c0d291b1036e079209dc13f0c6201b41b5813b05922f340e74161827e03ac249816120f6032a05fc053071e00b4196811700da04fc0da807303ee02fc24990f902d2004c1c04169822e17ac0f4816883ef00b403681170bd607a409f841108aa2ab205fc06d00e600b408b85eb03d204fc05f86a702d3115453f40bf827e18c419681751e9238e40b38081167501ce0ba813f0c620cb4207829f033236447a44053871e05d409f802d0c620cb408b81e900da58542f780bf036a17ac1e1807300a6485c0fe852302d236445568f48817f0cb409f9595071e01b40728473017e1ef418a8ddf0856568205fc32d071e039409f9595005a045c0368003176e4d2c0498015026602fc6f840e5827e03920f2d3b9082103a6001813f081e0a7c074410382ea04fc0b8869681cb103c14f80e480db040c1cc806c820703c4001813f0206062c24381131b0211b4206876304c24662081c103174905c6207829f101a06640408170839f000c09f93b90822136cb4941c1867a340a0b2ccd502ca2e1a0dbc04715b5063e04780890049061e34081670c1a049c32f82cb082600fcbd4881706b905ee0da859482b7100411c413188e644ec89e8491086a4512097c0971a6d04ae2a58f570b963f9a08fcdc5102900460088516823720341bd410d81e64434239828682170c4c09991f72952441a077c1a9079d03a604b80e9206a0f8482340e982620ff481e40d9812e33ea068c4d302d903160c982ea817b05d4052c25b0c61028e021976f018d02462f4913c811b174c2e48f7a810b010c16c8169299901ce007803b078501bead591c880bb31ac1988d0e809b073405d839c807f27c424e403980ea41ea00fc2252fde01c412080ee80231ec43d98fd6801304ac0978a0a800b09dc01c808d000a002400f803f02fa016427884f70de212b48758741299600444d8840f009a381472c805d038203c412c8a270c2608b202ec40f032611d41038551030e0644202404d881e0444b4a81e5014500fe0048200806f06540b6401f801206241514009800a00e4004806f02fa00140048037003e06240c74037803e09dc1e58e04803f00240028433003e023413b80110822103c01b827706a215ba01bc42104ce15ba00fc009000a007c7c2801f001209dc002808d006e4c243e69215071a103c1348ba4806f007c25580bb001209dc0da84b91572043488780170b1a1f4c17981cb24b1007e00f84ab0176002413b81b5000a02347028037007e12e4086910f018a005c039960104da16340e58055040a496201fc77b00121f3201bc77b00121f340048005097203c406c401f832600140048039074e09dc0da808d003e00442078475057a087c8de81ee803f064c0f584ab000a002401c83a704ee06d4046801f0ef6381490a840f0a5611d48de821e803f0024002808d022209dc3e684b9003e24a4207831b25260af200fd2a70e4654c4112400984ee00fc004817d09c200da004c277017605f42708009000a02340888631003e112c40692ed009a05ec0db9179299e4b8c0b082430b6a364404083d2809b10240408e5f04f2394200fc277036a3efc1324009809a021413b86f3012246b414784e1009a31c4004817d309a140c6d78005003e56241e680f6801309dc37980910176001404682490496187419d863108960e640048fa100b9024613b803e809b1d4c0028277007e0244026403f8006138401f404d8de60014046827709c21d0414791ad03ee05f405d8719009a58a4a6a844b2b1207ec14e800901d23872048c6f304ee1e843d387b3051e46b40be8e710506409a042c6f304ee36bc0be84e1007e150c932962929aa3fe416f833b017607ec2d2804c80df05f4279404d82fa00e400284f3006f00dc00fc01f0add00de3288dad2e31007e13b808d002210441a8840e8023004404680088023)))) (q (q (ReplayFast.packedGroup 6 0x5c00581cd099a00440ab9467227601d412b4011839a064c1fa8379033206c413740058032006c0b6800b039a05d4208802d006e20b43f58047000a004460940478c620d4c3068fd4806f00dc01cc725102900de25081cd253649dc266949701ed00b638d8dab22ea128200dc019005a064c0e6801b01d65c4200dc019005a13dc03b801a805b00640b681950326005c00581cd02ea00b40cc80eb0762011c16a82b307ea18c401b8cad295900de8a781d10c1a3cb2016c019003707340ba801b30a248ac31881cd02ea064c3068fc91ea204ac0b38b98803318c409181cd2afa05d200bc00b002e06543b192e73055005e00c81c30396005c00581cd02ea064c3b18e01283a102c208918d2cb6519c8a891b122aa492489d96390eea42dc1a98cad0bf9006600b800b039a0064016941d222e525c4e394b7006e1e0c01c80ad0ee900e6150911703261c6c082822a806f002ca4b89c7296e0a840e6819306a600dc01c871b098641ec65d4039839a191c89d90c322a23fec1e24037839a5f94afd913a805b117431f941d0246002c0e681750ec638048c694670bc245440ae913b00a10066005864b0822103c1238455046e00640be80850141006600580170822115411b9497048e052c20781cd032605b407081bb2b2a063400c8def24ca01b40344017802e002ca82918c802f002c0e681750c9218fc00b817d0a7e4fac0e5941d2a0a42c48a8819b28ce44ec00d40178c6207340ba80170246070c19f80d1072d005e00b95050821005e005802d07ea4fac0e581cd2cb6012c22e90b128ee007400b89c7287644ea016d5050815002e0058039036a00da005c039001618fc32381b5039a064c324816d046618c41a98055030a57dc044840b00c203ac2f7802d2d024662030c1cd02ea064cc288f4f015604c42928fda80ab191c31f8649007206d40b6823306a6002c0e68175032620b42dd83bb099a0b54c284039801606d40e681930246134c07f82d5039a0fea005c1b500c2002c02a8039039a064c27b84f9054212a425884af03aa00ac2dc806b1b62018c078807124ee4514288890e80c700ac0e681750326018c6568edd0b9a3b02035c3c9039a064c20592670af63bc459595090c65018e150864b0c8e36c487e87e10b861dcc858890e8017015401c81cd0c96192431f8647101a1b0c1d783ab074a018427b84f901221c941b38017001612a49248631077601ac00a83f502a60054031928b30c1018e04b86c700c6153c7608edd0356384a035c63106a6018e7ea8f4f035638ea030c12300720cfc31840558072073431f864700aa134403092bb1bb9018609181cd00a205d202ac039039a05d402a962f0036073402a962f09e2064cb5e91b101e201dc0e6871910121b3c40683af25760d3c378922b24ca5a5425483f50f0a42c40a94055807207340ba81930c7e191c02a880d25760ebc2dd8077099648ac18984a906a632b41f340558072015403184cb00c1018e31f86470b76263c2de4061839a006c0ba40558c6207340ba803900ee18fc32380550e36132c2dd91751fe601841a9806b0c1a3c2a030c649055e20b4151405585c613c42548352807307340c9819901d60ea41d183ad076200e402a8061036a018c09184f10de201cc03bc73f002901ce02a81cd02ea0d4c2f8806b00db0434189406b832632b2031c1cd032600e40cc83a907460ec402a81b5039a0a540ba4061832607340cc83a907460ec401c805900ab073438d8212807301540da84a9007101560da8193039a03ac249863f00aa048c27b8075241e41ec00e830d060203da02ac055007307340c9863f0c8e16f401c84f480ab064c0e68199076205d414a84c702d9014e0b38e8680a33d6c05b85cb011a427a016c1cd032618fc24982d50bde0074186402987320cf466a40218b760dcc2c280212c39005600a9783005a01b400a846f0316089c066952f05862d541af807f005257148e9830e805b00541cc8003027e018c8cc401580a204fc00a8411081e01b4239819500a6000c0ac8645005a01f2028c13f002a1044207834500da11cc32590d700f900560278014805b000c96487d100a235b200ac195000605b402a83eb002a04fc0ca800302da01540da8395005a124c8ca8221008f58542f7402d832a000c09f816d072a025c016959509ae018414f8fab1f52153476a402d80e604fc0ca800302da01541ca805300da040c3658473005a4cf49f0804709e61c9c924806a80e7005409f8195000605b402a81b5072a014c03696010b8a040c01684f31b4a470c18591b1014603da035c20526e20e12030c06d027e11cc99e93e12b5a24ec3ea825c80a701dc036806b08ee1ef403080792252444c09f829f081e01ccb1782ff00a501ae03b87c300c201cc03884cb0e7201b4b5e91d30772092c035407980c201cca35962e80ef018403983c72c5d01ce03084d90181018604b800300c213b403b80730f7a0b3a03bc04f027e0184276801500aa02ec08184e1036a1ce403696bd236203ac0aa86b9040a0c2c12591f9068e01ae00187c3021d018600a813f009e1ce404b806d000605b43de806b00e65654b5e91b109e2018407d8bcd08e60392039c95504460d0c771406b809e000c0b687c30f7a01b4035818100f901ae001813f00c75654b804053802a03340019692808f) (q (ReplayFast.packedGroup 6 0x3fe001843681f3000ca9940f78006526a079c003220903b600181d881d30014001919281cb000c8ce40e3800a343a070c0051a7d035e0028cec81ab001463b40d3800a2e8a068c0051999033e00186528197001461b40c1800a31aa05fc005164902de0028ab2815b001407940ab800a349a050c00302b1025e001814c8123000c0a2408d800604d2018c003223200c2044d121203102160428331006d02160ed846506620ef203fc19904d63d6a032c00300ca019c10e407583d201d203ec0051a4e0ca463d4079800a2c3a03bc00306f901d6185801280e7000c15c406f800604440be84a916ee05cc09b97f480db000c1ac406b8006080a034c0990025018e03295ee80c30d240e340598c0e0cca02ac78707e5014608b97d8802b0054183404980324632023c0192cb5011605d8a1e807300546094037812e315a016c09719bd008e12d8cf48037044cc1f4019a85a096c0fc401788d20b5a008c80d0af600aa005d0b719e900160ef8003839a00140528193001604bc00181cb0386004400b8ba302364234666802300ae2c9200bc00b0006070c008800504b607340c9801506e206640b7872b1e9e040408481071d8238a4aea8e86802300140e681930b5605046a24003801604bc00281cd032618fc00185b504aa35145cf97830089000e001800b000a02940c98ba302ce005c09780dd0021000e00181c50009005e07680048007002c0978005014a064c0018ba302ce03743068011800a096c0e681930655002e0e680050016094c698400b8022006c00581cd008e0952005c33b000a006c2268017001600140e6816f08da006402b81f4801707340028011002e0cec00d844d001605ba00dc00508a200140e6801702de11b400c83f90b39004600b8567039a05bc00d819300222d3c00287a1005a11bc00c83f9065e2cea008c0050f4200b4237825b0326192c5b482c31e2a2dbc0098049002100b60c980f101e612346568ee2802f0cec0028017005a113401c8047014a596444c885b0cee01441e5803680170014052846d001600641fc802317a100de00281cd24ce00dc5fb405181ba026c3d39676808f00140e6863f0b6a0f2c022c7530136348201cc005005a113419d8057000a07343198ac9006f11b41fc8018805b00b419d8335000a0734569927910f22ed2016c017039a0014052833518ca49e4011800b185d008eb2c81670346225a00bc017003711440024017832607340028b9f10022df42368017003311fc0024011800a02941f4846d03260a2455a81250022005e1fc80d48023001424081231e75002e85c80058022002c002813f03262e8a008c33d03262e1c005c00b000a04fc0088ae500160cf4008c193195a001409f80f301e200e2005c1cd000a008c09f800b1a6e343c59295470662119422190c118d6493446482c31a4e0cdc609845b0f060bb4987823b1999002e005846503fe002c2328cfd0ace03742348cd50c960c2c65c81cd000a008c5818193073605d4324863f0c8e3854681801102463b6cb5e82332e4e476474a401183260734002802300223b9cb5e817d2e4e4764750401184fe0012005c1cd000a05d4008833d066a311c005853322f5002e0e68005004633f4a27889511160e6c65c935f088e179c0058cf4802307340028023067a2c0a005c17d0ec1001600281cd032600b400a8037002203c4075800b08e6006412f8146802307340ba8631005a025c306801700ee03740018167000a004400d8ec91df63c2c26289ce8037072c77340118022006c642802d012e18c400b81cd02ea596444c885b01ba005400286770f0e48d4b3b831d251a33d403b8c471df6072c245401b805a025c3188017039a05d40089659112e240c44c885b01ba00dc00a8167000a064c33b801b0016006412f963702660fa43c387911f6a1fdc3618163076e32e4b3b90df070633d468182d500b1004601b802d002a005c31881cd02ea059c002975f112e22141f7853d002201ec12f867c806f005c31881cd02ea059c0028193008900b600b8631039a05d40b38005032600dc01680458332203402283ef1e91011666a85cf1f3d00de3188005032603c40798cad006e00e61bf8ee2806f0fbc008402d805a18c41f7802d0c62192c68783e919720c2c0ff402d839a00e401b802d24565a5c10440398c6207343068174806f11cc00281cd032600b412f9427229a4a7c1df849301d60c641a5914f221617bc12782b4805b07340ba80170c62059c1b1808100de06f406e888112a233f200bc005039a05d40c98b870c620fbc00880170306006e23981cd0326000c00a800b04be1e4c00c86c3028e492424980eb229e04cc07182d500ee4f643894019802a097c23981cd0326509c1df80eb0765005e3188193039a06644068b7d02d6604a008c19301e232b476a400b802a07340c994391a0e03ac39e40058016064c0088b9d000a072c00b81cd02ea2ad45c386311c2a110c5b7803f0fc6175a008c193002e002c1e481cd02ea18c40b3801116362c0c1c384971b06225c5778af7110a0fd40ee8ac8802307340ba81670cee061c11c8d02800b00640b681950036005c00581cd000a004438d82b30089004600c80170036002c0e68011005a133402280110072006a016c1cd023d004600c816d039a05d44168011228e011a008c0050036) (ReplayFast.packedGroup 6 0x4832013c0bb012207c4012858107b2033c269809f0362010c064401983e208941ff80c523b2014200bc0bb05fe001c0f881a1004e005401a946b00520f7402780cd0032014c07c80ad042e005c72080fd1dc5014e11d946b022602ec04b82f922ba025497a800d069220b43b6810905762052027d46b00a20a2c205809900b900d60008007067a2e1a00ac001009e0052013c001022602ec04b809105fe0be40d0806709d600d401380932d72003401b894b015e1bec416810905de0b6ca358b26806f103c0918410806b044c04b82f903e20334b378339013e033c2c085ed004a20540578235091220b46e440278176044c04884eb09a6137c033809705fe07c4013894b015e17b43ea80f3006a1cd43f98039010e020a01ac2b70dfa58c418f87f4804f023c05d8113012213ac269809705fe001c0f881a1004e482cb5f8037105e2052013c2a7055a019c0f883f500a2457407380270062042c01a4051815a005c74e833d016601f2026c0cd05d2006a01cc0b301623142017c02f129500de00082ff0226068420596bf28d60ea41d191a11e5e04340938581173900be057819d098a06ba016c3a324b5009600081f10342228c011cb9d0c265fca00cc1f10342102c16e96d6802f0cf4083400781c6001c1f7801901a2005c0704019800e038428a929d066e057c230807901ae00bc01c4017a1f64a72009c4a902fa06d40bf400b8fe612843a481b509523554484811901f64bca003c0e307de110c2c781f100d602ac19395090cc202ccaa7845f08361184198888f11d20cdc0028235000e00b406580d50286146c16187532a6e448445e80d0800f038c1f7806b0156542422f954f000a0ddc0af804f111a22140da819102ea18342358fad07ea0342002c0d300030004005800701c500060008005006e037434183ef0365002e0c4800503e2082c005817d002e3f7c00380ab01663a82005c03701ba004c76d800b021d004e005820b006e001c00281f1023602ac7ef80b31d29002e08880a0800f008c0128335000e35a40054007804600dc00c80dd0416004c00380f10d2202b478d4025804600dc19e80190ace3f840be8cf480470014000833d0032062467a82ff00d604ea00bc977006d004e00c859280170004002804d026231940c38c608003000419e80370002551c86088c9000a110c31897a5261e034409b800a8003000405280e28003029400980190c62008c088839b000a00dc2b381f101ba0094000801700be02f43028d0300de0524029882d0041009600c8631004605f405280370ace12a46818335188e009402f80bc804b0e6c002803701ba082c70a86051b0632e47858cd50a6603c2000c17d041646c4b5e800103ae009403884f0802718c400c801300450066002803701361e9c002803701ba1a0c6fa9677082626b447a401387360a8a002c01900260014318825b1605006619e8005017d004e00280bf000a0cf45818189000a0cf45818013009a02d4586401384aa068400280370c1a059c00c80130ace02fa00cc03702ce03740d0820b1eb603ac7734013806e0374105801301d6005e76e812d1db5004e7a8812d1e9d002e19880c0800b015c00c863108ba002c198833700f20cf40608039083e01d4009806d0156035c11d85ab257a30043a980850009002e02b805d00ae005c005805701c600dc06e86830416148464280750586004c31c88951132239c42d833b2cee2fb43c380690476362c05492f5085e1d4c41692732712053c32e8d02802f038c22e80190c62045c01b80dd0d06078c10593eb1c0203646b4876d00ea004c67a816500fe335431c919709fa3d6c07a889500a2340c8e08f030cba005c6c78db481b300dc10580f1015a072464240b5806e148457080070251021601b9547112a239c341865d002e3a7c9c44077825a38f2036c0e303d20fbca92905112ba01b420a811d01a203f49e780d702461b4402e406d82ce152201bc03700da04bc19e8cfc80db015c589403780da00dc0c4807680db00dc09981f1031201b406680b51d4101b60be82bf1a5600dc05281871a61014e1cd82a302fa12a403788bb0a761b7201bc1f1026600dc0368053067a02140554053826a00de09981f101b200dc2ad817d016a18c46b8805302ea02ec74b86130256067c2c080cf09f6050461e8cef0556198444788e90712038a0a0c46507de0fdc0d3815a825707c40414053806e05f431881f1026602d406c860d030e3a5c0da8082806f036409981f1006e02d40878e94806f036417f8037233205d406c813303e2082c075833d0256014c53940d9826607c4066817d05fe05d40a08630806f04cc01b833101b1017602e833d03fd05060c380ed000904fe0968f2c8277340c0c38174826f01e429980d6826704cc09d8631027e11941f78136827f04bc67e80070652325a09dc13508ca04cc09d813f16ca14cc68a9509067a0f5c016413f867a034209dc46507c604dea848d14826b096c67e413380e60e6c3188d69017626bc0da83cb030e195c67b4131836a0a8a095caf9016230f2002c005052d0176002805c824700141c5401f800a0f52001c003003d047e00181ee8237001417a410f800a0d4a053c005014d0436001820c8067001401941098006149a083c00506fd0416002848c81eb000c07a410380060bea080c0030b51))) (q (q (ReplayFast.packedGroup 5 0x13b4008800d02ea183400380b30ada00a400d401188b6000c00681750c1a001c0f881a1036a0064007801509ca14ec67a856d00360044a979681067259bc01d951f229e277c04f8737056209ec0904015836a00d400c8003001a05d4306800703e2008c00a8021008207aca979681067259bc04f810f020200448248475005a3e22010c21b00350056003800d02ea18340018019036a00d40f882d10b1e009c01181a1005e008400a8231224209dca8f82ee8047156c00d802300760c6a010c1f1000e00340ba860d00060b442c781b5003200d401381a1002a015410d801b1f1641f4a8f82ad11ad00560da8113105a00841b9813d007a0054008402f86ae043c82d40278226023475b909909be0134397808906ad00660f8800f2e4d00560f58475068a018c92d400f867a001a001c007067a000c00a800d02ea017400c90f1001e1f8c01f8d02803307c4b93805d000600d400a800d02ea18340038cf50ada006c0138019005300340ba860d03e2068468188a32fe5009e22d800d02ea07c40d081b51a06228c093803f0fc60e7c0968f2a80373a5c750812d1d29003e0be817a8007110c01a8015001a05d4089800f02fa006c3c180250152030c01384f300060b3426290e2804f00340ba849b095201646814025a1e21f8c6b4878302fa110c20c800d02ea078400983b51a0613ec32f812704fa33f200dc4490886311a007c44319ea02cc01a8015001a05d400380190cc2110c20c800d02ea078400798571112376c67e40198c1a07c40d081b51d2e008c066952f08ea0bdc07c802f03ce025200bc001170d005600681750c1a07c400b817d09ce0054012801b00310096000800d02ea183400381f1004a0cf40bb8e96803700340ba860d1b86001c0f881a10046006c0ab8f2d024e003a011c80d045200a200dc47513160c2c16280f6802b005c26e84e702fa00340ba860d034214ec00a91970046006c3b682bb08221a9c7dc402383e2033401c8eb6802b005c273817d001a05d430681f1002a006606680391d2d005600681750c1a005c03b808109ba0c84273853b0b1e07c416891211f1a005422d84e702fa1cdc15d823d21860b1cbed91d905e1005e003833d002e01ac681801700e61384053803503d600340ba80071c2a33f465c856702a238ec7ed808117da041c19a873708ee4d4c6b68c46802f043c0f881a101da003c0938f2b11465c02007c1c1000d003617f8113000e07c40d080bb05f2024400b8019004e003400784d3098206c4b8281a90061003e00081f103420f640778022801b044c17f82f9002e001c05d8019004e0684006800f2d7a5c140c7803d006e) (ReplayFast.packedGroup 4 0x2c003c003000e0cf405f400b801611740068317001d003600582ff0019003e0008293083e4dea006c00d034205d40cc8001001e107c149400f800202b408280f1195a2df40b58eca801b0d6c85b974c8017005c1ad8280800f2c0c001c007067a003c001807b001a05d4306800b00220fa422381251c2a06fc441888b03e602a400c8d028017003c001800d02ea1834089800703e2068422b803503d60054005801d0026037c00d401d83e200340ba860d0006003c01a800b002a43c468187e312a62562009c03b2b26028c063801d0a06047c04e80ff27fe163421d80e500c20ab4b84400b82fa06d409884a9001635543f980131316489c1b98d51258a00ca00ac00f0152005400cc0130261005605880a9188e003c006817521e200546814011801e00340ba806b196a004405480b1184643c400ac7e3004a00fa008c0010006004401d8b63001e01ec00681750c1a07c40d08cb5087e2564446888511f206fc0dc849d114a057c3f18f8921e247e2008c00d02ea18340038cb30ace006a007c00d02ea183400381f10022033401c800f0ada006a007c00f19e90046003833d0022116c001807b001a05d4306800703e206846818127002a33d4059856d30ae223444288f9037e12743f1882100360e7c7f188a3025a3d0a00accf50006)) (q (ReplayFast.packedGroup 3 0x1400181a1036a001c77880db114a102c4bc835b02ea2034056860d20a6007c82740038006115c0038005062e0d6c00480bb101a00ac03c857a8013001c005804b000a000c22b8317222e51dc00482470272016c007806506b600340ba8011120a5f6a008c80d044a03a40158071003e214a006c2470272016c05c800c801f02e4300860d0b5600363ef922909820da402283a08013001c002835b0f7d001600b833d0009000e000800b000606840068b9d0c26003c5558157016e2a9c2b680091e5604fc79a400f801607a408981a1222e507402396832e8e04549668507019d0036003835b0092011c85e82248017) (ReplayFast.packedGroup 1 0x808b00060012000c0010c61000e052800180060e64003800104c6000a000c0bb0001001e0818002800305bc000870c8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40365 : (runProg 6 (evenMask 217) (s40365,get4 s40365 0) p40365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h63 h64 h80 h88 h100 h103 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s40365 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3009 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨(R Z718 u80 80),(R (R Z4708 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1451,Z5397,Z1451,Z1451⟩,⟨Z2242,Z6602,Z2242,Z2242⟩⟩,⟨⟨(R u8 Z158 8),Z3432,Z7801,(R u8 Z158 8)⟩,⟨(R u24 Z994 24),Z5023,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1654 u88 88),Z5537,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u45 Z2395 45),Z6894,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3719,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1167,Z5144,Z1167,Z1167⟩,⟨(R u109 Z1905 109),Z5734,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2574,Z7126,Z2574,Z2574⟩⟩,⟨⟨Z546,(R (R Z4252 u63 63) u127 127),Z546,Z546⟩,⟨Z1355,(R Z5260 u103 103),Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z6130,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2779,(R Z7394 u64 64),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u60 Z3067 60),Z7586,(R u65 Z30 65)⟩,⟨(R Z774 u80 80),Z4922,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1476 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2275,Z6748,Z2275,Z2275⟩⟩,⟨⟨(R u65 Z232 65),Z3491,Z7833,(R u65 Z232 65)⟩,⟨Z1017,Z5057,Z1017,Z1017⟩,⟨(R Z1734 u36 36),Z5573,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2467,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z465,Z3764,Z465,Z465⟩,⟨(R u24 Z1206 24),Z5183,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1949,(R (R Z5806 u63 63) u127 127),Z1949,Z1949⟩,⟨(R u113 Z2613 113),Z7177,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z565,Z4378,Z565,Z565⟩,⟨Z1388,(R (R Z5306 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2159,(R (R Z6234 u16 16) u80 80),Z2159,Z2159⟩,⟨Z2840,(R (R Z7419 u16 16) u80 80),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u126 Z3305 126),Z7703,(R u65 Z65 65)⟩,⟨Z923,Z4947,Z923,Z923⟩,⟨(R u29 Z1502 29),Z5458,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z291,Z3579,Z291,Z291⟩,⟨Z1042,Z5081,Z1042,Z1042⟩,⟨(R u100 Z1800 100),(R Z5628 u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2507 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z497,Z3860,Z497,Z497⟩,⟨Z1254,Z5211,Z1254,Z1254⟩,⟨Z1972,Z5853,Z1972,Z1972⟩,⟨(R Z2676 u124 124),Z7265,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z593,(R Z4524 u103 103),Z593,Z593⟩,⟨Z1409,Z5335,Z1409,Z1409⟩,⟨Z2186,(R (R Z6321 u16 16) u80 80),Z2186,Z2186⟩,⟨Z2874,(R (R Z7448 u16 16) u80 80),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3351,Z7769,(R u1 Z103 1)⟩,⟨Z968,Z4979,Z968,Z968⟩,⟨(R u29 Z1554 29),(R (R Z5493 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),(R Z6817 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z316,Z3649,Z316,Z316⟩,⟨Z1128,(R (R Z5114 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u100 Z1858 100),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2526 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z513,Z4132,Z513,Z513⟩,⟨Z1332,Z5235,Z1332,Z1332⟩,⟨(R u8 Z2034 8),Z6002,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R Z2758 u62 62),Z7344,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4627 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1425,Z5364,Z1425,Z1425⟩,⟨Z2220,Z6390,Z2220,Z2220⟩,⟨(R Z2942 u125 125),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3046 u124 124) u127 127),Z7498,(R u1 Z18 1)⟩,⟨Z722,(R (R Z4720 u63 63) u127 127),Z722,Z722⟩,⟨(R Z1461 u124 124),Z5403,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u60 Z2248 60),Z6630,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u100 Z177 100),Z3451,Z7805,(R u100 Z177 100)⟩,⟨Z998,(R Z5029 u103 103),Z998,Z998⟩,⟨(R (R Z1658 u80 80) u88 88),Z5553,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2421 109),Z6924,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3733,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1191,Z5159,Z1191,Z1191⟩,⟨Z1924,(R (R Z5742 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u49 Z2578 49),Z7143,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z551,Z4314,Z551,Z551⟩,⟨Z1359,Z5278,Z1359,Z1359⟩,⟨(R u109 Z2122 109),Z6146,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2797,(R (R Z7402 u16 16) u80 80),Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u60 Z3077 60) u64 64),(R Z7611 u64 64),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4930,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1485 93),Z5436,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u100 Z2283 100),(R (R Z6764 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨Z247,Z3500,Z247,Z247⟩,⟨Z1024,Z5062,Z1024,Z1024⟩,⟨(R u100 Z1749 100),(R (R Z5583 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2475,Z6963,Z2475,Z2475⟩⟩,⟨⟨Z473,Z3795,Z473,Z473⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5194,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1954,(R Z5819 u103 103),Z1954,Z1954⟩,⟨(R u113 Z2617 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z573,(R (R Z4419 u63 63) u127 127),Z573,Z573⟩,⟨Z1392,Z5316,Z1392,Z1392⟩,⟨Z2170,Z6258,Z2170,Z2170⟩,⟨Z2846,(R (R Z7435 u16 16) u80 80),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3319,Z7709,(R u65 Z69 65)⟩,⟨Z931,Z4955,Z931,Z931⟩,⟨(R u29 Z1508 29),(R Z5473 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),Z6795,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3614,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1082 93),(R (R Z5087 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1846 100),(R (R Z5642 u63 63) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2512 113),Z7061,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z501,Z3868,Z501,Z501⟩,⟨(R u93 Z1287 93),Z5216,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z5883,Z1976,Z1976⟩,⟨(R u113 Z2714 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z601,(R (R Z4549 u63 63) u127 127),Z601,Z601⟩,⟨Z1413,Z5341,Z1413,Z1413⟩,⟨Z2197,(R (R Z6330 u16 16) u80 80),Z2197,Z2197⟩,⟨Z2883,(R (R Z7454 u16 16) u80 80),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3363,Z7777,(R u65 Z117 65)⟩,⟨Z980,Z4991,Z980,Z980⟩,⟨(R u29 Z1565 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2359 109),Z6833,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z343,Z3675,Z343,Z343⟩,⟨Z1140,Z5120,Z1140,Z1140⟩,⟨(R u100 Z1862 100),(R (R Z5697 u63 63) u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u49 Z2531 49),Z7082,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z521,Z4164,Z521,Z521⟩,⟨Z1337,Z5240,Z1337,Z1337⟩,⟨Z2044,Z6022,Z2044,Z2044⟩,⟨Z2764,Z7351,Z2764,Z2764⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4646 u63 63) u103 103) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1429 60),Z5368,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2229,Z6418,Z2229,Z2229⟩,⟨(R u126 Z2978 126),(R (R Z7471 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3051 u127 127),Z7516,(R u65 Z22 65)⟩,⟨(R Z747 u16 16),Z4910,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1465 u124 124),(R (R Z5411 u63 63) u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2255,Z6732,Z2255,Z2255⟩⟩,⟨⟨(R u100 Z187 100),Z3458,(R Z7817 u64 64),(R u100 Z187 100)⟩,⟨(R u24 Z1002 24),Z5036,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2446,(R (R Z6936 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨(R u65 Z434 65),Z3741,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1196 u88 88),(R Z5168 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1937,(R Z5789 u103 103),Z1937,Z1937⟩,⟨(R u49 Z2589 49),(R Z7151 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z557,Z4336,Z557,Z557⟩,⟨Z1369,(R Z5285 u103 103),Z1369,Z1369⟩,⟨Z2144,Z6170,Z2144,Z2144⟩,⟨Z2817,(R (R Z7406 u16 16) u80 80),Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u126 Z3198 126),(R Z7632 u64 64),(R u1 Z41 1)⟩,⟨Z883,Z4937,Z883,Z883⟩,⟨(R u93 Z1490 93),Z5443,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2298 45),Z6772,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3563,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1031,Z5068,Z1031,Z1031⟩,⟨(R u100 Z1753 100),(R (R Z5597 u63 63) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2484 u80 80),Z7009,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z483,Z3816,Z483,Z483⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5199,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1963,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1963,Z1963⟩,⟨(R Z2651 u36 36),(R (R Z7197 u16 16) u80 80),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z580,(R (R Z4467 u63 63) u127 127),Z580,Z580⟩,⟨Z1396,Z5322,Z1396,Z1396⟩,⟨Z2177,(R (R Z6294 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u24 Z2853 24),(R (R Z7439 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3325,Z7715,(R u1 Z89 1)⟩,⟨Z936,Z4961,Z936,Z936⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5480 u63 63) u127 127),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2326 109),Z6804,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3620,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1095,Z5096,Z1095,Z1095⟩,⟨(R u100 Z1850 100),Z5658,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2516 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z505,Z4080,Z505,Z505⟩,⟨Z1307,Z5223,Z1307,Z1307⟩,⟨Z1989,Z5966,Z1989,Z1989⟩,⟨(R Z2731 u125 125),(R (R Z7300 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z611,(R Z4591 u103 103),Z611,Z611⟩,⟨(R u60 Z1417 60),(R (R Z5351 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2204,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2204,Z2204⟩,⟨(R Z2891 u88 88),(R (R Z7459 u16 16) u80 80),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3393,Z7783,(R u65 Z127 65)⟩,⟨Z985,Z5003,Z985,Z985⟩,⟨(R u93 Z1582 93),(R Z5524 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6859,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3682,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1145 u88 88),Z5127,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u100 Z1866 100),Z5718,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2551 113),Z7101,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z531,Z4211,Z531,Z531⟩,⟨Z1344,Z5247,Z1344,Z1344⟩,⟨(R u100 Z2067 100),(R (R Z6042 u16 16) u80 80),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z2771 126),(R Z7369 u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z671,Z4652,Z671,Z671⟩,⟨(R u60 Z1433 60),Z5383,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2233,Z6502,Z2233,Z2233⟩,⟨(R u126 Z2990 126),(R (R Z7475 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u60 Z3060 60),(R Z7551 u64 64),(R u65 Z26 65)⟩,⟨Z768,Z4916,Z768,Z768⟩,⟨(R u29 Z1472 29),(R Z5423 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2269,Z6737,Z2269,Z2269⟩⟩,⟨⟨Z218,Z3464,(R Z7822 u64 64),Z218⟩,⟨(R u24 Z1006 24),(R (R Z5046 u63 63) u127 127),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5566,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6940 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z3760,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1200,Z5174,Z1200,Z1200⟩,⟨Z1945,Z5797,Z1945,Z1945⟩,⟨(R u113 Z2603 113),Z7161,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z561,(R (R Z4365 u63 63) u127 127),Z561,Z561⟩,⟨Z1381,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1381,Z1381⟩,⟨Z2152,Z6194,Z2152,Z2152⟩,⟨(R Z2836 u103 103),(R (R Z7414 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 (R Z3207 u125 125) 126),Z7699,(R u1 Z45 1)⟩,⟨Z907,Z4941,Z907,Z907⟩,⟨(R u93 Z1496 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2303 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z281,Z3570,Z281,Z281⟩,⟨(R Z1038 u88 88),Z5075,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1787 u36 36),(R (R Z5607 u63 63) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2490 49),(R Z7030 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z491,Z3830,Z491,Z491⟩,⟨(R u24 Z1219 24),Z5204,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1968,Z5839,Z1968,Z1968⟩,⟨(R u100 Z2666 100),Z7239,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4511 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1404,Z5329,Z1404,Z1404⟩,⟨Z2182,(R (R Z6311 u16 16) u80 80),Z2182,Z2182⟩,⟨Z2868,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3333,Z7735,(R u1 Z99 1)⟩,⟨Z959,Z4968,Z959,Z959⟩,⟨(R u93 Z1534 93),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),Z6811,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z305 8),Z3641,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u24 Z1108 24),Z5108,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u100 Z1854 100),Z5675,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2522,(R (R Z7073 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z509,Z4100,Z509,Z509⟩,⟨Z1328,Z5229,Z1328,Z1328⟩,⟨Z2001,Z5986,Z2001,Z2001⟩,⟨Z2753,(R (R Z7305 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z615,Z4608,Z615,Z615⟩,⟨Z1421,Z5357,Z1421,Z1421⟩,⟨Z2212,Z6366,Z2212,Z2212⟩,⟨(R u113 Z2928 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z139,Z3413,Z7797,Z139⟩,⟨(R u24 Z990 24),Z5008,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1606,(R (R Z5531 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z6885,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3710,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u24 Z1154 24),(R Z5140 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u100 Z1870 100),(R Z5727 u103 103),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u113 Z2555 113),Z7120,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z542,Z4239,Z542,Z542⟩,⟨Z1349,Z5253,Z1349,Z1349⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z6110 u16 16) u80 80),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u126 Z2775 126),Z7379,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4691 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1444,(R Z5390 u103 103),Z1444,Z1444⟩,⟨Z2238,(R Z6567 u64 64),Z2238,Z2238⟩,⟨(R u60 Z3002 60),(R (R Z7481 u16 16) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3025 u63 63),Z7490,(R u1 Z7 1)⟩,⟨(R Z719 u80 80),(R (R Z4717 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1453,Z5398,Z1453,Z1453⟩,⟨Z2243,Z6606,Z2243,Z2243⟩⟩,⟨⟨(R Z165 u36 36),Z3433,(R Z7802 u64 64),(R Z165 u36 36)⟩,⟨(R u24 Z995 24),Z5024,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1655 u80 80),Z5538,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2397 45),(R Z6900 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3722,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1186,(R (R Z5147 u63 63) u127 127),Z1186,Z1186⟩,⟨(R u109 Z1906 109),(R (R Z5737 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2575,(R Z7136 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z547,Z4257,Z547,Z547⟩,⟨Z1356,Z5263,Z1356,Z1356⟩,⟨(R u109 Z2115 109),Z6134,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u126 Z2780 126),(R Z7397 u64 64),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u60 Z3068 60),Z7598,(R u65 Z32 65)⟩,⟨Z776,Z4924,Z776,Z776⟩,⟨(R u29 Z1479 29),Z5432,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u100 Z2277 100),(R (R Z6749 u16 16) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3495,(R Z7842 u64 64),(R u65 Z233 65)⟩,⟨Z1018,Z5058,Z1018,Z1018⟩,⟨(R Z1735 u36 36),(R (R Z5576 u63 63) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2469,Z6948,Z2469,Z2469⟩⟩,⟨⟨Z466,Z3765,Z466,Z466⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5186 u63 63) u127 127),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1950,Z5807,Z1950,Z1950⟩,⟨(R u113 Z2614 113),Z7181,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z567,(R Z4392 u103 103),Z567,Z567⟩,⟨Z1389,(R (R Z5309 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2160,Z6238,Z2160,Z2160⟩,⟨Z2841,(R (R Z7421 u16 16) u80 80),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u126 Z3306 126),Z7705,(R u65 Z66 65)⟩,⟨Z926,Z4948,Z926,Z926⟩,⟨(R u29 Z1503 29),Z5459,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z292,Z3593,Z292,Z292⟩,⟨(R u93 Z1070 93),Z5082,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1801 100),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2508 113),Z7057,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z498,Z3861,Z498,Z498⟩,⟨(R u29 Z1255 29),Z5213,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,(R (R Z5856 u63 63) u127 127),Z1973,Z1973⟩,⟨(R u49 Z2682 49),Z7266,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z594,Z4531,Z594,Z594⟩,⟨Z1410,Z5336,Z1410,Z1410⟩,⟨Z2187,(R (R Z6322 u16 16) u80 80),Z2187,Z2187⟩,⟨Z2877,(R (R Z7451 u16 16) u80 80),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3352,Z7774,(R u1 Z104 1)⟩,⟨Z969,Z4980,Z969,Z969⟩,⟨(R u29 Z1555 29),Z5495,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),Z6830,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z318,Z3651,Z318,Z318⟩,⟨Z1131,Z5116,Z1131,Z1131⟩,⟨(R u100 Z1859 100),Z5688,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2528 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z517,Z4154,Z517,Z517⟩,⟨Z1333,Z5236,Z1333,Z1333⟩,⟨Z2038,Z6006,Z2038,Z2038⟩,⟨(R Z2760 u62 62),Z7345,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4628 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1426 60),(R Z5365 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2222,(R Z6398 u64 64),Z2222,Z2222⟩,⟨Z2946,(R (R Z7468 u16 16) u80 80),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3047 u124 124) u127 127),(R Z7500 u64 64),(R u65 Z19 65)⟩,⟨Z724,Z4904,Z724,Z724⟩,⟨(R Z1462 u124 124),Z5404,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2249,(R (R Z6716 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨Z181,Z3452,Z7806,Z181⟩,⟨Z999,(R Z5030 u103 103),Z999,Z999⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5554,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6932 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3735,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1192,Z5160,Z1192,Z1192⟩,⟨Z1930,Z5743,Z1930,Z1930⟩,⟨(R u49 Z2579 49),Z7145,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z554,Z4326,Z554,Z554⟩,⟨Z1360,Z5279,Z1360,Z1360⟩,⟨(R u109 Z2128 109),Z6154,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2808 u63 63),(R (R Z7403 u16 16) u80 80),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u60 Z3078 60) u64 64),(R Z7617 u64 64),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4931,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1486 93),Z5438,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u100 Z2286 100),Z6765,(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨(R u8 Z249 8),Z3505,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1025,Z5064,Z1025,Z1025⟩,⟨(R u100 Z1750 100),Z5587,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2478,Z6986,Z2478,Z2478⟩⟩,⟨⟨Z475,Z3799,Z475,Z475⟩,⟨(R u24 Z1212 24),Z5195,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1956,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1956,Z1956⟩,⟨Z2626,(R (R Z7194 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z574,(R (R Z4420 u63 63) u127 127),Z574,Z574⟩,⟨Z1393,Z5318,Z1393,Z1393⟩,⟨Z2171,Z6270,Z2171,Z2171⟩,⟨(R u24 Z2847 24),(R (R Z7436 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3320,Z7710,(R u65 Z70 65)⟩,⟨Z932,Z4957,Z932,Z932⟩,⟨(R u93 Z1527 93),Z5474,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2321 109),Z6799,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3615,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1083 93),Z5088,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1847 100),(R (R Z5646 u63 63) u127 127),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2513 113),Z7064,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z502,Z3875,Z502,Z502⟩,⟨(R u93 Z1292 93),Z5217,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1983,Z5954,Z1983,Z1983⟩,⟨(R u113 Z2719 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z605,(R (R Z4550 u63 63) u127 127),Z605,Z605⟩,⟨Z1414,Z5343,Z1414,Z1414⟩,⟨Z2198,(R (R Z6341 u16 16) u80 80),Z2198,Z2198⟩,⟨(R Z2888 u88 88),(R (R Z7455 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3366,Z7778,(R u65 Z118 65)⟩,⟨Z981,Z4995,Z981,Z981⟩,⟨(R u29 Z1567 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2360 109),Z6835,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3677,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1142 u88 88),Z5122,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u100 Z1863 100),(R (R Z5701 u63 63) u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2532 49),(R Z7094 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z522,(R (R Z4186 u63 63) u127 127),Z522,Z522⟩,⟨Z1341,Z5242,Z1341,Z1341⟩,⟨(R u8 Z2045 8),(R Z6026 u64 64),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u126 Z2768 126),Z7362,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1430,Z5369,Z1430,Z1430⟩,⟨Z2230,Z6422,Z2230,Z2230⟩,⟨(R u126 Z2979 126),(R (R Z7472 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 Z3054 60),Z7532,(R u65 Z23 65)⟩,⟨(R Z748 u16 16),Z4912,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5414 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2258 60),(R (R Z6733 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R Z188 u72 72),Z3460,Z7818,(R Z188 u72 72)⟩,⟨Z1003,Z5037,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5561 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2456 u64 64),(R (R Z6937 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z3756,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5171 u63 63) u103 103) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1940,(R Z5791 u103 103),Z1940,Z1940⟩,⟨(R u49 Z2590 49),Z7152,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z558,(R Z4338 u103 103),Z558,Z558⟩,⟨Z1374,(R Z5286 u103 103),Z1374,Z1374⟩,⟨Z2145,(R (R Z6174 u16 16) u80 80),Z2145,Z2145⟩,⟨Z2820,(R (R Z7409 u16 16) u80 80),Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 Z3199 126),Z7688,(R u1 Z42 1)⟩,⟨Z894,Z4938,Z894,Z894⟩,⟨(R u93 Z1491 93),Z5445,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2299 45),Z6777,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3564,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1035,Z5069,Z1035,Z1035⟩,⟨Z1756,(R Z5600 u103 103),Z1756,Z1756⟩,⟨(R Z2485 u80 80),Z7014,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z486,Z3818,Z486,Z486⟩,⟨(R u24 Z1216 24),(R Z5200 u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1964,(R Z5828 u103 103),Z1964,Z1964⟩,⟨(R u100 Z2660 100),(R (R Z7200 u16 16) u80 80),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z581,(R (R Z4468 u63 63) u127 127),Z581,Z581⟩,⟨Z1400,Z5323,Z1400,Z1400⟩,⟨Z2178,(R (R Z6298 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u24 Z2856 24),(R (R Z7440 u16 16) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3326,Z7716,(R u1 Z90 1)⟩,⟨Z941,Z4962,Z941,Z941⟩,⟨(R u93 Z1531 93),(R Z5481 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6805 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z300,Z3632,Z300,Z300⟩,⟨(R u24 Z1096 24),(R (R Z5101 u63 63) u127 127),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u100 Z1851 100),Z5659,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2517 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z506,(R Z4092 u103 103),Z506,Z506⟩,⟨Z1321,Z5224,Z1321,Z1321⟩,⟨Z1994,(R (R Z5970 u16 16) u80 80),Z1994,Z1994⟩,⟨Z2734,(R (R Z7301 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z612 u80 80),(R Z4592 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1418,Z5352,Z1418,Z1418⟩,⟨Z2209,Z6350,Z2209,Z2209⟩,⟨(R Z2892 u88 88),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3395,Z7784,(R u65 Z128 65)⟩,⟨Z986,(R Z5004 u103 103),Z986,Z986⟩,⟨(R u93 Z1590 93),Z5526,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2364 109),Z6861,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3684,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1146,Z5131,Z1146,Z1146⟩,⟨(R u100 Z1867 100),Z5720,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2552 113),Z7103,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z536,Z4219,Z536,Z536⟩,⟨Z1345,Z5249,Z1345,Z1345⟩,⟨(R u100 Z2068 100),(R (R Z6043 u16 16) u80 80),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2772,Z7370,Z2772,Z2772⟩⟩,⟨⟨(R Z692 u16 16),Z4655,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1440,Z5384,Z1440,Z1440⟩,⟨Z2235,Z6534,Z2235,Z2235⟩,⟨(R u126 Z2991 126),(R (R Z7476 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u60 Z3061 60),(R Z7556 u64 64),(R u65 Z27 65)⟩,⟨(R Z771 u80 80),Z4917,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1473 29),Z5425,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u100 Z2270 100),Z6742,(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3467,Z7828,(R u65 Z221 65)⟩,⟨(R u24 Z1007 24),Z5047,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1712,Z5567,Z1712,Z1712⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6941 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z455,Z3761,Z455,Z455⟩,⟨(R u24 Z1203 24),(R (R Z5177 u63 63) u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1946,(R (R Z5801 u63 63) u127 127),Z1946,Z1946⟩,⟨(R u113 Z2604 113),(R Z7169 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z562,(R (R Z4366 u63 63) u127 127),Z562,Z562⟩,⟨Z1383,Z5292,Z1383,Z1383⟩,⟨Z2156,Z6202,Z2156,Z2156⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7415 u16 16) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 (R Z3208 u125 125) 126),Z7700,(R u65 Z62 65)⟩,⟨Z920,Z4943,Z920,Z920⟩,⟨(R (R u93 Z1499 93) u125 125),Z5455,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2306 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z282,Z3572,Z282,Z282⟩,⟨Z1039,Z5076,Z1039,Z1039⟩,⟨(R Z1788 u36 36),Z5619,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2491 49),(R Z7036 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z492,Z3854,Z492,Z492⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R Z5207 u63 63) u127 127),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1969,(R (R Z5842 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2667,Z7240,Z2667,Z2667⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4512 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1406,(R Z5332 u103 103),Z1406,Z1406⟩,⟨Z2183,(R (R Z6314 u16 16) u80 80),Z2183,Z2183⟩,⟨Z2869,(R (R Z7444 u16 16) u80 80),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3335,Z7741,(R u1 Z100 1)⟩,⟨Z960,Z4972,Z960,Z960⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5488,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2333 45),Z6812,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3642,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u24 Z1111 24),Z5109,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u100 Z1855 100),(R (R Z5679 u63 63) u127 127),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2523 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z510,(R (R Z4119 u63 63) u127 127),Z510,Z510⟩,⟨Z1329,Z5230,Z1329,Z1329⟩,⟨Z2030,Z5990,Z2030,Z2030⟩,⟨(R Z2755 u62 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4619 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1422 60),Z5358,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2214,Z6374,Z2214,Z2214⟩,⟨(R u113 Z2933 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨Z141,Z3422,Z7798,Z141⟩,⟨Z991,(R (R Z5011 u63 63) u127 127),Z991,Z991⟩,⟨(R (R Z1629 u16 16) u64 64),Z5533,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2384 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u8 Z357 8),Z3715,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u24 Z1155 24),Z5141,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1871,(R Z5728 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2556 113),Z7121,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z543,Z4240,Z543,Z543⟩,⟨Z1350,Z5254,Z1350,Z1350⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨Z2776,(R Z7382 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z696,(R (R Z4692 u63 63) u127 127),Z696,Z696⟩,⟨Z1445,(R Z5392 u103 103),Z1445,Z1445⟩,⟨Z2239,Z6570,Z2239,Z2239⟩,⟨(R u60 Z3003 60),(R (R Z7484 u16 16) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3041,Z7494,(R u1 Z11 1)⟩,⟨(R Z720 u80 80),(R (R Z4718 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1456,Z5399,Z1456,Z1456⟩,⟨(R u60 Z2245 60),Z6614,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨Z175,Z3434,Z7803,Z175⟩,⟨(R u24 Z996 24),Z5025,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5541 u63 63) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2409 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z366 8),Z3724,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1187,(R Z5157 u103 103),Z1187,Z1187⟩,⟨(R u109 Z1917 109),Z5738,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2576 49),Z7137,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z548,Z4296,Z548,Z548⟩,⟨Z1357,Z5264,Z1357,Z1357⟩,⟨(R u109 Z2116 109),Z6138,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2783,(R (R Z7398 u16 16) u80 80),Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u60 Z3072 60),Z7599,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4928,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1483 29),Z5434,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u100 Z2279 100),Z6753,(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3496,(R Z7851 u64 64),(R u65 Z239 65)⟩,⟨Z1019,Z5059,Z1019,Z1019⟩,⟨(R Z1736 u36 36),Z5577,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2472,Z6953,Z2472,Z2472⟩⟩,⟨⟨Z471,Z3793,Z471,Z471⟩,⟨(R u24 Z1208 24),(R (R Z5189 u63 63) u127 127),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1951,(R (R Z5810 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u113 Z2615 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z568,(R (R Z4417 u63 63) u127 127),Z568,Z568⟩,⟨Z1390,Z5313,Z1390,Z1390⟩,⟨Z2162,Z6242,Z2162,Z2162⟩,⟨Z2843,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3310,Z7706,(R u65 Z67 65)⟩,⟨Z927,(R (R Z4951 u63 63) u127 127),Z927,Z927⟩,⟨(R u29 Z1505 29),Z5460,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z293,Z3594,Z293,Z293⟩,⟨(R u93 Z1076 93),Z5083,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1817 u103 103),Z5633,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2509 113),Z7059,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z499,Z3864,Z499,Z499⟩,⟨(R u93 Z1281 93),(R Z5214 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,(R (R Z5859 u63 63) u127 127),Z1974,Z1974⟩,⟨(R u113 Z2708 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z595,Z4534,Z595,Z595⟩,⟨Z1411,(R (R Z5339 u63 63) u127 127),Z1411,Z1411⟩,⟨Z2188,(R (R Z6323 u16 16) u80 80),Z2188,Z2188⟩,⟨Z2878,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3357,(R Z7775 u64 64),(R u65 Z115 65)⟩,⟨Z970,Z4986,Z970,Z970⟩,⟨(R u29 Z1556 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2357 109),Z6831,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z320,Z3671,Z320,Z320⟩,⟨Z1138,Z5118,Z1138,Z1138⟩,⟨(R u100 Z1860 100),(R (R Z5692 u63 63) u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2529 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z518,Z4156,Z518,Z518⟩,⟨Z1335,Z5238,Z1335,Z1335⟩,⟨(R u8 Z2039 8),Z6014,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u126 Z2762 126),Z7346,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4635 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1427,Z5366,Z1427,Z1427⟩,⟨Z2224,Z6410,Z2224,Z2224⟩,⟨(R u60 Z2949 60),(R (R Z7469 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3048 u124 124) u127 127),Z7513,(R u65 Z20 65)⟩,⟨(R Z745 u16 16),Z4905,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1463 u124 124),(R (R Z5407 u63 63) u127 127),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u60 Z2252 60),Z6729,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R u100 Z182 100),Z3454,(R Z7807 u64 64),(R u100 Z182 100)⟩,⟨(R u24 Z1000 24),(R Z5032 u103 103),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5558 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,(R (R Z6933 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z408 1),Z3737,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1193,(R (R Z5164 u63 63) u127 127),Z1193,Z1193⟩,⟨Z1931,(R (R Z5746 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u49 Z2587 49),Z7148,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z555,Z4328,Z555,Z555⟩,⟨Z1362,Z5280,Z1362,Z1362⟩,⟨Z2133,Z6155,Z2133,Z2133⟩,⟨(R Z2809 u63 63),(R (R Z7404 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 Z3195 126),(R Z7622 u64 64),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4932,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1487 93),Z5439,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2291 u124 124),Z6768,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u8 Z251 8),Z3506,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1029,(R Z5065 u103 103),Z1029,Z1029⟩,⟨(R u100 Z1751 100),Z5589,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2482,Z6990,Z2482,Z2482⟩⟩,⟨⟨Z476,Z3811,Z476,Z476⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5196,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1957,(R Z5823 u103 103),Z1957,Z1957⟩,⟨Z2628,(R (R Z7195 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z575,Z4428,Z575,Z575⟩,⟨Z1394,Z5320,Z1394,Z1394⟩,⟨Z2172,Z6278,Z2172,Z2172⟩,⟨(R u24 Z2850 24),(R (R Z7437 u16 16) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3321,Z7712,(R u65 Z71 65)⟩,⟨Z933,Z4959,Z933,Z933⟩,⟨(R u93 Z1528 93),Z5475,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2322 109),Z6800,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3618,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1088 93),Z5090,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u100 Z1848 100),(R (R Z5649 u63 63) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2514 113),Z7066,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z503,Z3881,Z503,Z503⟩,⟨(R u93 Z1293 93),Z5218,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1984,Z5958,Z1984,Z1984⟩,⟨(R u113 Z2720 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z606,(R (R Z4551 u63 63) u127 127),Z606,Z606⟩,⟨Z1415,Z5345,Z1415,Z1415⟩,⟨Z2199,(R (R Z6342 u16 16) u80 80),Z2199,Z2199⟩,⟨(R Z2889 u88 88),(R (R Z7456 u16 16) u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3370,Z7779,(R u65 Z125 65)⟩,⟨Z983,Z4997,Z983,Z983⟩,⟨(R u93 Z1580 93),Z5516,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6837,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3679,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1143 u88 88),Z5123,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u100 Z1864 100),(R (R Z5704 u63 63) u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2549 113),Z7098,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z528,(R (R Z4187 u63 63) u127 127),Z528,Z528⟩,⟨Z1342,Z5243,Z1342,Z1342⟩,⟨(R u8 Z2046 8),Z6030,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u126 Z2769 126),Z7363,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1431 60),(R (R Z5372 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2231,Z6426,Z2231,Z2231⟩,⟨Z2982,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u60 Z3055 60),Z7533,(R u65 Z24 65)⟩,⟨Z750,(R Z4913 u103 103),Z750,Z750⟩,⟨(R u29 Z1469 29),Z5419,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2261 60),Z6734,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z194,Z3462,Z7820,Z194⟩,⟨Z1004,(R (R Z5041 u63 63) u127 127),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5562 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2457 u16 16),(R (R Z6938 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z441 65),Z3758,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1198 u88 88),Z5172,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1942,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1942,Z1942⟩,⟨(R u49 Z2591 49),Z7154,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z559,Z4350,Z559,Z559⟩,⟨Z1377,(R Z5287 u103 103),Z1377,Z1377⟩,⟨Z2150,Z6178,Z2150,Z2150⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 (R Z3205 u125 125) 126),Z7697,(R u1 Z43 1)⟩,⟨Z905,Z4939,Z905,Z905⟩,⟨(R u93 Z1493 93),Z5449,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2300 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3566,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1036 u88 88),(R (R Z5072 u63 63) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1763,Z5601,Z1763,Z1763⟩,⟨(R Z2486 u80 80),(R Z7015 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z488,Z3821,Z488,Z488⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5201,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1966,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1966,Z1966⟩,⟨Z2661,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z585,Z4491,Z585,Z585⟩,⟨Z1401,(R (R Z5326 u63 63) u127 127),Z1401,Z1401⟩,⟨Z2179,(R (R Z6306 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u24 Z2859 24),(R (R Z7441 u16 16) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3327,Z7719,(R u1 Z91 1)⟩,⟨Z957,(R (R Z4965 u63 63) u127 127),Z957,Z957⟩,⟨(R u93 Z1532 93),(R Z5483 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,Z6807,Z2329,Z2329⟩⟩,⟨⟨(R u8 Z302 8),Z3633,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u24 Z1106 24),Z5104,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u100 Z1852 100),(R (R Z5662 u63 63) u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2518 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z507,Z4096,Z507,Z507⟩,⟨Z1322,(R Z5227 u103 103),Z1322,Z1322⟩,⟨Z1996,Z5974,Z1996,Z1996⟩,⟨Z2744,(R (R Z7302 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R Z613 u80 80),Z4595,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1419,Z5354,Z1419,Z1419⟩,⟨Z2210,Z6358,Z2210,Z2210⟩,⟨(R u113 Z2921 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3399,Z7785,(R u65 Z129 65)⟩,⟨Z988,Z5005,Z988,Z988⟩,⟨(R u93 Z1591 93),Z5527,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z6862 u64 64),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R Z352 u103 103),Z3688,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1147 u88 88),Z5133,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u100 Z1868 100),(R (R Z5724 u63 63) u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2553 113),(R Z7106 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z539,(R Z4224 u103 103),Z539,Z539⟩,⟨Z1347,(R Z5250 u103 103),Z1347,Z1347⟩,⟨Z2070,Z6102,Z2070,Z2070⟩,⟨Z2773,Z7375,Z2773,Z2773⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4671 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1441,Z5385,Z1441,Z1441⟩,⟨Z2236,Z6538,Z2236,Z2236⟩,⟨(R Z2996 u124 124),(R (R Z7477 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u60 Z3062 60),Z7579,(R u65 Z28 65)⟩,⟨(R Z772 u80 80),(R (R Z4920 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1474 29),Z5426,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2272,Z6746,Z2272,Z2272⟩⟩,⟨⟨(R u65 Z226 65),Z3488,Z7830,(R u65 Z226 65)⟩,⟨(R u24 Z1008 24),(R (R Z5050 u63 63) u127 127),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1729,Z5568,Z1729,Z1729⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6942 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z459,Z3762,Z459,Z459⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5179,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1947,Z5802,Z1947,Z1947⟩,⟨(R u113 Z2605 113),(R Z7172 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z563,(R (R Z4367 u63 63) u127 127),Z563,Z563⟩,⟨Z1384,(R (R Z5297 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2157,Z6210,Z2157,Z2157⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7416 u16 16) u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 (R Z3209 u125 125) 126),Z7701,(R u65 Z63 65)⟩,⟨Z921,Z4945,Z921,Z921⟩,⟨Z1500,(R Z5456 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2312 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z283,Z3575,Z283,Z283⟩,⟨(R Z1040 u88 88),Z5077,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1789 u36 36),Z5620,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2505 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z495,Z3856,Z495,Z495⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5208,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1970,(R (R Z5846 u63 63) u127 127),Z1970,Z1970⟩,⟨(R u100 Z2670 100),Z7241,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R Z590 u16 16),Z4520,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1407,Z5333,Z1407,Z1407⟩,⟨Z2184,(R (R Z6315 u16 16) u80 80),Z2184,Z2184⟩,⟨Z2871,(R (R Z7445 u16 16) u80 80),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3339,(R Z7747 u64 64),(R u1 Z101 1)⟩,⟨Z962,Z4973,Z962,Z962⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5489,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2334 45),Z6815,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z309 8),Z3644,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1114,Z5110,Z1114,Z1114⟩,⟨(R u100 Z1856 100),(R Z5682 u103 103),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2524 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z511,(R (R Z4120 u63 63) u127 127),Z511,Z511⟩,⟨Z1330,Z5231,Z1330,Z1330⟩,⟨Z2032,Z5994,Z2032,Z2032⟩,⟨(R Z2756 u62 62),Z7309,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4620 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1423 60),Z5359,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2217,Z6378,Z2217,Z2217⟩,⟨(R u113 Z2934 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3424,Z7799,(R u8 Z146 8)⟩,⟨Z992,(R Z5021 u103 103),Z992,Z992⟩,⟨Z1639,(R Z5534 u103 103),Z1639,Z1639⟩,⟨(R u45 Z2386 45),Z6892,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3716,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u24 Z1157 24),Z5142,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u45 Z1873 45),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2557 113),Z7122,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z544,(R (R Z4250 u63 63) u127 127),Z544,Z544⟩,⟨Z1353,(R (R Z5257 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u45 Z2084 45),Z6118,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u126 Z2777 126),Z7386,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z714,(R (R Z4706 u63 63) u127 127),Z714,Z714⟩,⟨Z1447,(R Z5393 u103 103),Z1447,Z1447⟩,⟨Z2240,Z6578,Z2240,Z2240⟩,⟨(R u60 Z3007 60),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3045,Z7495,(R u1 Z16 1)⟩,⟨(R Z721 u80 80),(R (R Z4719 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1460,(R (R Z5402 u63 63) u127 127),Z1460,Z1460⟩,⟨Z2246,(R Z6626 u64 64),Z2246,Z2246⟩⟩,⟨⟨(R u100 Z176 100),Z3439,Z7804,(R u100 Z176 100)⟩,⟨Z997,(R (R Z5028 u63 63) u127 127),Z997,Z997⟩,⟨(R (R Z1657 u80 80) u88 88),Z5552,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2412 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3726,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1190,Z5158,Z1190,Z1190⟩,⟨(R Z1920 u103 103),Z5739,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2577 49),Z7138,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z550,(R (R Z4312 u63 63) u127 127),Z550,Z550⟩,⟨Z1358,(R (R Z5267 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u109 Z2121 109),Z6142,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2787,(R (R Z7400 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨Z35,(R (R u60 Z3075 60) u64 64),Z7608,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4929 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1484 93),(R Z5435 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2281,Z6757,Z2281,Z2281⟩⟩,⟨⟨Z244,Z3498,Z244,Z244⟩,⟨Z1023,Z5060,Z1023,Z1023⟩,⟨Z1737,(R (R Z5580 u63 63) u127 127),Z1737,Z1737⟩,⟨Z2473,(R Z6958 u64 64),Z2473,Z2473⟩⟩,⟨⟨Z472,Z3794,Z472,Z472⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5193,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1953,(R (R Z5813 u63 63) u127 127),Z1953,Z1953⟩,⟨(R u113 Z2616 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z569,(R (R Z4418 u63 63) u127 127),Z569,Z569⟩,⟨Z1391,Z5315,Z1391,Z1391⟩,⟨Z2166,Z6254,Z2166,Z2166⟩,⟨(R u24 Z2844 24),(R (R Z7434 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3315 u124 124) u127 127),Z7708,(R u65 Z68 65)⟩,⟨Z930,Z4952,Z930,Z930⟩,⟨(R u29 Z1506 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),Z6793,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3613,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1077 93),Z5084,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1845 100),(R (R Z5637 u63 63) u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2511 113),Z7060,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z500,Z3866,Z500,Z500⟩,⟨(R u93 Z1286 93),Z5215,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,(R (R Z5865 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u113 Z2713 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z599,Z4538,Z599,Z599⟩,⟨Z1412,Z5340,Z1412,Z1412⟩,⟨Z2189,(R (R Z6326 u16 16) u80 80),Z2189,Z2189⟩,⟨Z2880,(R (R Z7453 u16 16) u80 80),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3359,Z7776,(R u65 Z116 65)⟩,⟨Z979,(R (R Z4990 u63 63) u127 127),Z979,Z979⟩,⟨(R u29 Z1564 29),Z5499,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6832,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z340,Z3672,Z340,Z340⟩,⟨Z1139,(R Z5119 u103 103),Z1139,Z1139⟩,⟨(R u100 Z1861 100),Z5693,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u49 Z2530 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z519,(R Z4160 u103 103),Z519,Z519⟩,⟨Z1336,(R Z5239 u103 103),Z1336,Z1336⟩,⟨(R u8 Z2040 8),Z6018,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2763,Z7347,Z2763,Z2763⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4636 u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u60 Z1428 60),Z5367,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2225,Z6414,Z2225,Z2225⟩,⟨(R u60 Z2962 60),(R (R Z7470 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3050 u124 124) u127 127),Z7515,(R u65 Z21 65)⟩,⟨(R Z746 u16 16),Z4906,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1464 u124 124),Z5408,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u60 Z2254 60),(R Z6730 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨(R u100 Z183 100),Z3455,Z7808,(R u100 Z183 100)⟩,⟨(R u24 Z1001 24),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5559 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2440,(R (R Z6935 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨Z429,Z3738,Z429,Z429⟩,⟨(R Z1195 u88 88),(R Z5165 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1936,(R (R Z5749 u63 63) u127 127),Z1936,Z1936⟩,⟨(R u49 Z2588 49),Z7150,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z556,Z4334,Z556,Z556⟩,⟨Z1368,(R (R Z5284 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2136,(R Z6167 u64 64),Z2136,Z2136⟩,⟨Z2810,(R (R Z7405 u16 16) u80 80),Z2810,Z2810⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u126 Z3197 126),(R Z7629 u64 64),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4936 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1489 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z6771,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z255,Z3545,Z255,Z255⟩,⟨Z1030,Z5066,Z1030,Z1030⟩,⟨(R u100 Z1752 100),Z5593,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2483 u80 80),Z7001,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z478,Z3813,Z478,Z478⟩,⟨(R u24 Z1214 24),Z5197,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1960,(R Z5824 u103 103),Z1960,Z1960⟩,⟨(R u60 Z2646 60),(R (R Z7196 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z579,Z4447,Z579,Z579⟩,⟨Z1395,Z5321,Z1395,Z1395⟩,⟨Z2175,Z6282,Z2175,Z2175⟩,⟨Z2852,(R (R Z7438 u16 16) u80 80),Z2852,Z2852⟩⟩⟩,⟨⟨⟨Z88,Z3323,Z7714,Z88⟩,⟨Z934,Z4960,Z934,Z934⟩,⟨(R u93 Z1529 93),Z5476,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2324 109),Z6803,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z298,Z3619,Z298,Z298⟩,⟨Z1091,Z5095,Z1091,Z1091⟩,⟨(R u100 Z1849 100),Z5656,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2515 113),(R Z7067 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z504,Z4056,Z504,Z504⟩,⟨Z1304,(R (R Z5221 u63 63) u127 127),Z1304,Z1304⟩,⟨Z1987,Z5962,Z1987,Z1987⟩,⟨(R u113 Z2726 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z607,(R (R Z4552 u63 63) u127 127),Z607,Z607⟩,⟨Z1416,Z5347,Z1416,Z1416⟩,⟨Z2203,(R (R Z6343 u16 16) u80 80),Z2203,Z2203⟩,⟨(R Z2890 u88 88),(R (R Z7457 u16 16) u80 80),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3392,(R Z7781 u64 64),(R u65 Z126 65)⟩,⟨Z984,(R (R Z5001 u63 63) u127 127),Z984,Z984⟩,⟨(R u93 Z1581 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2362 109),Z6856,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3680,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1144 u88 88),(R (R Z5126 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u100 Z1865 100),(R Z5717 u103 103),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u113 Z2550 113),Z7099,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z530,(R (R Z4188 u63 63) u127 127),Z530,Z530⟩,⟨Z1343,(R (R Z5246 u63 63) u127 127),Z1343,Z1343⟩,⟨(R u8 Z2050 8),(R (R Z6041 u16 16) u80 80),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2770,Z7364,Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4651,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1432 60),(R Z5382 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2232,Z6434,Z2232,Z2232⟩,⟨(R u126 Z2989 126),(R (R Z7474 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u60 Z3056 60),Z7536,(R u65 Z25 65)⟩,⟨Z767,Z4915,Z767,Z767⟩,⟨(R u29 Z1471 29),Z5420,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2264 u36 36),Z6735,(R Z2264 u36 36),(R Z2264 u36 36)⟩⟩,⟨⟨(R u1 Z195 1),Z3463,Z7821,(R u1 Z195 1)⟩,⟨Z1005,Z5043,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6939 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z3759,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1199 u88 88),Z5173,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1943,Z5796,Z1943,Z1943⟩,⟨(R u113 Z2602 113),Z7156,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z560,Z4354,Z560,Z560⟩,⟨Z1380,(R Z5288 u103 103),Z1380,Z1380⟩,⟨Z2151,Z6182,Z2151,Z2151⟩,⟨(R Z2835 u127 127),(R (R Z7412 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 (R Z3206 u125 125) 126),Z7698,(R u1 Z44 1)⟩,⟨Z906,Z4940,Z906,Z906⟩,⟨(R u93 Z1494 93),Z5450,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2302 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z267,Z3569,Z267,Z267⟩,⟨(R Z1037 u88 88),Z5073,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1765,Z5603,Z1765,Z1765⟩,⟨(R Z2487 u80 80),(R Z7021 u64 64),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z489,Z3823,Z489,Z489⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5203,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1967,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1967,Z1967⟩,⟨(R u100 Z2664 100),Z7209,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R Z586 u16 16),Z4492,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1402,Z5328,Z1402,Z1402⟩,⟨Z2180,(R (R Z6310 u16 16) u80 80),Z2180,Z2180⟩,⟨Z2867,(R (R Z7442 u16 16) u80 80),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3328,Z7730,(R u1 Z92 1)⟩,⟨Z958,Z4966,Z958,Z958⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5484 u103 103),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2330 45),Z6810,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z304 8),Z3639,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u24 Z1107 24),Z5106,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u100 Z1853 100),Z5674,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2521 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z508,Z4099,Z508,Z508⟩,⟨Z1327,Z5228,Z1327,Z1327⟩,⟨Z1999,Z5978,Z1999,Z1999⟩,⟨Z2750,(R (R Z7303 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R Z614 u80 80),Z4603,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1420 60),(R Z5355 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2211,Z6362,Z2211,Z2211⟩,⟨(R u113 Z2927 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3410,(R Z7796 u64 64),(R u65 Z130 65)⟩,⟨Z989,Z5007,Z989,Z989⟩,⟨(R u93 Z1593 93),Z5528,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2382,(R Z6873 u64 64),Z2382,Z2382⟩⟩,⟨⟨(R u8 Z354 8),Z3708,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1148,(R (R Z5137 u63 63) u127 127),Z1148,Z1148⟩,⟨(R u100 Z1869 100),(R Z5725 u103 103),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2554 113),Z7119,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z541,Z4232,Z541,Z541⟩,⟨Z1348,Z5251,Z1348,Z1348⟩,⟨(R u100 Z2073 100),Z6106,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 Z2774 126),Z7377,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4672 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1442,(R (R Z5389 u63 63) u127 127),Z1442,Z1442⟩,⟨Z2237,Z6546,Z2237,Z2237⟩,⟨Z2999,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u60 Z3066 60),Z7582,(R u65 Z29 65)⟩,⟨(R Z773 u80 80),Z4921,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1475 29),Z5427,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u100 Z2273 100),(R Z6747 u64 64),(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3489,(R Z7832 u64 64),(R u65 Z227 65)⟩,⟨Z1009,(R (R Z5053 u63 63) u127 127),Z1009,Z1009⟩,⟨(R Z1733 u36 36),(R (R Z5571 u63 63) u127 127),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2466,(R (R Z6944 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z462,Z3763,Z462,Z462⟩,⟨(R u24 Z1205 24),(R (R Z5182 u63 63) u127 127),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1948,Z5803,Z1948,Z1948⟩,⟨(R u113 Z2612 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z564,(R (R Z4368 u63 63) u127 127),Z564,Z564⟩,⟨Z1385,(R (R Z5302 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2158,(R Z6231 u64 64),Z2158,Z2158⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7417 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 Z3304 126),Z7702,(R u65 Z64 65)⟩,⟨Z922,Z4946,Z922,Z922⟩,⟨(R u29 Z1501 29),Z5457,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z290,Z3578,Z290,Z290⟩,⟨(R Z1041 u88 88),Z5079,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u100 Z1799 100),(R (R Z5624 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2506 113),(R Z7052 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z496,Z3859,Z496,Z496⟩,⟨(R u24 Z1223 24),Z5209,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z1971,(R (R Z5849 u63 63) u127 127),Z1971,Z1971⟩,⟨(R u100 Z2673 100),Z7259,(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4522 u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1408,Z5334,Z1408,Z1408⟩,⟨Z2185,(R (R Z6318 u16 16) u80 80),Z2185,Z2185⟩,⟨Z2872,(R (R Z7446 u16 16) u80 80),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3341,(R Z7753 u64 64),(R u1 Z102 1)⟩,⟨Z967,(R (R Z4978 u63 63) u127 127),Z967,Z967⟩,⟨Z1553,Z5490,Z1553,Z1553⟩,⟨(R u45 Z2336 45),Z6816,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u8 Z310 8),Z3645,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1127,Z5111,Z1127,Z1127⟩,⟨(R u100 Z1857 100),(R Z5683 u103 103),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2525 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z512,Z4130,Z512,Z512⟩,⟨Z1331,(R (R Z5234 u63 63) u127 127),Z1331,Z1331⟩,⟨Z2033,Z5998,Z2033,Z2033⟩,⟨Z2757,Z7313,Z2757,Z2757⟩⟩,⟨⟨Z618,(R Z4624 u103 103),Z618,Z618⟩,⟨Z1424,(R (R Z5362 u63 63) u127 127),Z1424,Z1424⟩,⟨Z2219,Z6386,Z2219,Z2219⟩,⟨(R u113 Z2939 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3427,Z7800,(R u8 Z152 8)⟩,⟨Z993,Z5022,Z993,Z993⟩,⟨(R (R Z1653 u80 80) u88 88),Z5536,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2393 45),Z6893,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u8 Z360 8),Z3718,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u24 Z1158 24),Z5143,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z1886 45),Z5733,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2558 113),Z7124,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z545,(R (R Z4251 u63 63) u127 127),Z545,Z545⟩,⟨Z1354,Z5259,Z1354,Z1354⟩,⟨(R u45 Z2090 45),Z6126,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u126 Z2778 126),Z7393,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z715,(R (R Z4707 u63 63) u127 127),Z715,Z715⟩,⟨Z1450,(R (R (R Z5396 u63 63) u103 103) u127 127),Z1450,Z1450⟩,⟨Z2241,Z6586,Z2241,Z2241⟩,⟨(R u60 Z3008 60),(R (R Z7486 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40365 ok40365)
