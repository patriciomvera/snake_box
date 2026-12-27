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
private def s27753 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 57349) (lf 57349)) (node (lf 126456052433063) (lf 123157382692916) (lf 126456052433063) (lf 126456052433063)) (node (lf 1026932878649892996) (lf 1153002877594271752) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7986798631) (lf 8707908139066776682552) (lf 7986798631) (lf 7986798631))) (node (node (lf 109960357789828) (lf 123155503644696) (lf 109960357789828) (lf 109960357789828)) (node (lf 131404458746023) (lf 1130537656016338952) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082829) (lf 6051171644292049518604) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 1153056760375722092) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980840616371656237060) (lf 116561118134336) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 135802102669491) (lf 1130504671606538262) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104422856248573974) (lf 9002839851673342902292) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 7986896983)) (node (node (lf 84122774184073) (lf 8264916051025648255006) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056371) (lf 1130537660042870852) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 8707610890496253411364) (lf 16980386013) (lf 16980386013)) (lf 3178765))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 9298167919530025418806) (lf 11745468587) (lf 11745468587)) (node (lf 126458200121478) (lf 9002749773083725561864) (lf 126458200121478) (lf 126458200121478)) (node (lf 7584161865) (lf 9002947964452679057476) (lf 7584161865) (lf 7584161865))) (node (node (lf 9887797112474035109892) (lf 95668115193886) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16308936883) (lf 1130517865075179532) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 7674674273965792755724) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 141303419363565)) (node (node (lf 7822122132367603810436) (lf 1966192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076626847213796245654) (lf 891802896575283236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101255881) (lf 9076861015148939018260) (lf 15101255881) (lf 15101255881)) (lf 206715971502136)) (node (node (lf 1269907) (lf 8265006123018195828766) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 1062963871671484496) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 1153029267752779812) (lf 15101321375) (lf 15101321375)) (lf 3490079))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906218155) (lf 8855446073854818779212) (lf 15906218155) (lf 15906218155)) (node (lf 14027399367) (lf 1153022668803866632) (lf 14027399367) (lf 14027399367)) (node (lf 16040943787) (lf 1153035867104346182) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603750411) (lf 116559775957036) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593222676) (lf 1130511268139532302) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131955422757064) (lf 9076473702282449567758) (lf 131955422757064) (lf 131955422757064)) (lf 17248952529)) (node (node (lf 118207768879251) (lf 7379508360984463310872) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543129) (lf 1130531060959739942) (lf 4362543129) (lf 4362543129)) (node (lf 680011) (lf 1153012774138593302) (lf 680011) (lf 680011)) (lf 9335178535360133824700)) (node (node (lf 999886538786652302) (lf 7822239236948668891180) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 1071986464089030764) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 9076843009546522525732) (lf 1925351) (lf 1925351)) (lf 3375413))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 11142112669538808283150) (lf 1130494775062216712) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1663051) (lf 8560226073697495678984) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 1153051260938453072) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013707411) (lf 1474612) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 1130517865612050452) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916741) (lf 8707908115977032499214) (lf 14295916741) (lf 14295916741)) (lf 7852433461)) (node (node (lf 7896026205551489900690) (lf 94568469331996) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499739) (lf 1062950677531951160) (lf 499739) (lf 499739)) (node (lf 2056395) (lf 1153035863883120662) (lf 2056395) (lf 2056395)) (lf 3187075)) (node (node (lf 1297089473536032792) (lf 100067235512366) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 17248559293) (lf 140754334679156) (lf 17248559293) (lf 17248559293)) (node (lf 15638241445) (lf 8707908129171172032550) (lf 15638241445) (lf 15638241445)) (lf 3547567)))) (node (node (node (node (lf 1161938600137375748) (lf 3244369) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3825524773) (lf 9298113875234985246772) (lf 3825524773) (lf 3825524773)) (node (lf 1468229559387750471) (lf 7674521149379438624776) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15638257863) (lf 9076897063737167347768) (lf 15638257863) (lf 15638257863))) (node (node (lf 1138699) (lf 94568469331996) (lf 1138699) (lf 1138699)) (node (lf 16174817455) (lf 140754333794312) (lf 16174817455) (lf 16174817455)) (node (lf 121510062301381) (lf 1153003977374351372) (lf 121510062301381) (lf 121510062301381)) (lf 1080995317913796782)) (node (node (lf 99516339626131) (lf 112163608428616) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 1130531059885998102) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038103) (lf 8560172037099036901396) (lf 14967038103) (lf 14967038103)) (lf 135805928259766)) (node (node (lf 10268893321) (lf 9297942726354516951070) (lf 10268893321) (lf 10268893321)) (node (lf 9224227824150015983770) (lf 1130517868967493702) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 7305739405685070168100) (lf 14832803997) (lf 14832803997)) (lf 3162383))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 138551351017536) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 8560036922513145774088) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461640) (lf 8781695121958818873412) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112710479093899) (lf 109961766567966) (lf 112710479093899) (lf 112710479093899)) (node (lf 1089971177462849682) (lf 1130533258238197772) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 62128917192781) (lf 8707754992490189996044) (lf 62128917192781) (lf 62128917192781)) (lf 141303419363537)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 1044925283906158628) (lf 3825655861) (lf 3825655861)) (node (lf 15101239449) (lf 6789140491931134230550) (lf 15101239449) (lf 15101239449)) (lf 2072701)) (node (node (lf 4093878285) (lf 9298077834343338311710) (lf 4093878285) (lf 4093878285)) (node (lf 12685058205) (lf 1130538760359821392) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457348688) (lf 9002902910864219226148) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178789))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 12684992677) (lf 9298167936022699835476) (lf 12684992677) (lf 12684992677)) (node (lf 13490512009) (lf 8707745983091911983112) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478765) (lf 1153049061244076102) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1215997190170861574) (lf 98967723868206) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 99517816152213) (lf 1130531059349127182) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 7231862345302922264590) (lf 1728595) (lf 1728595)) (lf 16577896691)) (node (node (lf 100615582834823) (lf 7822284261949826400280) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719541) (lf 1130537658029604902) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 7305793441184017317910) (lf 1827037) (lf 1827037)) (lf 210014103650366)) (node (node (lf 2080612377) (lf 9298023798844391161900) (lf 2080612377) (lf 2080612377)) (node (lf 12953575599) (lf 1130537662727225452) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 9076870031144286797860) (lf 1876069) (lf 1876069)) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3506559) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 1130511267736879112) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1679437) (lf 9076734907762302648328) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 1153056758496673872) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7748434236364146507923) (lf 138550545711156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1130533258775068692) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 9002686729286012026900) (lf 134704470319253) (lf 134704470319253)) (lf 139104664461493)) (node (node (lf 1253401) (lf 9297969746852769595420) (lf 1253401) (lf 1253401)) (node (lf 11584834534455200006170) (lf 1130537659237564472) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321749) (lf 9076861016248450646038) (lf 6510321749) (lf 6510321749)) (lf 3326211)) (node (node (lf 99517413499013) (lf 112161863598126) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 7305541231908302716936) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 9076897053841562697766) (lf 16443547845) (lf 16443547845)) (lf 3260741)))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 1138823) (lf 1138823)) (node (lf 7046897703) (lf 7822284278442500816950) (lf 7046897703) (lf 7046897703)) (node (lf 1468229559387742214) (lf 9076473698983914684424) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040911015) (lf 8560181070686570725444) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 105563585773596) (lf 13624254603) (lf 13624254603)) (node (lf 16107552940) (lf 738675560435449868) (lf 16107552940) (lf 16107552940)) (node (lf 121509793800333) (lf 7305649320498383061004) (lf 121509793800333) (lf 121509793800333)) (lf 1974385)) (node (node (lf 117108525703317) (lf 1671244) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968418983) (lf 1130538756467507222) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 8560226080294565445652) (lf 135804116164807) (lf 135804116164807)) (lf 7986913385)) (node (node (lf 12416393365) (lf 8264952079822667284510) (lf 12416393365) (lf 12416393365)) (node (lf 8389140541) (lf 1130533262130511942) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 8781478931584518651940) (lf 1826911) (lf 1826911)) (lf 3195157))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 11068316684945203691532) (lf 9298167925027583557696) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729796874309) (lf 1153012773199069192) (lf 57729796874309) (lf 57729796874309)) (node (lf 131957033582792) (lf 9076861041537218084932) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 112711552966797) (lf 123155906297886) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987412501) (lf 698139315632504846) (lf 64324987412501) (lf 64324987412501)) (node (lf 1513271052884082760) (lf 8781695091172493295628) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 132507057856721)) (node (node (lf 47832447000599) (lf 7526974227183351070744) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543159) (lf 140748495478820) (lf 4362543159) (lf 4362543159)) (node (lf 123159665344664) (lf 8560027923010472411158) (lf 123159665344664) (lf 123159665344664)) (lf 1711436585126035516)) (node (node (lf 990878240020267148) (lf 8265096195010743402526) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091037) (lf 1130533264412213352) (lf 16980091037) (lf 16980091037)) (node (lf 17248821469) (lf 8707800041680603316260) (lf 17248821469) (lf 17248821469)) (lf 3326247))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 15906349229) (lf 1130480481410842632) (lf 15906349229) (lf 15906349229)) (node (lf 114912455598217) (lf 1153029265873731592) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792233005) (lf 1153056757825585222) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86871016292486) (lf 1425454) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702859493557) (lf 1130534357884059662) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134419) (lf 8707601871202370748430) (lf 14430134419) (lf 14430134419)) (lf 16577880243)) (node (node (lf 118208171532435) (lf 7822338305145354944536) (lf 118208171532435) (lf 118208171532435)) (node (lf 105565532897460) (lf 882806692436803640) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810587) (lf 1153029266813255702) (lf 1810587) (lf 1810587)) (lf 141303419248833)) (node (node (lf 6509813785) (lf 8265060173910305767468) (lf 6509813785) (lf 6509813785)) (node (lf 12819226783) (lf 140754334613612) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 8560118003799113007142) (lf 7852630117) (lf 7852630117)) (lf 3359035))) (node (node (node (lf 1677795333) (lf 94568200896536) (lf 1677795333) (lf 1677795333)) (node (lf 12819226791) (lf 1130517864806744072) (lf 12819226791) (lf 12819226791)) (node (lf 44535388872717) (lf 9076842994153359736840) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 9076870068527682142312) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 29139004497941) (lf 1490998) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633159703) (lf 1130538756333289492) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443416725) (lf 7305649324896429572116) (lf 16443416725) (lf 16443416725)) (lf 1135041812513849524)) (node (node (lf 1677910025) (lf 7822338307344378200092) (lf 1677910025) (lf 1677910025)) (node (lf 1548443) (lf 1130512371275055172) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 9076897045045469675542) (lf 6241820749) (lf 6241820749)) (lf 3547567)) (node (node (lf 125356406513796) (lf 9298113871936450363438) (lf 125356406513796) (lf 125356406513796)) (node (lf 11953940561512800755716) (lf 1152998479547695112) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7449944167) (lf 9076680890955053170744) (lf 7449944167) (lf 7449944167)) (lf 3211591)))) (node (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 7046733833) (lf 123157516910646) (lf 7046733833) (lf 7046733833)) (node (lf 126458200129735) (lf 7674584199774221926408) (lf 126458200129735) (lf 126458200129735)) (node (lf 9076870068535266164902) (lf 1153030369411907652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 882790748511567884) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 8781388846397831544844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129722695761)) (node (node (lf 99516339626117) (lf 138552156323916) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 1130494776941264932) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 8707908119275567382548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 206716105818216)) (node (node (lf 253979) (lf 100066161770526) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 1130538759688732742) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 7674728330355460833316) (lf 778327) (lf 778327)) (lf 3277079))) (node (node (node (lf 13221601413) (lf 3162479) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238057828838834188) (lf 131955086458956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12101532530700077006856) (lf 8560117987306438590472) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040960235) (lf 8707800060372300988486) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828892453707914) (lf 100067101294636) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64324987297813) (lf 747682759824424974) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178579145) (lf 1153051256375050252) (lf 132505178579145) (lf 132505178579145)) (lf 16175177937)) (node (node (lf 84022336846697872777953286) (lf 7084324427007554584600) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362543157) (lf 1130511269750145062) (lf 4362543157) (lf 4362543157)) (node (lf 778333) (lf 9076536757075279380502) (lf 778333) (lf 778333)) (lf 9445872513900345131228)) (node (node (lf 1302559) (lf 9298239963929923944478) (lf 1302559) (lf 1302559)) (node (lf 532543) (lf 1130537662458789992) (lf 532543) (lf 532543)) (node (lf 1594336947366314084) (lf 1153035864822644772) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3457325))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 698140414741495816) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077641) (lf 8781541966586139164680) (lf 15638077641) (lf 15638077641)) (node (lf 132507057873101) (lf 9076843033735778336848) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 783713206178758790) (lf 138550143057966) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103915996881045) (lf 747682760227078164) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 1153011674090078222) (lf 64327135043605) (lf 64327135043605)) (lf 7852679253)) (node (node (lf 118209782210711) (lf 138548666662936) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532881048) (lf 936849887965347896) (lf 105565532881048) (lf 105565532881048)) (node (lf 1826971) (lf 1153030366324899862) (lf 1826971) (lf 1826971)) (lf 1157563658807279808)) (node (node (lf 6510092317) (lf 9298113870836938735660) (lf 6510092317) (lf 6510092317)) (node (lf 141300197744825) (lf 1108019659154571380) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778560549) (lf 9076626837863919976486) (lf 6778560549) (lf 6778560549)) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 105563317338136) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040583343) (lf 1130533257969762312) (lf 16040583343) (lf 16040583343)) (node (lf 100344827939109294114947084) (lf 1153051256106614792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368015970476) (lf 1153056760107286632) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 46732801122309) (lf 131953610063926) (lf 46732801122309) (lf 46732801122309)) (node (lf 93696104703966975552176150) (lf 1130493676490096662) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 7305739396888977145876) (lf 1761367) (lf 1761367)) (lf 7986896983)) (node (node (lf 3825410069) (lf 6420241643651337650206) (lf 3825410069) (lf 3825410069)) (node (lf 1564827) (lf 1130531062973005892) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 7231871364596804927524) (lf 6241755165) (lf 6241755165)) (lf 3227913)) (node (node (lf 10847144912193109417990) (lf 7822284277342989189172) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747289221) (lf 8559955857719852957704) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986864231) (lf 1153030368606601272) (lf 7986864231) (lf 7986864231)) (lf 3342663))))) (node (node (node (node (node (lf 90117) (lf 3490125) (lf 90117) (lf 90117)) (node (lf 126455515504774) (lf 131953475846196) (lf 126455515504774) (lf 126455515504774)) (node (lf 1026937276696404100) (lf 6124994647185017716744) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 6912794663) (lf 9003056044246666379320) (lf 6912794663) (lf 6912794663))) (node (node (lf 900803497552822404) (lf 131951596797976) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959233624260750) (lf 1107970729612066824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 8559928838321111941132) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503521126143666995246) (lf 1153056760509939822) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 86321931657363) (lf 123158187999296) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015777091751) (lf 1130511268676403222) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134471) (lf 1153022669609173012) (lf 14430134471) (lf 14430134471)) (lf 7986667575)) (node (node (lf 101715094462613) (lf 9297933719155262193694) (lf 101715094462613) (lf 101715094462613)) (node (lf 1400987) (lf 1107993270875504708) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 9002758795676143108132) (lf 15101304989) (lf 15101304989)) (lf 3195149))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 11611234443) (lf 7822338327135587500096) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 1153011673687425032) (lf 1646665) (lf 1646665)) (node (lf 860233) (lf 9076734940747651481668) (lf 860233) (lf 860233))) (node (node (lf 9887797121270128132100) (lf 98966650126366) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282388627) (lf 1044920335097200652) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 1153022669072302092) (lf 1712209) (lf 1712209)) (lf 16175194349)) (node (node (lf 7822230220957885309074) (lf 2064508) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651826838) (lf 1130512369127571492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101255833) (lf 1153051256911921172) (lf 15101255833) (lf 15101255833)) (lf 2072827)) (node (node (lf 1269899) (lf 8855301933377975222302) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 1130533262801600592) (lf 12953559197) (lf 12953559197)) (node (lf 14967038111) (lf 7674737337554715590692) (lf 14967038111) (lf 14967038111)) (lf 3211553))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 138552693194836) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 7305793433487435923464) (lf 128107132035271) (lf 128107132035271)) (node (lf 15772246187) (lf 8707908146763358076998) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961448981879698046982) (lf 123156845821996) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973740197) (lf 1130512367651176462) (lf 101716973740197) (lf 101716973740197)) (node (lf 131956429430988) (lf 1153003977508569102) (lf 131956429430988) (lf 131956429430988)) (lf 9445818464107210014928)) (node (node (lf 87421443301511) (lf 100065759117336) (lf 87421443301511) (lf 87421443301511)) (node (lf 532537) (lf 1062940781927301158) (lf 532537) (lf 532537)) (node (lf 679963) (lf 7674674279463350894614) (lf 679963) (lf 679963)) (lf 210014640652382)) (node (node (lf 999903581552459926) (lf 105564659515436) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516143) (lf 1130534364192292972) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1153049058962374692) (lf 1990887) (lf 1990887)) (lf 3391797))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852390) (lf 828747552714588168) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15772262603) (lf 8707800026287440527368) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 1153052360450097232) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161191059) (lf 116560312827956) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1044920335634071572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916693) (lf 1153049057485979662) (lf 14295916693) (lf 14295916693)) (lf 68727329169461)) (node (node (lf 7896026202252887867526) (lf 95667980976156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 1130533261190987832) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 8707908120375079010326) (lf 1663131) (lf 1663131)) (lf 3195139)) (node (node (lf 1351717) (lf 105564793733166) (lf 1351717) (lf 1351717)) (node (lf 17248559289) (lf 140754334695542) (lf 17248559289) (lf 17248559289)) (node (lf 16443613413) (lf 9003056034351061729318) (lf 16443613413) (lf 16443613413)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 1106053) (lf 1106053)) (node (lf 2617548809) (lf 9298167918430513791028) (lf 2617548809) (lf 2617548809)) (node (lf 1468220762355195910) (lf 8559964864919107715080) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 15638257831) (lf 1153055657374416952) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 95667980976156) (lf 1006739467) (lf 1006739467)) (node (lf 16174817453) (lf 1130481581190922252) (lf 16174817453) (lf 16174817453)) (node (lf 130306155323589) (lf 6125057699778824273932) (lf 130306155323589) (lf 130306155323589)) (lf 131957436268718)) (node (node (lf 117108525670547) (lf 1638472) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669479) (lf 1062934734277804054) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650887) (lf 7674737328758622568468) (lf 16577650887) (lf 16577650887)) (lf 135805928128694)) (node (node (lf 12416393367) (lf 6715425577628246376478) (lf 12416393367) (lf 12416393367)) (node (lf 4362575925) (lf 1044943975603830854) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 7674674287159932289060) (lf 16980353229) (lf 16980353229)) (lf 3211535))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 1053937981860438154) (lf 8265096213702441074752) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57729796874311) (lf 8707610875103090622472) (lf 57729796874311) (lf 57729796874311)) (node (lf 131957033582820) (lf 9003056050843736145988) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 95118293049477) (lf 112160789856286) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 1130534357749841932) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 8707800028486463782924) (lf 62128917192777) (lf 62128917192777)) (lf 17248952559)) (node (node (lf 17044108140563) (lf 131956428636256) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339772813337) (lf 1130531060825522212) (lf 31339772813337) (lf 31339772813337)) (node (lf 14295834777) (lf 7231862349700968775702) (lf 14295834777) (lf 14295834777)) (lf 1711436585663037532)) (node (node (lf 85837127663780156267462668) (lf 116558836432926) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091061) (lf 140751448268880) (lf 16980091061) (lf 16980091061)) (node (lf 15101321425) (lf 9076689887159191650340) (lf 15101321425) (lf 15101321425)) (lf 3211559))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 11611185293) (lf 9298239993616737894484) (lf 11611185293) (lf 11611185293)) (node (lf 128106595147913) (lf 8781532959386884407304) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930637) (lf 9076861042636729712710) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96217938911371) (lf 100067235512366) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573461) (lf 1062934733740933134) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 7305649321597894688782) (lf 5839167571) (lf 5839167571)) (lf 16443662547)) (node (node (lf 118207768879239) (lf 7896071238244798824472) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974297) (lf 1130538757541249062) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 7674728322658879438870) (lf 1810643) (lf 1810643)) (lf 141304224686305)) (node (node (lf 4362330141) (lf 7527172396562072010796) (lf 4362330141) (lf 4362330141)) (node (lf 12953575583) (lf 1108015261108060268) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 9076897052742051069988) (lf 7315726437) (lf 7315726437)) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 11745452199) (lf 891797947497889800) (lf 11745452199) (lf 11745452199)) (node (lf 44535388921925) (lf 1153035862943596552) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127590605) (lf 8781713156148537688168) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220629) (lf 105565330604086) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 1071941933398343700) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832803989) (lf 9076473705580984451092) (lf 14832803989) (lf 14832803989)) (lf 139104664330421)) (node (node (lf 1677910037) (lf 100066027552796) (lf 1677910037) (lf 1677910037)) (node (lf 1564861) (lf 1130538758749208632) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 1153051257046138902) (lf 6510321741) (lf 6510321741)) (lf 3449251)) (node (node (lf 98967590576260) (lf 9298077843139431333934) (lf 98967590576260) (lf 98967590576260)) (node (lf 46734412128261) (lf 7674476113383164837896) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547813) (lf 1153055656166457382) (lf 16443547813) (lf 16443547813)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 7046750217) (lf 8265006136212335362102) (lf 7046750217) (lf 7046750217)) (node (lf 127008023060679) (lf 1153003977105915912) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 8707755023276515573828) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 112160655638556) (lf 11476787339) (lf 11476787339)) (node (lf 131954281660588) (lf 1130494775330652172) (lf 131954281660588) (lf 131954281660588)) (node (lf 130305886822541) (lf 7674584201973245181964) (lf 130305886822541) (lf 130305886822541)) (lf 62129856946281)) (node (node (lf 99516071190661) (lf 116561923440716) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418967) (lf 140747891458070) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 8707800032884510294036) (lf 118211661586583) (lf 118211661586583)) (lf 7986913337)) (node (node (lf 12416393353) (lf 8855247890182446678046) (lf 12416393353) (lf 12416393353)) (node (lf 4094074925) (lf 1130534361642156102) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 9002839860469435924516) (lf 6510338135) (lf 6510338135)) (lf 3277077))) (node (node (node (lf 13221568645) (lf 3195245) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856059428) (lf 112163608428616) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535120437257) (lf 7231952413996934955016) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957033566408) (lf 1153051260133146692) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 774704907278172292) (lf 131951999451166) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339638464533) (lf 698140415144149006) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513271053890756680) (lf 9003056020057410568204) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16175177961)) (node (node (lf 47830836371475) (lf 85772107743256) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825655833) (lf 140754334023716) (lf 3825655833) (lf 3825655833)) (node (lf 117661972889752) (lf 8707601875600417259542) (lf 117661972889752) (lf 117661972889752)) (lf 14020088509751603462204)) (node (node (lf 990895282651873428) (lf 8855392005370522796062) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9298023808193998979228) (lf 1071984265065775208) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821457) (lf 8781587017975575740452) (lf 17248821457) (lf 17248821457)) (lf 3375405))) (node (node (node (lf 2617434119) (lf 3375485) (lf 2617434119) (lf 2617434119)) (node (lf 15906218125) (lf 698136016694919176) (lf 15906218125) (lf 15906218125)) (node (lf 15638012101) (lf 7674737322161552801800) (lf 15638012101) (lf 15638012101)) (node (lf 110016824881924623630630988) (lf 8707908152260916215888) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 95667109314694) (lf 116559910174766) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973625493) (lf 140754333843470) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309182611) (lf 8781388847497343172622) (lf 16309182611) (lf 16309182611)) (lf 9224480056519836713138)) (node (node (lf 118209782145171) (lf 116558433779736) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992472) (lf 1130511270958104632) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827027) (lf 7674737329858134196246) (lf 1827027) (lf 1827027)) (lf 141304157569248)) (node (node (lf 6510092319) (lf 123156845821996) (lf 6510092319) (lf 6510092319)) (node (lf 1581121) (lf 1130537662861443182) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 8707691956389057855526) (lf 7315693637) (lf 7315693637)) (lf 3391803))) (node (node (node (lf 4899020805) (lf 95667712540696) (lf 4899020805) (lf 4899020805)) (node (lf 11745419407) (lf 1044920334828765192) (lf 11745419407) (lf 11745419407)) (node (lf 59928820162573) (lf 1153049057083326472) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167116) (lf 1153052362060709992) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46731190542357) (lf 116560447045686) (lf 46731190542357) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 140747891441684) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206597) (lf 7674584206371291693076) (lf 134705007206597) (lf 134705007206597)) (lf 1103514964915290292)) (node (node (lf 3825410071) (lf 9298077833243826683932) (lf 3825410071) (lf 3825410071)) (node (lf 2056381) (lf 936856485035114564) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 1153055655092715542) (lf 8389369941) (lf 8389369941)) (lf 3383707)) (node (node (lf 1026919682631049348) (lf 100067638165556) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940565910847266820) (lf 7231790284410349322248) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7986815079) (lf 1153029269094957112) (lf 7986815079) (lf 7986815079)) (lf 3227975)))) (node (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 7046897673) (lf 131953610063926) (lf 7046897673) (lf 7046897673)) (node (lf 117661167575174) (lf 8560027915313891016712) (lf 117661167575174) (lf 117661167575174)) (node (lf 1908841) (lf 8560226106682844512324) (lf 1908841) (lf 1908841))) (node (node (lf 42333143932939) (lf 131951865233436) (lf 42333143932939) (lf 42333143932939)) (node (lf 3691421747) (lf 1130511268005314572) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 9002749775282748817420) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1657386792662171728)) (node (node (lf 117108525670533) (lf 1736788) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 828752501791981604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101255893) (lf 9003056024455457079316) (lf 15101255893) (lf 15101255893)) (lf 1693418338862825528)) (node (node (lf 221203) (lf 9297978755151535980574) (lf 221203) (lf 221203)) (node (lf 8389107757) (lf 140754334302278) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 8560172045895129923620) (lf 6376054815) (lf 6376054815)) (lf 3424537))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973856010252) (lf 138552156323916) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13490512069) (lf 8707691939896383438856) (lf 13490512069) (lf 13490512069)) (node (lf 15906726091) (lf 8781587036667273412678) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980775231620) (lf 105564659515436) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93089501971846011145191444) (lf 1130494775464869902) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132506252353741) (lf 1153056753933271052) (lf 132506252353741) (lf 132506252353741)) (lf 141303419314385)) (node (node (lf 84023517438318590189256710) (lf 95667712540696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825639449) (lf 1130512369261789222) (lf 3825639449) (lf 3825639449)) (node (lf 761939) (lf 1153011674626949142) (lf 761939) (lf 761939)) (lf 9445872513900345131196)) (node (node (lf 2080563215) (lf 95669054717996) (lf 2080563215) (lf 2080563215)) (node (lf 4228309039) (lf 1130538761970434152) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 8707908128071660404772) (lf 1892581) (lf 1892581)) (lf 3506477))) (node (node (node (lf 10134560903) (lf 3473789) (lf 10134560903) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 738675560167014408) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399305) (lf 9002902895471056437256) (lf 14027399305) (lf 14027399305)) (node (lf 132507057873069) (lf 1153049061915164752) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1204243) (lf 100067638165556) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 1130494775867523092) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509879364) (lf 7674674275065304383502) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 68727329415253)) (node (node (lf 118209782145159) (lf 6346391615862070296604) (lf 118209782145159) (lf 118209782145159)) (node (lf 516157) (lf 1130517868027969592) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 8560226081394077073430) (lf 1728715) (lf 1728715)) (lf 141303352131776)) (node (node (lf 6510092313) (lf 8855446056262632734764) (lf 6510092313) (lf 6510092313)) (node (lf 17248559295) (lf 1130538762775740532) (lf 17248559295) (lf 17248559295)) (node (lf 15906709733) (lf 1153022670817132582) (lf 15906709733) (lf 15906709733)) (lf 3375425))) (node (node (node (lf 110511187370117) (lf 112160387203096) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040452239) (lf 1071941932593037320) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939107644646129676) (lf 1153052355618258952) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298226494919463764140) (lf 9076870070726705397868) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83417800140907063963435012) (lf 138550679928886) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407757334) (lf 747682760361295894) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 7674674278363839266836) (lf 65426780905495) (lf 65426780905495)) (lf 974935)) (node (node (lf 31337759285257) (lf 7084324430306089467934) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056383) (lf 1062957274601717828) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 7305658340891777351716) (lf 8389369885) (lf 8389369885)) (lf 3260681)) (node (node (lf 100617059360903) (lf 8265006135112823734324) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840311429) (lf 8707529810309797806088) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927751) (lf 8560226100085774745656) (lf 7449927751) (lf 7449927751)) (lf 3408201))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 126456052375686) (lf 138550545711156) (lf 126456052375686) (lf 126456052375686)) (node (lf 1026937276964839556) (lf 7231799291609604079624) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040927463) (lf 1153049060304551992) (lf 16040927463) (lf 16040927463))) (node (node (lf 109961364447366) (lf 138548666662936) (lf 109961364447366) (lf 109961364447366)) (node (lf 12953444525) (lf 1130538755527983112) (lf 12953444525) (lf 12953444525)) (node (lf 112713566560397) (lf 6051198665889813790732) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436268774) (lf 1153056760912593012) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 99516071190675) (lf 131954281152576) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015777091735) (lf 1130517865746268182) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134423) (lf 7305793440084505690132) (lf 14430134423) (lf 14430134423)) (lf 135805189939383)) (node (node (lf 10268893333) (lf 6715398556030482104350) (lf 10268893333) (lf 10268893333)) (node (lf 2056363) (lf 1130538759554515012) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 1153012775078117412) (lf 14832804045) (lf 14832804045)) (lf 3244301))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 116561118134336) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453701) (lf 6789149491433807593480) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404873) (lf 1153035866970128452) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887797121271134789636) (lf 100066161770526) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16308953267) (lf 1130531059214909452) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 8560172032700990390284) (lf 53331750395977) (lf 53331750395977)) (lf 141303419363561)) (node (node (lf 7822230218758660702340) (lf 123159530176596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 936838892849070116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430052505) (lf 1153055654958497812) (lf 14430052505) (lf 14430052505)) (lf 2056435)) (node (node (lf 1286173) (lf 109961766567966) (lf 1286173) (lf 1286173)) (node (lf 16980123837) (lf 1130534362313244752) (lf 16980123837) (lf 16980123837)) (node (lf 123160269340830) (lf 8560181053094384680996) (lf 123160269340830) (lf 123160269340830)) (lf 3244321))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 131956428636256) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 7674728314962298044424) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 9003056051943247773766) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1215988393071165446) (lf 131952938975276) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 101716973740181) (lf 1130517865209397262) (lf 101716973740181) (lf 101716973740181)) (node (lf 131956429430984) (lf 6125057700878335901710) (lf 131956429430984) (lf 131956429430984)) (lf 1990771)) (node (node (lf 100615985504407) (lf 7527136356769936703512) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543129) (lf 1130533259983028262) (lf 4362543129) (lf 4362543129)) (node (lf 614427) (lf 9076626829067826954262) (lf 614427) (lf 614427)) (lf 210014640652350)) (node (node (lf 999903581552459918) (lf 7822284272944942678060) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516127) (lf 1099008059235991579) (lf 516127) (lf 516127)) (node (lf 1990891) (lf 9003074047650059616292) (lf 1990891) (lf 1990891)) (lf 3424565))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (node (lf 11142328842320922066958) (lf 1130504670667014152) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 13758980235) (lf 8781587002582412951560) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091597) (lf 9076897076931306881104) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12013723795) (lf 123157382692916) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 1130531059751780372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319301) (lf 9076861011850404134926) (lf 134704470319301) (lf 134704470319301)) (lf 139104664576181)) (node (node (lf 7896026205551489900678) (lf 98966515908636) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516139) (lf 1071957876786708536) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 9076843001849941131286) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3219847)) (node (node (lf 3557138469) (lf 8265006131814288850990) (lf 3557138469) (lf 3557138469)) (node (lf 1153027620231151800) (lf 5460866824533992112136) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 1153049059096592422) (lf 15906676933) (lf 15906676933)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 7046750245) (lf 7379562420672666271798) (lf 7046750245) (lf 7046750245)) (node (lf 1468229558448218118) (lf 8707538817509052563464) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16577847527) (lf 1153056756886061112) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 98966515908636) (lf 9597722763) (lf 9597722763)) (node (lf 12886327468) (lf 1130484879725854732) (lf 12886327468) (lf 12886327468)) (node (lf 114912724033677) (lf 6789140486433576091660) (lf 114912724033677) (lf 114912724033677)) (lf 131957436235950)) (node (node (lf 86321931657349) (lf 131954818023496) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669463) (lf 1071941933532561430) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430036119) (lf 8560181044298291658772) (lf 14430036119) (lf 14430036119)) (lf 1112522164304265398)) (node (node (lf 101715094446217) (lf 98966650126366) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575917) (lf 1130531063107223622) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 8560118002699601379364) (lf 14832738461) (lf 14832738461)) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 8855392024062220468288) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 8781397851398063046664) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080992019110461640) (lf 9076843027138708570180) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112710479093893) (lf 1294366) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638579237) (lf 1130537656284774412) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396716473473078755400) (lf 1153035863212032012) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16175194321)) (node (node (lf 30238650343447) (lf 138553498501216) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655861) (lf 1062939682415673380) (lf 3825655861) (lf 3825655861)) (node (lf 15101141145) (lf 7305649325995941199894) (lf 15101141145) (lf 15101141145)) (lf 1711436585663037500)) (node (node (lf 103914386137229) (lf 117658348077086) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 140754334384208) (lf 12684992669) (lf 12684992669)) (node (lf 17248821471) (lf 1153030367264423972) (lf 17248821471) (lf 17248821471)) (lf 3260711))) (node (node (node (lf 1543626759) (lf 3539321) (lf 1543626759) (lf 1543626759)) (node (lf 15906218149) (lf 9298240000213807661152) (lf 15906218149) (lf 15906218149)) (node (lf 14027399365) (lf 9002893888271801679880) (lf 14027399365) (lf 14027399365)) (node (lf 68727060930605) (lf 1153051260267364422) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911367) (lf 105564793733166) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447589) (lf 1130533258372415502) (lf 103916265447589) (lf 103916265447589)) (node (lf 7718232147) (lf 7674584203072756809742) (lf 7718232147) (lf 7718232147)) (lf 16443662515)) (node (node (lf 118209782161559) (lf 9298023787849274884120) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719513) (lf 140748629696550) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 8560172038198548529174) (lf 1810635) (lf 1810635)) (lf 141304224686273)) (node (node (lf 6509813789) (lf 112161729380396) (lf 6509813789) (lf 6509813789)) (node (lf 12819292335) (lf 1130538762238869612) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 1153055656032239652) (lf 7852597349) (lf 7852597349)) (lf 3506487))) (node (node (node (lf 7305658333200028598407) (lf 85772107743256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452175) (lf 1130512367248523272) (lf 11745452175) (lf 11745452175)) (node (lf 59928551710789) (lf 8707908112678497615880) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590573) (lf 9076861061328427384936) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46730922074131) (lf 109963377180726) (lf 46730922074131) (lf 46730922074131)) (node (lf 65424767508519) (lf 1130534358286712852) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443416773) (lf 1153003977911222292) (lf 16443416773) (lf 16443416773)) (lf 1135041812513980628)) (node (node (lf 13745439023113) (lf 105563585773596) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548467) (lf 140754334187576) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 9076870023447705403414) (lf 8389402717) (lf 8389402717)) (lf 3482023)) (node (node (lf 125356406571173) (lf 117659421818926) (lf 125356406571173) (lf 125356406571173)) (node (lf 11953940565911115726917) (lf 8559919828922833928200) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15369543845) (lf 7674728341350577111096) (lf 15369543845) (lf 15369543845)) (lf 3342661)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 3825508361) (lf 109963377180726) (lf 3825508361) (lf 3825508361)) (node (lf 127007083520135) (lf 6125057697579801018376) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781927) (lf 9002902928456405270596) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 1277980) (lf 13624270987) (lf 13624270987)) (node (lf 16107700398) (lf 828747552983023628) (lf 16107700398) (lf 16107700398)) (node (lf 130306960629901) (lf 8560027917512914272268) (lf 130306960629901) (lf 130306960629901)) (lf 62129856946257)) (node (node (lf 117108257235077) (lf 123158993305676) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642742935) (lf 140754333909014) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 9076734914359372414996) (lf 135804653068487) (lf 135804653068487)) (lf 7986815033)) (node (node (lf 828746454143238280) (lf 9297969747952281223198) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074909) (lf 1098987171132375110) (lf 4094074909) (lf 4094074909)) (node (lf 794719) (lf 1153022670682914852) (lf 794719) (lf 794719)) (lf 3162391))) (node (node (node (lf 10000375941) (lf 3244397) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 9298077857433082495048) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259970569) (lf 7305739390291907379208) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 1153056757691367492) (lf 1925227) (lf 1925227))) (node (node (lf 918820095354028164) (lf 138549069316126) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325255864357) (lf 738675560569667598) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473473078755400) (lf 1153049057351761932) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 141303419347153)) (node (node (lf 47830836371463) (lf 7822122132363240767512) (lf 47830836371463) (lf 47830836371463)) (node (lf 466999) (lf 828753601303609382) (lf 466999) (lf 466999)) (node (lf 123159665246360) (lf 8781388851895389683734) (lf 123159665246360) (lf 123159665246360)) (lf 141304224719085)) (node (node (lf 990895282651873420) (lf 9298113863140357341214) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 1130534363923857512) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 9002947946860493013028) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391789))) (node (node (node (lf 4764917767) (lf 3391869) (lf 4764917767) (lf 4764917767)) (node (lf 103915460010125) (lf 1130481580922486792) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490495625) (lf 8560181037701221892104) (lf 13490495625) (lf 13490495625)) (node (lf 110016824881924623630630956) (lf 8781695128555888640080) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95668115988618) (lf 123156980039726) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702591025317) (lf 698140415546802196) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089988771796639890) (lf 9002749776382260445198) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 2007157)) (node (node (lf 100615985488007) (lf 117657945423896) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717040857240) (lf 891813891691561016) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827019) (lf 8560181045397803286550) (lf 1827019) (lf 1827019)) (lf 141304157569216)) (node (node (lf 4362313753) (lf 8265096202707324796972) (lf 4362313753) (lf 4362313753)) (node (lf 1441187619047702584) (lf 1130538762373087342) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 8781478932684030279718) (lf 7315693605) (lf 7315693605)) (lf 3440955))) (node (node (node (lf 4899151881) (lf 98966247473176) (lf 4899151881) (lf 4899151881)) (node (lf 16040452263) (lf 1130531058946473992) (lf 16040452263) (lf 16040452263)) (node (lf 59928551661581) (lf 9003074032256896827400) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167084) (lf 9076897090125446414440) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46732801155093) (lf 117659958689846) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 140754333892628) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 8560027921910960783380) (lf 134704470204565) (lf 134704470204565)) (lf 1135041811574325428)) (node (node (lf 31337759301641) (lf 116558702215196) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564851) (lf 1130517868833275972) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 1153056754604359702) (lf 6241820701) (lf 6241820701)) (lf 3178761)) (node (node (lf 1368103) (lf 7822239241346715402292) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 7305577260705321746440) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 7674737348549831868472) (lf 7047274567) (lf 7047274567)) (lf 3260743)))) (node (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 9298113876334496874550) (lf 1400875) (lf 1400875)) (node (lf 126457260597382) (lf 8707601867903835865096) (lf 126457260597382) (lf 126457260597382)) (node (lf 7584161865) (lf 8707800059272789360708) (lf 7584161865) (lf 7584161865))) (node (node (lf 42334217805837) (lf 138548935098396) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282405043) (lf 891797947766325260) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 9076536751577721241612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1657386792527921232)) (node (node (lf 117110136348821) (lf 1753174) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 1130504672546062372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430150857) (lf 9076843000750429503508) (lf 14430150857) (lf 14430150857)) (lf 206716105818168)) (node (node (lf 1286299) (lf 105563719991326) (lf 1286299) (lf 1286299)) (node (lf 8389107741) (lf 1044949473161969744) (lf 8389107741) (lf 8389107741)) (node (lf 778271) (lf 8781532974780047196196) (lf 778271) (lf 778271)) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (node (lf 11611234469) (lf 8855392030659290234956) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147973) (lf 8781478916191355863048) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 9002947965552190685254) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828892453707908) (lf 112161729380396) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93091568025198314593337380) (lf 828747553117241358) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353737) (lf 6051198666989325418510) (lf 132506252353737) (lf 132506252353737)) (lf 17248952553)) (node (node (lf 84023517546404981246148614) (lf 7895990173451506008088) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 466997) (lf 1130517866820010022) (lf 466997) (lf 466997)) (node (lf 778323) (lf 7305658333195195957270) (lf 778323) (lf 778323)) (lf 9445872513900345000124)) (node (node (lf 86441664369572064459407374) (lf 7527082324569524437036) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 140753058881640) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 8781695104366632828964) (lf 1925349) (lf 1925349)) (lf 3359023))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 1130493675550572552) (lf 1433647) (lf 1433647)) (node (lf 15638012041) (lf 9076689871766028861448) (lf 15638012041) (lf 15638012041)) (node (lf 139104127639757) (lf 9003074071839315427408) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1543675923) (lf 105565196386356) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 828747553519894548) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544200348022960848916) (lf 8560172033800502018062) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 8389566549)) (node (node (lf 6715326495144419672198) (lf 86871887822876) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499763) (lf 1044936279022436408) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 8707800033984021921814) (lf 2056403) (lf 2056403)) (lf 1157563658807279808)) (node (node (lf 1297071879068287000) (lf 9298167914032467279916) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12953559225) (lf 140753863868443) (lf 12953559225) (lf 12953559225)) (node (lf 16443580645) (lf 8560226090190170095654) (lf 16443580645) (lf 16443580645)) (lf 3408193))) (node (node (node (lf 83572078723204) (lf 1245208) (lf 83572078723204) (lf 83572078723204)) (node (lf 96218744414351) (lf 1130534357481406472) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 1153055654153191432) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007367613317292) (lf 1153052362329145452) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 83418980840616371656237074) (lf 112163071557696) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101717107957927) (lf 1130494776001740822) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248672326) (lf 8560117993903508357140) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 974903)) (node (node (lf 3825410057) (lf 94568603549726) (lf 3825410057) (lf 3825410057)) (node (lf 1466539) (lf 1130533261996294212) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 7674593222366639472676) (lf 15101305045) (lf 15101305045)) (lf 3293449)) (node (node (lf 127005875364007) (lf 9298023803242437673012) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276964864197) (lf 9002677715489687502856) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7449927719) (lf 9076734934150581715000) (lf 7449927719) (lf 7449927719)) (lf 3391821))))) (node (node (node (node (node (lf 155659) (lf 3211601) (lf 155659) (lf 155659)) (node (lf 1035927981531652230) (lf 8265096207105371308084) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1630279) (lf 7305586267904576503816) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 9076861034940148318264) (lf 16577798375) (lf 16577798375))) (node (node (lf 109961364447364) (lf 86871887822876) (lf 109961364447364) (lf 109961364447364)) (node (lf 16174669997) (lf 140747891343368) (lf 16174669997) (lf 16174669997)) (node (lf 130305886871693) (lf 6051207673089068548108) (lf 130305886871693) (lf 130305886871693)) (lf 1080995317913796782)) (node (node (lf 117108257235091) (lf 138551351017536) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505339063) (lf 1044920335768289302) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967038151) (lf 7674728321559367811092) (lf 14967038151) (lf 14967038151)) (lf 135805928259798)) (node (node (lf 101715094462601) (lf 95668115193886) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056347) (lf 140754334285892) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 7231952429390097743908) (lf 16980353237) (lf 16980353237)) (lf 3260685))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 11745452171) (lf 123158187999296) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 7305658325498614562824) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388489) (lf 8707908145663846449220) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95118293049483) (lf 105563719991326) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308920467) (lf 1062934733606715404) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418185) (lf 8560181039900245147660) (lf 62127843418185) (lf 62127843418185)) (lf 16175194345)) (node (node (lf 7822230220957885309060) (lf 131955623329876) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 1130517866685792292) (lf 1515577) (lf 1515577)) (node (lf 15101239497) (lf 6125057705276382412822) (lf 15101239497) (lf 15101239497)) (lf 2056427)) (node (node (lf 1946329101) (lf 112160789856286) (lf 1946329101) (lf 1946329101)) (node (lf 12685058221) (lf 1130537660848177232) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 8781541981979301953572) (lf 1843297) (lf 1843297)) (lf 3277089))) (node (node (node (lf 1543577607) (lf 3408249) (lf 1543577607) (lf 1543577607)) (node (lf 130303739125901) (lf 138553498501216) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012103) (lf 8560172030501967134728) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 9076843028238220197958) (lf 1941613) (lf 1941613))) (node (node (lf 1215997189164187654) (lf 138550008840236) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702591025331) (lf 1044920335231418382) (lf 134702591025331) (lf 134702591025331)) (node (lf 1080987069898653896) (lf 6789140487533087719438) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 7986913395)) (node (node (lf 118208171548823) (lf 105563317338136) (lf 118208171548823) (lf 118208171548823)) (node (lf 466969) (lf 1130534359494672422) (lf 466969) (lf 466969)) (node (lf 12765570287955020955674) (lf 1153022669743390742) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 210014640521278)) (node (node (lf 8191210140077751713934) (lf 8265006130714777223212) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 1099008061853302892) (lf 12953575607) (lf 12953575607)) (node (lf 133056612319460) (lf 9076861023945032040484) (lf 133056612319460) (lf 133056612319460)) (lf 3522869))) (node (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 882790748243132424) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128656552321162) (lf 9002947931467330224136) (lf 128656552321162) (lf 128656552321162)) (node (lf 139104396091565) (lf 1153055658985029712) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161207443) (lf 131953475846196) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 1062934734143586324) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 8707538824106122330132) (lf 117112149942421) (lf 117112149942421)) (lf 139104664461525)) (node (node (lf 7896026205551422750854) (lf 7822230220953321111580) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 1130534360702631992) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 1153049058022850582) (lf 1810525) (lf 1810525)) (lf 3260675)) (node (node (lf 10773348927599370608644) (lf 109962840309806) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1613893) (lf 6789032397843495747592) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 9076861025044543668262) (lf 15906676901) (lf 15906676901)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 3825524745) (lf 105565330604086) (lf 3825524745) (lf 3825524745)) (node (lf 12027736550504451858438) (lf 9002686722688942260232) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040911047) (lf 7674737355146901635140) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 100066027552796) (lf 11476770955) (lf 11476770955)) (node (lf 131954281660588) (lf 698140415009931276) (lf 131954281660588) (lf 131954281660588)) (node (lf 130306155323533) (lf 7231862344203410636812) (lf 130306155323533) (lf 130306155323533)) (lf 131407344877742)) (node (node (lf 99516339658901) (lf 138551887888456) (lf 99516339658901) (lf 99516339658901)) (node (lf 100617327796375) (lf 1130537656955863062) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577650839) (lf 8707754996888236507156) (lf 16577650839) (lf 16577650839)) (lf 135805122822326)) (node (node (lf 10268876937) (lf 7822230222052832739358) (lf 10268876937) (lf 10268876937)) (node (lf 4362575901) (lf 1062958374113345606) (lf 4362575901) (lf 4362575901)) (node (lf 16980353181) (lf 8707691955289546227748) (lf 16980353181) (lf 16980353181)) (lf 3260687))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 9298113881832055013440) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 9002758780282980319240) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542600) (lf 1153049061109858372) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552835717) (lf 116558836432926) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638579221) (lf 140754333827084) (lf 31339638579221) (lf 31339638579221)) (node (lf 1513262256791060552) (lf 8707908114877520871436) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 141303419347177)) (node (node (lf 47830836387863) (lf 138554572243056) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543159) (lf 1071946881670430756) (lf 4362543159) (lf 4362543159)) (node (lf 123159665344712) (lf 7674584207470803320854) (lf 123159665344712) (lf 123159665344712)) (lf 1711436585662906428)) (node (node (lf 846763051944411276) (lf 138549069316126) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091053) (lf 1062977065811017832) (lf 16980091053) (lf 16980091053)) (node (lf 15101305041) (lf 8560226089090658467876) (lf 15101305041) (lf 15101305041)) (lf 3309863))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 12684992653) (lf 698134917183275016) (lf 12684992653) (lf 12684992653)) (node (lf 128107132035269) (lf 9076680864566774104072) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722466349) (lf 1153052359779008582) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206178758790) (lf 112161863598126) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447573) (lf 1071941932995690510) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 8560027918612425900046) (lf 14295916691) (lf 14295916691)) (lf 16577880275)) (node (node (lf 100615985488019) (lf 7896107267041817853976) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288703129) (lf 140754334040102) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056413) (lf 8707745990788493377558) (lf 2056413) (lf 2056413)) (lf 141304224555201)) (node (node (lf 4362330137) (lf 7822338316140471222316) (lf 4362330137) (lf 4362330137)) (node (lf 12819292319) (lf 140753327317100) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 7674674288259443916838) (lf 7047258181) (lf 7047258181)) (lf 3522871))) (node (node (node (lf 1122313) (lf 86871619387416) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 936833943771676680) (lf 16040452267) (lf 16040452267)) (node (lf 59928820162629) (lf 9003056017858387312648) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 1153051262549065832) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46731190509587) (lf 112162400469046) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424767508503) (lf 1130537656821645332) (lf 65424767508503) (lf 65424767508503)) (node (lf 14295802005) (lf 7231862348601457147924) (lf 14295802005) (lf 14295802005)) (lf 1135041812513980596)) (node (node (lf 31337759301653) (lf 112160655638556) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 891820488761327684) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 1153052356557783062) (lf 6510321693) (lf 6510321693)) (lf 3514795)) (node (node (lf 125355869642884) (lf 138550143057966) (lf 125355869642884) (lf 125355869642884)) (node (lf 11953868503918762827780) (lf 8707493781512778776584) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1892455) (lf 8560172056890246201400) (lf 1892455) (lf 1892455)) (lf 3162439)))) (node (node (node (node (lf 80273610948740) (lf 3490135) (lf 80273610948740) (lf 80273610948740)) (node (lf 7046897701) (lf 117659958689846) (lf 7046897701) (lf 7046897701)) (node (lf 127008023044231) (lf 6789140484234552836104) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 9076689904751377694788) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 116558702215196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16107700396) (lf 1130504670935449612) (lf 16107700396) (lf 16107700396)) (node (lf 8707854109071898132676) (lf 8707601870102859120652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856913489)) (node (node (lf 117110136316053) (lf 131955086458956) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505322663) (lf 747687708499165220) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 1153035863748902932) (lf 135804116066455) (lf 135804116066455)) (lf 7852597305)) (node (node (lf 237595) (lf 7084369466302363254814) (lf 237595) (lf 237595)) (node (lf 8389107765) (lf 1130537660177088582) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 7305793448880598712356) (lf 6510338079) (lf 6510338079)) (lf 3211543))) (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (node (lf 11068532865973856059404) (lf 131954818023496) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874249) (lf 7674674271766769500168) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 8560226107782356140102) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891447050372) (lf 98967589650476) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864341) (lf 1130493675953225742) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556937) (lf 9076861010750892507148) (lf 123709085556937) (lf 123709085556937)) (lf 17248952557)) (node (node (lf 47832447049751) (lf 86871619387416) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 1130504672680280102) (lf 3825655833) (lf 3825655833)) (node (lf 123159531028632) (lf 9002749780780306956310) (lf 123159531028632) (lf 123159531028632)) (lf 139104664527037)) (node (node (lf 8117414155484147122316) (lf 8855446048566051340318) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 1099005862830047336) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 9076734923155465437220) (lf 843877) (lf 843877)) (lf 3440941))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884133) (lf 698139315229851656) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 8707754990291166740488) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 9003056057440805912656) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95668115988614) (lf 131953073193006) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702591025301) (lf 738675560972320788) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 9076536752677232869390) (lf 1744981) (lf 1744981)) (lf 8389566579)) (node (node (lf 118208171532423) (lf 131951596797976) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565532897432) (lf 1130512370469748792) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056415) (lf 9076689879462610255894) (lf 2056415) (lf 2056415)) (lf 141304157438144)) (node (node (lf 6509797401) (lf 8855392013067104190508) (lf 6509797401) (lf 6509797401)) (node (lf 12953575609) (lf 140754334629998) (lf 12953575609) (lf 12953575609)) (node (lf 7852564549) (lf 9002839861568947552294) (lf 7852564549) (lf 7852564549)) (lf 3473723))) (node (node (node (lf 9740205143286557491204) (lf 100065759117336) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819226767) (lf 1062934733338279944) (lf 12819226767) (lf 12819226767)) (node (lf 100344237589254090412032012) (lf 9076861008551869251592) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855504637150434525356) (lf 1153055660595642472) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801187861) (lf 123157516910646) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 738675561106538518) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 7231952420594004721684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023543)) (node (node (lf 1677893641) (lf 9298113862040845713436) (lf 1677893641) (lf 1677893641)) (node (lf 1564843) (lf 1044942876092203076) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 6789149506826970382372) (lf 8389369933) (lf 8389369933)) (lf 3211529)) (node (node (lf 3691372583) (lf 8264961099116549947444) (lf 3691372583) (lf 3691372583)) (node (lf 112713432342661) (lf 7674512142180183867400) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 8560181064089500958776) (lf 7047274535) (lf 7047274535)) (lf 3293511)))) (node (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 3154485291) (lf 8265105215404137693238) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575462789254) (lf 8781388844198808289288) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 925801) (lf 8781587035567761784900) (lf 925801) (lf 925801))) (node (node (lf 9887652997285959254020) (lf 94568603549726) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12148170899) (lf 1130512367516958732) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 1153011673955860492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192107241)) (node (node (lf 6641530511650192507012) (lf 1835104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925142) (lf 882795697320525860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430150809) (lf 1153049057888632852) (lf 14430150809) (lf 14430150809)) (lf 206716105719864)) (node (node (lf 1302683) (lf 7822284265248361283614) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 1130531063778312272) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 9076680879959936892964) (lf 15101321431) (lf 15101321431)) (lf 3490077))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 11611234445) (lf 9298113888429124780108) (lf 11611234445) (lf 11611234445)) (node (lf 110514274869385) (lf 9076626821371245559816) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 9076734941847163109446) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 1409068) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1130504671069667342) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080987069898653896) (lf 6051207674188580175886) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16175145169)) (node (node (lf 87421443301523) (lf 7084360455804573614104) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 1044926383417786406) (lf 3825639449) (lf 3825639449)) (node (lf 778315) (lf 9076545764274534137878) (lf 778315) (lf 778315)) (lf 9445872513899808129212)) (node (node (lf 855771350710796430) (lf 8264952087519248678956) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516151) (lf 140754334580840) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 9003056033251550101540) (lf 1990885) (lf 1990885)) (lf 3457327))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 747682759421771784) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 1153030365385375752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307900154029) (lf 9076861048134287851600) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 112162266251316) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 1130504671472320532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879316) (lf 8560226076996030562318) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8389566517)) (node (node (lf 7895918115861830975622) (lf 9297870667660967264284) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499755) (lf 1130531062167699512) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 9076734915458884042774) (lf 1728667) (lf 1728667)) (lf 3162371)) (node (node (lf 1297089471254331416) (lf 7084369475098456277038) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 141300197728441) (lf 140753864188020) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241477) (lf 8707800042780114944038) (lf 15638241477) (lf 15638241477)) (lf 3522881))) (node (node (node (lf 900803497552822404) (lf 116558433779736) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384971431) (lf 1098963530357309448) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323595) (lf 1153056753664835592) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 9076897092324469669996) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 1572928) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957911) (lf 828747553654112278) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248672278) (lf 8707691946493453205524) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 7986667575)) (node (node (lf 10330428896601853558792) (lf 7822194193255813709854) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466523) (lf 1130534361507938372) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 8560036937906308562980) (lf 15101305037) (lf 15101305037)) (lf 3326217)) (node (node (lf 100067236438150) (lf 116560312827956) (lf 100067236438150) (lf 100067236438150)) (node (lf 954875284611965060) (lf 9076464691784659927048) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7986798663) (lf 1153035866164822072) (lf 7986798663) (lf 7986798663)) (lf 3440973))))))
set_option maxRecDepth 524288 in
private def p27753 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c127f9c6c91fe53f2e7e58672a013401431550078d921cd437650058d5e36e2801c229071140063048fff888e10727fec6c50d8e36d42ee86f29ff73b3c3154ff98d921c1a7f6c03d1fd93fce37984d709da3fca7fbc60b1e613fd626b84ef1fe70fcc6cc4ff18a1e1c2a7f7c019004200746798d9909de177c7f6c45308053fae31b8db29fd309d47964fe59f8e3f927f3c45501093f966da87171b163f8e0c980849fc313e43854fdf801617a427684029fbb13bc0904fdb849e08fc1c44fd99dce1fc27ebc00b00263f5627882d702493f4e1f18db89fa3155424b4fcf8fc6213c3f7840c8a13142428285648bef17dc2dc4fcd8cea3f2e2e286ec9e0701ac7814fc980aa109c27d8fc59f863f1409e4fc78bd213b47ae413b881e04ec7e2cfb30fe93f0e2ff84fb081d3d360c48f4c8647184c02f841e86430c841ba83229f8300b47c54fbf809a06ec09d4fbd8bba18ba7ddc8430f193ee6286841e9f6f003c005815c9f6b002c0af4fb390761e627d8c45d01090b9e032841c85c70b9c1b682e29dcb01ac7724faf8a1610627d6c44f0bbe18a20b2c02d00fa004405b416182ca004c0b0493f806e07aa37ac347068624fa378c6f50b7e1bc233ec01501523a9233cc67d0b7a19e27d5c45b0b693ea62c084bd0e9616d27d3c4b70afe12827d2c85b0f7321043dc4a2f8dbe1b845174fa38362037c7524fa1843e099a7cfc5ed03e53e7631c86869f3702340594f998d921bba0e2c37106d616840e24f97879a0c6a7cac0df02bd3e4e06f81249f2302340694f8b811a02da387c7230ead1c2e38585c30e1d3ae60cf8eb90ac9042e0858f8a9f1f034c111808d04b53e3617b88650f97212c3e54f8b8b123a227c4c19d03693e1e0d1819d01693e1604680d09f07088c00b4f8190de21b40e688809eff18143424f7d8c0610327bdc2751ef31844344427984f21a1a7bbc60f0d093dd602b840e9ee70a741c44f7185ca0d6279dc1891e753dbe01e81209edb039c28284d49ed705dc4364f698c223d9e02e82029ecb3d9447486dd11c53d9636f86e11251217e7a888049017217c430880a9ec7004c00a80d09ec310dc2158a6c9ebf136c42c880f9096203a7aec4550066100a7adc1bb11511b3e2e387250d9e15927acc6050c553d5e293875c9eab0edc1ea484990b21c743b5c76b10913d4e2b6872a8f531ea47a8c84f0fdd3d3e2a8856309313d3602d807e9e972b8c0bb816b14e6016c5834f499e8e29640b58a569e8f05dc0b88ad49e830e5c39646cb8e4a1b2a350c6a10bc61cd47a086749e8b173c21883f09e8709041c44f418eaa0a1406b46cb8d96159205ec0df024102e605c800d01791a361e7868c9e7f1bec3a1473f8736194439841c3833e070a093c58b0e7d048e091800f024d3cf601880878bd60b540f84085810e002c0424f3b80b6021279cc03d07fd1d9600487650ec518fe31f84669e6b01a479a4f379d22207a3cdc84b0f353cd628b8ef69e67177c1fe4f3186120812797c4f10a6113ce35f84430c61139627284f30ac93c563b28f149e5b182c1014f2b86323c42794c09304fa033a793c5dd0c553c9615283889e47161424e4f21853a0c7278fc03d02493c7606f81629e3700fc00b4f1990a21e4241cc84f10712b3e5688acf0ac93c5e2f6803f08013c563c880fa9e2720743f54f118d921c32787c50d0882106a786c60908393c2e0708388812f068c04b4f0984e209ac1c44f07812a0342782c6390d093c0e30b841c9e0318541024eff81be05723cfc5830f3d3bf61d681b29df7046c08580169df3041c08a8016836716240d94ef78c26108277ac61708413b760ce8edc9de715fc25b84988f0b210c3c247938f2603fa76dc19d1db53bc63f48eef90761e4a41ac84310693bb636486ec8f8f15fc24c47718ee21f1a775c58107563ba6391873e9dcf21443f24ee58c2e0812771c83510861f9a409c86110251ed642b87b49dc321544104edf9026218442948179052205a40ac76b10291f3640b88290f993b5e0ce8ed69dbb163476dc3a303693a2e2c68e8a9d1f3a3c3f14ed78b1e3b5a76cc19f0346034276bc3b1036920f636f83970e5d1a6e41e869a9dab181c31446338b761c22318c6310b7618ca769c5c31da317143424ecf8b7616f4342483f8ede217241ec85f10c220f23b6c76d107d3ac61cc8eb09d9b1d1c765ce9110a53af64318855072a3af2764c3251d8f0df41414ec5815a06d2761c4650ac93b0639183af0ce21d0275fc06101a11dce3b987c905ed3af62bd86df0e5d1e7642b879c8fbb1f741ea4ebb819a071275cc0e703851f0e42b87c29d6f132c26f4eb5899613fa0f4c0af03d2096a759c64d046d3ac62bd864d0e613abe14e8ead84420e9c1c44eab86721b7c1ea872d0fbb21543ee4ea98752043c7444ea78ee6204c27f4ea5836a06c41d481249d470a6c17b4ea18af61cba346c19f028a070a345c5e90805035e34585c10d19035606a801101ad3a7e43583d50fbf1dc43ef482b8d021bf43a247618ec220ac2dc4e9d8e92099c74dc8670f7f21043df4e998d0216743a447bd90c21ef274bc0df002d3a560cf81c490ab215c42a4e9380b203423d0c8290f413a46430885e9d1f213c4154e8d86ca08da745c19d01621e7e1d681b48edf1dbc3cf41b3833a04440d94e89833a06ca743c463092d) (q (ReplayFast.packedGroup 6 0x18aa0dacc191fde180c5938b2505d20c1418682ff1b6e1b1c320834907ba049408f838909d63ff47fa81b50fd63f6c40e882f0f5e16e40fc863504ba08aa320c603164e2c941ac82cf07121e540fc87b10fb21fe42e88db30c0a1a9c13786410d111e56666825d04be36cc35382948efb30640218da31fde01dc3bf87d90ff217446d986050d4e3fea3bccc191a5e05c460c8fef205601b46978f111b4635f430180430016004c03b87770efe1df43ba877910a21f6440e884f10861f943fc87af0f2a1e947e1840f1b6e13e47478cf31fea048429881a50b4e077c0dc813701aa09740fc4e8f9fde180c82482e91d1d3c464a0818b1b4640ac6be8c191282010c03681691fde412c03b4e8f8c0e3c443868db50b7e18bc31584530d6636646d884d90bae3fac74783f2a09706446798fef1a5e05a430187770efe1df43ba88510fb2207442787e50ff21ebc3ca8fc3081e36dc27c860720920ba4788870d1b6a16fc3178453208e3662824c0dd0c0607e409c825d03720352815cc191282010c033902b209140be81785d0a093019c697817112823fbc0338d2f0c16368c0218b27164a01dc3bf87d90ff23f0c2e88db71b660c2c1aa835704020e7c1e4827f07120b141508cf30e1a13e4821502b9a5e30648158da2a08700748258076a05705a47f78077209613e427d8db706161c2a4a0d02b1b4630648248d8b1282019c1078d7c9283362c1078d7d1b1634bc0ba8fef0086002c0098063199a06ec03b87770efe1de44a088510fb2210c3f287f90f4a3fd42e881211b6606940ee81df07a6169c6dc86a70eb53fd67fe8ff49283182c02187770efe21443ec87e50ff23f0c6db894108a6366482584f92086135c1f985b78b6e1032825c77f0fb21fe420549418c163ef44a05049a092019c6be8d8b041e30627e2c4fb05de3f12824c0431b163064697820f1afa018c666860b02d23fbc03b8775109e1e243ca81bb2092018c666804305d204e400380c4a093080412e80c8a08733cc8218db5208f175c822c4d907e5410e2ee86c90de61bb4386829d07560b72820c18f005e01fa225c6090896107281fc181010540f6017807ca07706ec666494199e6362c6da82e3056e250281cc169010940de18686fb1b6d40d60b58cf280e336bc038902b183140ce2ee86a51eb140c6206902f818e3eec3f9502d8b1206c2815c45d202940a6303862aa04f18bc2df8706a04b182c811c45704f140864278794a01b00e48064ffd89de13c47fe8d98a03f143c1868160a03b0b5c27886f2a0370b3c1628388a03318dc32b4ef19de20fca07fc2ab059e0b446798db509b2037407f5013888e40527dcc609088e3ee2808c2731e593fa62ed8fe8a01b124c2004491892212142b246298bbe18a2288c5110ac940166d985d18bf61032038cdaf00e240146be85d1201a170c1078d8b0ba21acc31885c908a636642eb8db51eae36e2804c26d0482024c1154f5787c63d5a2e8c5c9164e36c42e885d31b6a366480c85c308a613b431886f31e661bb435e83ab024d40162e4860b0c5618bc2298d990ba640146d84ffd8bae36d27a1c6cd07110a3e1888317071101c66d780710bb60a3c3049008851f01c48088da3201a17043058d7d041e362c1478ffd20250a3e359863108a636647f78db70bfe012c2ed8b27164a0ba4809828f04ba0f340fc87ab0f6221443ec87e50ff20fc47e184691a5e19dc17f82511e850a3e1478db8a02f214441685b88e6f19cc33b87371e850a3e0b48b27164a0f8c147835904a2090414e8389060a405a809cfef20253d5e39a8f570dd940462ed86071fd31acc31546558c1210f413cc5df0c5d01c68008da3009636c47f48d8b202235f413c86050c0e36cc31b901b00e219547fec1691fa519566d886051b6618dc3038db70b76170c30182e91efa1fc43fb8851103a20cc41687e50f5e16e40fc86c704ba36d480e8d9907e6135c7fe86ed06921ca414a828d0d2208b432a501d8d8e36d4593845309da18c47fe86ed1e661af41688126a02b4054318501b9b6e180c0258fef00ee1ddc3bf88510fb220b43fc901ea03318ac80ac6bd1b7109e680a816904f23f4e7e9835684f336c480a81691fde40446be860300960ba480c8db7203a16f42ef85dd1b3236d436382790fd6207441787af0b7207e431b902084f336dc6da86c705d235f43018db107e20fcc23a84d9192633cc13c85b9105a21443d5901b03f240866d9825d0d4e1a2213ccdb1164e2c9431b8db30d4e36e401a827907c60d6414e82cf064a0e2406f808f002d40766d890111afa405480c8db70c06012c31586a71b6618dc80e87eb0fc62074427882f0fde407e2dc86f9081d40766d8862b0d4e36cc31b90111afa405480c8db70c5e114c6cc82e91fde180c02583f107e611d426b8c932036214441685b90d8e3ff46da82d702ee33ca80dc6030f5607e412e825f1f22333280cc30d202f05c469750159fde40446be9013809601dc3bf87d90ff23df27f5c5bf0d8a18ac2dc86a71fd54046025860b1e620814697830b1b6e3f0c3f7884f0eea012c7f7817100ed3fa66d1804b041e35f430582031fd209cc12e8db3199a17ec20687ef0fe6213c42187750f1a031c001817d00ed403e2ed862aa01b176c804500b8c7219da314c43d0c513c7618582048307060c78e469f8d3e) (ReplayFast.packedGroup 6 0x3fe02e8f1c8137026c09e818f005e01c46d185f501fe35f43c68d8b05fa36dc6dc83e306ae0ba403e8059199a17dc3fb881d0f5e07e412e825f052a1aac6d945f780e217d420785d109f236cc36286ab1da50c5e3ec87b085fb01c43888db91b6a0b5c1f18358830704f40c7802f00e2016c06f8fd51b6a1c446db830d0a1e060a07fc13d0136063c0178da300e2017417e8d2f01fe362c78e90411b6e11543888d991b6a13c416b8355024a0ba406d8fc881ff0bf4697813d00ba026c07f818f00e2368c38b87151b6a36dc6dc8fc709e218546cc8fb90fe221443f28ffd1b621dec1028005062e0c443c983f085fb01c47df8d8b058f1c546db86150a1e401a13ec465093904ee10282fd071103fe09e80710b92173c344409b8f3204f404d84231fc5026e3cc827d1afa33cc0388da30bee34bc04d8db50e2236dc6dc8db5027a064c67983e306ae0d6418082e501fe3f9c6cc40ff80e2173401484d91de203fa04dc0dd027a064c03885f5164e2c9404d82e905e207dc1aa83571b6e0b4416383d7071218d409d81bb199a09b4439409b827a3f1c6cc80dd032601c47e48db710ee0c04183809a8e6f016477f409b80e204f47e38d9901ba3f246db80290b9e064c2fa809b081a1fc442887e507e23fcc3c985e31b61026e03880dd0052173c2fa813d164e2c94155840d0fe221443f287630f220fc400480fb08d2026c39b4793827a2c9c592846908ea1cde60c8c928d8b1834383463585d23f822fbc13d032633cc038805b1f8a36642e780290bee36d438884d91b6e0fcc186850f0fd20d540b1883b0556036c3c945f799e604f47e28d99005201c42fa8635081e1fc4428813d1f8a366403885cf0fca0fcc26b83f108d2064c5938b250e6e0c1417f8c19192636e423a85f70d8a36c239bc13d03263f4a31ac4f9027a064c81b8ff48bef01c42e7813d164e2c9441687e50bee0fc431a84691832324c23a8db10bc61adc39b4ffb8126034a7fac13d1fdf016c7d84fd79fda36da362c5e30e6a1b143764fc5806611547a6427d827a1e6402e8da300e2064c13e8423084e020c0198d9884fb04f43cc819300ba3c746db8cf300e2368c2fa8b27164a1c446da8fc71b323efc69780dd09f604ec7e482e903fe0d541ab839f058e0f241c4827d20753efe09e805d1e3a36dc0c983090dfa250a7d8c163001e01f2780c09501a51e666c580711b4604f43cc84271b323f1c7fd47999b1601c43cc82111af91e6609e87991a5e01c402d8d8b0fde3faa77fc07d001a034a60ccfdb02c91fbe18c8f008f33362c6798da3027a03747e28db70f1a35f402e877a8f1b0844038477b9b461854102820305d209cc8028ccd0fea06ec41d879902710b3e2ad8518827b01c460c821b1b1604f40258ff51b4504f660c80710436362c1098d7d027a3fc4697817100e230641098d7d027a01ac30b821b1b162c94593904f07ba1dec167819106b11dee0388c19042635f409e806b0c2e33cc7d88c1900e2086c6c582131afa04f47f88d2f00d6185c1018273199a3b9417480dd003a06ec09c877b00ed0b1612e80c6827b3fbc67980711b4617d460c842f058a13e420787f310861e341098d7d0436362c0c8813d1a5e0c240338eff03fe06e412e82730192333209ecc1902e201c46d185f5183210bc16284f9081e1fd441d87990fde213c3ba82131afa04f40318ccd00ee00147df413d80e2368c2fa8c19085e0b1427c840f0fea20ec3cc87f310861e341098d7d1fae000c002813d05d207fc12e8273018e33327f7cc19003a05dc7ebcda300e217d460c842f058a13e4824840e858b01c460c8da3085e084c6be821b1b160b141848067030607fc6799005003a1fbc3f9884f10861dd43c68fd702d201da7ebc0711832084c6be80670436362c18481ff04e633344a7c25d02c206e406442c5983234bc0b880711a5e410c6798c190436362c82681911fae36d400982131afa2c9c592894f09de3c7c16282cf1e123fbc828c30b20971854100494f983201c410d8d8b1a5e410c67981911b4610bc30d8d9908be00844a7904b09f636da826cd2f183205c4826504f840a080c17e8f08a09b3064038821b1b16410c67981911b46084c6be8f1d1b6e13ec4aa467d8b1a19f2821cc191b4600740b69043209636da821c071183205b421784fb2085412e0388c19085e084c6be821b1b160c2c30a8201200a41263f7884f0eea01da7d7c6131f5d40ae410880d90ae203280fc2731f2140560358ef4a01318f48045013861a1c2a803c319200d401613a9004a00f01c438b870d0d9236d27fec5e3200d3fee38b8db49feb01240238d7d1a5e3fc61848ee49fdf1c446db4fed861a3fc278ec6151e393ee603885f5081e13e47dc4feb8e2a36da7dcc0710e2e1c546da8db70d92145630a87068a2314542884fb188461072788c0691f71138e27185649d1f01a428b841e9b5f1a9c316483390a220ca4a0c1b902bd1fae0638789909e1e223e8c18b203d1e562ef87948f4b108c3174007800e04e2038cdaf00e2108c80a479589de3fb23bec8610fa20da23bdc79910761dea038cdaf202601c20dac6090c5101c60388daf128206d43bcc1931f611a267fe8f5d1b3106d66d78071128230648158d7d1b463c443bc877d00c2010c0058013002205dc6798fd71b6a06d47e946418b82))) (q (q (ReplayFast.packedGroup 6 0x25060458db3004e25043f14fd783760ada7eac60f084125063c4875f018a036c4a04d9788aa365a099c1330ec93ca67948cd49fa711a405b4f6987de0fcc234846f0b9236ec12986a320153cc62bf8496991b36346468fbf1b0d36ce0138db29e531b243624f0f86d60c9275dc5df08013a962aa85b49d1f05cc43e4db98c0e18ba004c009010934de1d18e889a530f2c0df49f39d663b041088d268013002448547a7812202d2140c29f01d10026140807100123abc3d349ed8c0e409a3d3cfd31d4a06ec0c782b7915a06fc0e08f7d06d60f2c2a4891f1d121e9a004c28100e2002465f89ed1b72063c0c98fc7204a32f46638cd505c60adc66249ed80be210c798471393da04dc4f0468980ba0202004c18f001200b414081931f8e3a3c2ef84030a521a2215bc2eb056e27cc190860720451a262ef8713005a100420185850d1206ec17188ad037e0dac1e587410eae36dc6ca47139a5234dc389862f0c0e34e2747cfc7050201c4757819305c63a3c75d81bb1e1e06fc1e58db791c20ce447f47a791fe1e3e0ec88948f0300b404041df8b1a06c2004c071050200240c781691216077c6db8f291d49077e7578fd3009a1e042128c8f19de022c01181a7037603143c5878f0f061e9c05084a503bd1e060268d9719223da40138471011606ec05087810f1203127e9cd2d084a34aa7e7c0270bea36cc7e6cfd9081d3efe0138db30bea3f3a698c05d10a1321e6438d311a5a34ac2fa8051004e3f3c6d94fb990121f9a7d1c7151a710026004890a9efb16840e04f699922069c6784f3f89ea1a2a757c05f083500260048eaf1b463362794c05f10853abe01980090bbe100c200858505023ca402e818f03263f1c64982e30c62408c3038eaf115a06fc0e083b50796155424e86470cca2254470892311fe0e547554eaf86423acc6938eaf11e13ca6019808080130a040388f2900be01740048db89e533ca4798cccf03263f1c663871719a93ca614080710836063c0c98fc71d1e0b8c0048ebb03763bc4787cf29085633c47878da89e5336fc67a8f0f856e2632778c1bf04e20f3c0ff4ec988ca025a591cb211646159275dcd31085634b2004c1931d1e063c0b48ebb085601446988c951afe33d417580dd0376022c01181391f660022762c3cd1d91262e19a833d13153b060dd8d309d7736947478fc70e2e36a2693c1bb1a4d3ace0dd8d289d5f0bac1768d388b6f16dc1f8428180b63d34007818902be058c1e782811d293a96665842519911e363c680c49d4317d42064e8f9b1a10ac6c44db9999e10ac6654db7999e10c46644db590be12ca6d9c4711e8936c62f284009b5f1a943184da38d7a18c26ccced30d89362e2d685649afb037c7ca81631a5f0f3c679c5a11d29078604581a7004602840f087a70f0d21862c181b090af15fc2da485184ea1844101484f81f63bbc004484b8c2e107a421c609083d21060ce8fa29077067475246a18c721a82418c39b1d6520be016807c9053016403e482783223f5240ec6051b5d206e2cc8f3e9033163476241ab832e06aa0dec19903791f861e88eba8f9f1f843e748039052209a3ecc82910051da63ec87688eff1f643bf47f7903a1fda400c84110011f1642587c48fab215c3ea476790ae1d9a3fec8570ff9151e43085468f9321843e447a790761e9a404c84310111e0e42887828ebf213c3af45b9906216e23ebc82f0b71151e40c85468fab206c2a343698faa0da23e9c7d706d11d9e3e9836880131d9c004475f8ebe00223b4c7690011333639a85e31f99324e0ce902c9833183c20c45d180a21742593c0571ef9049e3918126964b01a4787482d80ce3cc23f7c0631e511e7e0ce879e81d3068407446d38e4a1b4a0d7c19d035d06c60ce81b0836f06740db46458e4e191239ec7230e791cee391873a8e731c8c39c41c1833e07020e3c19f038d06fe0cf81be8e831c8c3a047e9873a3a823f2c0670fdd1ec63098e8e8f5f019c7fb477b80c640420c3c58b1d8104f6246840081370df41bb831c80e31dec6d1809b00ae35f409e807100b6061c0288ccd00fa0034163c27301a5061e3bd8da30136015c6be8071027a061c1638d8a8f3304fc00b477b827a01c402d84490ef51e363c487e28ef7143420d45f780ba09cc10140718ef604f4038805d1a5e01542fb8da28ef704f4038805d013617de30b832388921072038cd2f1afa01c4029813d013611247f140719a5e35f46c5807100a6026c09e80ed1fd50bf600a80b28307183c20e40ed8892142c191409b827a01c46d182fd0136109c6cc8fc71b6a1c5c3888fd71b15026e3c68d8b00e2026c0b482fd1fda36dc3888db5027a36e41f1835905a20d5c17f8305030633cc7e28d990bee016c6d18b27164a01f431a877b005a1aac6668c931b66174404587f110a203b23c9c6390ce51e361a3809a858f0b1c03842fd813634bc17e90348ef704f402c8b27164a0e241368ffa85fb04f4017809b02d21dec6be878d1b160bf46db8db907c60d5c1838d2f027a2c9403e8059199a06fc3c8c1bb11591dee09e802f013605a43b1c05d00f91a262f2900c81db00a43f2876307e603b40044635852a3ab414b42818b4214d213fc3cd1d5d04ee02e8f690c2209fc140813a8bef04f403885cd0b9e36d47e38d988137368c09e80710136108c2138fe51b31) (ReplayFast.packedGroup 6 0x34c473d87e51c9617443fa8fb309c6348406e8138929f020c6f3805d105e064c19a8e06827305a402881bb02711f960418de70c2e01741914797849607ba275c6ab1d01020e04184e31a4213ac22a844908b611747188e4b1cbe39b40148b270fe23b9c7a28db308d232dc3cb8165032608447034797849608346e344eb810607d47f18e07010a06246b4832105d62852041c08309d6371a041c4e31a42020c718802908463f8c70384a119ca013c01880811e9a017c6b48e4b01ba0bac0dd8427004639b43cb85e10eca07bc045824b196d020e21180831cbe3f8c70381f509c634842758dc71e2e17b42468fc51eba32dc6b4832119260bac0d3888e89d7108c7f182091c0d020e21180831cda368c7404083884610ac2188e4b1c62017c0198fc7010639fc0c987171c0d138e017818f09c6392c02f84490105138e0c7802f0ec6379c04284551c621174736845b1cbe128467280510bea108c20687f11dce36cc65b802f0422381c1068dc704960b4c0f5418180b6060403e444b80be112a250c05909c6381c250819300f912862758de7094200c46e3820d08ba39b2275c4e31c0e016413981931dfd138e02c8bcd1796138c6e3803109d639b41088de70bee09cc2dd81ff03de07c414e8249047a0e241e780d489d7117425044e3842e0824736877b1bcd128602c80810062371c04284e31cda1dec6f382090941138e10b84a18326381a24dc10f0752163474442d184f63e4209dc49b0a9a128207fc4eb09c5008e06e816f0271002630a8f2a800701c400480230006323c665894f0fca32fc55b8ab500ba108c22e8ccf0bea27cc66380ff19ae13ec778871119aa3364168813b15f225540e889ac93e7000c00484551992117466780710046323c665894f0fca32fc02a805d084627cc6698697100a20bc64049f388ba27cc66747e580060024011894f08ba333c3f28cd700ba1c5466383091f612be666986971b6a10224a7c00902d2000c6478ccb0846062465f805508ba11540c9818f0a5a333c6648cc7197a17d406e8029081a247c15b833d0fe2073478a463d848e18f46484805804e11c42dbc4b1100e20147738f510b6d17fe06f8f1e86230a7416e43078c2a080a114c2290b8d036e07480168007002422e80030326002422a802301fe01c4183805d0846214441783111b82367c6e48c9d0b9e1a5c2e8847101b50c4602884070bfe10343f98fbb06223bc40648c8686230c244a781fe819306ec27d89ac8007002422e800900460c1c22a80710846000c6c6834710fa06240c78ec1056d000e028840700ba17d420687f10fe63b9c7dd8c8d0c2a1f94101820504ba0f3418880c701921e3404480031916321c57c8af71e8a00b47ed8fd2991b0144646882f0312063c15b81bb1f463aca646c5f5081a1fc47738c8d0e2a367c6d98c9c998b217c20644f589ea10121efc5c10ce50b4616883df06b13246047822a8f1b01343c6430780120c1c224845d1b490c1e0048d97004601742118071060e1124428882f1b4e33146484307991e06240c78306998b1a5c6d984710d41326e2358546991f008c02e8ef4991706ec6954c859d9e3d6234fc6050d3d1e360dd80c88047008c6628009084601c422e844908aa333c6658cc90f1a32146458c8e9933163469b4c8f8b9e2c9c30f80da991711a4237816504a63342642cc811b661f8c7a88b2693e71c5438b8f2919ad1e360c98211198d008e004845d00450c1e7eb8d2c81b71fcc40487f11dce0fb425684d70183169c29840238012108c0388023060e01444f980c11afe349c2fa8455081a35e43f887f30f1a3b9c7dd8c8b018a000c7a2846908de05941298d8081830144038800908462c9c3f887f31dce3eec22a80c11b363b0406480c51fd6097412f80031b7a3da406d84d71b7614c423785a71a650306004842300e22c9c3f88ee7080e01443f98fbb1012115464285cf0422323c06081bb018a000c1f984d70a62169c30f84b28183321c0608003018e097412f8d351fca34ea060c0c1192f11bc7a24c8f964e1fcc7dd87f11dce01446468eb30192031412e825f000636447a280db08de363a642cd2b037608440648d8704ba097c6ce8fe51b4127ce0c7819313e60ada183c0230012365c6bd804f190a11246d28d2d037601c43c68c91005a20bc747887d002636240b58cf1104e36a43888dab1b5a0f8c1ab8307037e22b2642c0090892064c6d282111b1125067a286a19f7212c2011c009084601c402d8189105e3fb40288c8f004635fc7df8c8a804700241f3805100e2016c41784230c062c9c3f887f30ff23b9c7dd831719ea008c2e78941018a0324001825f1e8a0fcc64c846f09ae325c2988d7d190a136464f86a11935323e64784551af1323e028805b105e108c3018b270fe21fcc3fc8fbb062e33d422a8c8f00463f9a7f6cfed1af711246bd4fed9b2e062402d804f089236944a08c909b2f11246cb4feb9d8232547f3c08b018934ce593885f095d33be3538f5881b7094c3518290818334ac6998f4504a611a40b240239dce013c0dc815f02c23e5406d82e903f203043b28023191e00a464240239b66008c6774fe587c61aac14a4fe187c60a5a3c6c08b0f1a36ca50bc9ad025a285a67ac05b105e325404580c50372057c7ca80db19ea008c3b44fd98b021ce217fc2ff02c5)) (q (ReplayFast.packedGroup 6 0x3d4a6e4c3370dfa35ec36e8d9c9b8f15cc41e4dc185ae1bc234dc69b0e912c3e5408171161d36f62d0868c9b5b184c20c4dab8d961bca6d4c86310aa20f26d3c5730dba1cba6d2c6dd0fd1368608e8e889b3f3b2c3974d9d8e3a365e3b588649b13160c69b4d878e061d1a6bec6fd02620bda6bdc3bf0dfa1d1a6bcc29b0ef935a63b58858902f205c4344d3d8bd607b269ac8590ed61c82699c4670ac934b601e8db09a5717143394d2789e21bc2690c03b03d533d62f081ec99e3160c76d4ce58c4628da66bc5831f11309e034841a98070f1c1a683e4808f011c613805700aa300a613c047184e014c6034047808e01240258d3c99ab178401881ee99a7018474b4cd181c20aa2667c1f30162048a665c5c50de533263be87b3046d331e2f6803f03dd31de01b81ee87b70f6c1c4408387c60a52003c0071cda13ac6f38083042631da645c5ed1915001e2758de7010631dc003820b1b8d001e00385e119dd1fae01d87ea997f168c74a46cd8d9a0aa265bc03907fd102e2f6803f080908ae11583888267102c09980c489d7001c275800704ea32da65ec0e309a932de06b8006993b17142de86f2991f09cc1484c8d80760b6c50a4c8b807e100a643c00d08cd2f3628385030ac92f2e2778f3895f317b4226813c889f177c227813c929f00f479f413d807204f23f5c5e10f5f0b4c0f847a580d23c323c6c5d907e113ce35f86308943118c32243d78c1218b2163c29d063d0b162ef84530c5d001e73d808318ee001c00c82c51cda0f5c1638cb7007200dc01a8e311b8e348410582150bb2379c703860b0ef61ebc6728d69008a321c03b82710eee392c77383f309b239fc2238fbc88871afc14b42c7858a39b400c800b010631dc1638de70416371c01d8d212002392c0bb84e286071afc22c8630858f020c63b877b1e5a339412e8045011640bc72582c700ee1fac3ba42c7810631dc7888442858b0064005800d010631dc109821b0432379c7038dc7007e00ec01b8e311a4232dc21a82c51c96012c1638d69061207fc12e827319ca022c81742c7810631dc0b6878d058e3392162c5cf010631dc21a82191b8e086c70382131bce2f345e58af91fe2185c6728d69209e01140b68249059a01dc0f687770bd63b9c8228e7e800f39ec0418c77179a2f2c0038cb7058a0c0c6e383d71cda084c10d842f1bce381c4a78e4a87af108c0418c770c620f5c35f8e4b085a397a181c08318ee108c10c820b1cda379c30583031c9601ac78643d7810631dc32a84f31c6210cc72f4303810631dc21684291cbe38c435f8fac858b020c63b82c5060639b41eb8dc7041608546f38e070f5e110e0b88d6887af020c63b8bcd179617840f881ef074e110c6b484a11bce083c703823d07ad128603384a087af110c6b48169179a2f2c161838907ae0c141ab4443810631dc0ba816d1c0e0b4c6904303810631dc162816900362f345e58213043608646f38e071b8e0c0c009806b00ce018c7258d6919ca05b404585d11a421fc4169878303d6047c11681a5013d0c0e221904f0b7607c40f782c3047a3c241c4830303fd0b160418c7700362f345e587a51c96322c672804500ee1ddc3ba87830f120b147368213043608646f38e071b8e253e0358617209e110e12482cd03d50b160418c77011601142218dc70416379c03582c51e59110e304808318ee006c2f081ef045a028c2348c8d1c6211c472f8443129d323621e84009917020c63b8af91cda1dec6f3820b1b8e1784640c609088e18ba57cc065010631dc1098de704e622a630b82028f4b020c2718c768f1b006c13844e38bf6012c00d90490819001e73d808318ee2f345e58c811b8e08641058215003e39b46f38e070ef61ebc3058ce51ad2001c127904f00d6392c2718c8704e1138e0418c77084610b421484e284e3011457c4007810631dc6408dc70416379c10c8e6d0ef6339410a8e070f5e35a400f800702e206ec6458271037e020c63b82191cda177c71882151c0e082c6f3886f113e0794451834f06960a5c77286271c9610a44544007810631dc3bd8ce5008a1ebc6b4860b02e206ec645825d0f1a081417480070eea1e9403b4c8b8f5e35a40418c7702e2182c100828d069a21f2643c08302e231da3c6ce7b0ef633940358e4b010631dc3d78d690c1609746438e5f085a17443f98fbb0f19321e35f84590c5932060418c771916381c6408de70426321a645c08318ee086c643ce6d0496030a640cbcd1796095412581ef127e16ec2de82c3209e3c24008820104560c0c1c44af9a092174212ac2cd04a92ade2d984c4942b17ac0f849f3853a0f3418f484f828203a2061c5e103dd001e02687892042001c061425584aa07aa271ce5f1c62177c09e44a18c161784102820303e209fc0f741398bda07c2041c4a119ca04e421180831bce0174040802d196e022c0188dc7010a05a400c84e31a423f8c0c48e071ad20acc0d3804d01ba213a3f2c1bb115504e60418de71a6239ec02e84a119ca1f9472580510ba21fc43f98ee71f76202409c8cb7011627cc72f80c704ba3cb41018e6d0b761a5c6d984b11c6211a40198455080127ce0418de700ba1284672845b010a06247788f5b1ad1253e35f862c88a300cc22880808feb17b40f741398106379c02e882f129e04e40c48d688273128467280831bce) (ReplayFast.packedGroup 6 0x2cc01c84968177028455384a3049600dc2b1819d0aa2068c05d87f5092d02860508acb018a13ac06c8b42818b04ac0628a770946158c2a88099093a108c2198f1716f513ae0628a77009207d409580a11596083c85c8b610bc21fac57384eb00ca01845c78b0b02da138c86244eb82561fac57385e1018a29dc00d81a103463c6c5bd8471034e05dc03b87771dce1e0c82380a5178e08b4842412b818a29dc596812b05b708645d741b59596036613980d882572cb40628a7701422b2c3bd80c784162d0a050c0a114ee031625185630aa2026424e838306e206740628b7b215a096c22a8f16818b11c448840a199de006c022808b0946158c2a88099093a03145b0812b1782031c77387830266086c5d781b516f611c421983f10142028c2eb80ef045a2f1c16d8ae6836b114c78b4133842a2cb2095c0c516c233bc00d808b036a09d402288511152019c5c78b0b02ea01dc3bb87751ea21e2409940c599de006c045878b02562cb42758cef0036022c5e08219175e03143b4c60b00d63ffa095c099011633bc3c58ee70036128c2b18551093a13ac5e080c5218e01ac30b8b7b083a36cc2238bae818b01145c7842d04e240bc2e8825d0fe63eec062812b1616019c18481fe825704ac3b244eb808a15642af819f036a184413a882d115241445858519171e13ac7e184fb0ff226b43bf8769025601da3c5c0450fe2031c5e081b50c2209d441688a920a22c2c5c78fc309d5031e3f8878b008a031c12e88a9171e10b42e841b5885a10dc2198b8f175e2dec35381b4a18f10ec78b4cef968602fc1c183792172082c59685e1218e33bc14188d0a18f097c862ccef1781430e2968523083143060ce90bf833e42f685d896d12ba073c49950bba17626740e48946a17707540e58936a1732d0c1098baea16f3ee41f840d98346067c03180d8a16b22c40e48898a16715ec1ce8730a1631ae435b85590aa216d4857c19d033e42a685488fe915301ac45450ad912a22fc04e8910a15722b444a81cb11fd42a6854888703a62262854c1d9039622c27eec1a1033a3f7284dd09b14e540c620385f5213640c254ec5db0c592a6654c8aa3084e2a72853c1a715c52dbe215843116dd42960d081a30066005a851c42516ed03be773876501de0fba850c1a1033a00ec1698191023d42662269098a13f2d542148b50a13b182c3154183884610a40c18b8a85b700ec16d509b94d6109c5334b73a13610d421b8b72a13729bc2188a66a13313b41fe50978096103a84ac1a1033a00ec090509386161c22848c1a1033e14340af508f8bca11342458400a11b06840d1801693d3097c4f4508ba11600fc0198a5aa117299c0188b1ea1130c247db4b21963e10a459050878a160c7a842c2d503d9198e32c86630b8d420e2c48095011a15941b98f88a0d73b5c01a872c8dd307640ed886c82af05440ab801685b70b6c83546e58dca1ba42e35081879e168c0ac81c2a0ff170c2dd86f2a0fb0f3c0a281bea0f7168c0a381c0a0f3168c0a381c2a0ef0f3c0aa81bea0eb17a44a78403047702b40db423584760d7c11a5073912207344534e379c3631842148e36a0e318ec233506f87621cf2803c58f200d1cb62c7872ca0db043c1714dbb983a36ec1098d80a0d717ac0f950638b1e418a834c111192541161d490448e7f15ac725873e9f7f166c7df4eb38e8e365c19c8eb2a0cf1bec75a50658b063aa2831c10f0e5b0ec474442338dbe0e6c326872d10b2216c3e287b904651f063e487c0a06f160481b50618ada20f282fc3c9052141760f2833d0c3e0f8c6c6505b874a1d3c6014ee9874a3ba282cc39f069e0f9282bc06303fd415604e82369fe33fc442c5053867a08ca827c7710e4141367488e9987823a62160c39303ca0cf416050498ffa203423c854109bd411608781ae8d3712a434d50438bce07ba81dc74f0e7a3ba4665c5e3199619da81bc74f1dd140d62bb8730a05b1c746cb8746a04f1bf46ba5025813240927fdc06703fd1f4e1c9829b0652079415d8ffb04750da62f381ec85e707dc1de819906d21f4c3e587bf05e5402e0fb8260907f402c41f81aa857b11e429f85a88467079411983670579409607581aea0470e8c1f250218f761dbc0d550118ad216a2806c1ed0bd6179c3a0500b8ca215dc399500787623ba2802c5770e7d40061d881b29ff71f143db4ff786c60afa7fac59f0b693fce2f1900a8ee31dc44264ff1901e137a7f6c1fb1f2d3fae1dc8f298b323ca27f3c3b90e8d3f5e40b84fe9af716546bd4fd38dfa1c72405c4cb0df6137c40587469f7f0f147944ecd8b360f1437d8ecd1b49397e1d78e5e9f631a043a44fad853a0b827d1c55509393da62a3880f08d711ac26d4f5d8bca100a408c77110211f761c887dd0e5d3d6e2ce8d7a9ad315cc38e8d690e5d3d6630f871e9e2b0a6c1cb8f149cbf160472f4f3f8c220802796c5831d111c6e37e87471b2e1c6a267c4cf01d1397e3a58e5e9e571f746e34f298df61d1a179c2f30376098278ac2bf0f8a3bfe42c872e8d3b187c34e4ef19dae163c1298ee89d830a2c3a94eb38dc21c7217ac1f705e93a5e0758e889d030a6c37e81f705ea1f2c4328d7a9cff045c1704e7b8d021a6a736c64b0e5534ae2df8d2a9cbf199c7744e4b90ba200c2d44e318dfa381e6ce8d7a9bcf35ec36e886310aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1ae41b88379064e1da41268297156e0f923bac21b041e2cfa3b4c6b9013e06d431880c68c5b2c8452d41b5842e086c52d40c794e60854594409f86e20de41bf819f018e13ac04f862d121606d402e871320820b743b48615010a033c0c4831f1316188c56381bb160d1da61b884eb06fe031c0da805d0c5a242c389904105ba429404f8379040a1da43ba86b9098a16cc1f28db68eeb1dd410b8b6f00e11dd63ba8b9c8ed301741bc837f13591c4e359860b153906d6316809f09d6031c38981b50ed118b604f84eb018e18b4389845d0ed118b604f84eb0c59033e0d1819f04e6033a316c05d01b218b422d845d0342067c296852102be000c10b8ac70f222c1a316c1a10346005c03d87f4813f031c49d862d0ff2242c04f90c10a5a42ba3fcc05d214a0de41bf87f91dca26b677a850d210d027e224842306f20dc41f286b709d62c6c02e90a516a200ac6988b65033a2d5404f8273050a2af42e887f11dce1e3423480b90f0742b454a409f89d62c6c02e90a516a200ac6988b650346067c0678291211a2af41168253005e174454a8add0fe2022c0d38783013d18b62ed86b30c161174316493b818e068c0cf893b1d262af249dc0c709d61c4c5ae8b35070606840ce8379034602fc4d6805b1276094c54a8a7705062d9412f888b034e005c0178adc94ef176c22e881c92771acc1c1837912760a424d6c0c715fe06ec1bf8379063602fc06384eb0e262d7459a838306f2067c45281f7114224ee34f82828ff32d745aa842716a109662f3825903dd1da65948209167d1c4e389821704222c5a389cb1b041a2cd2063c193018d123e2478f86887f182c7f44309887e020216dc25f0e26261a063c0c70342067c275876915ee016c0af815d061220bc58b8a910ff20b6c594812b00e2424427c85630ab215442af8b230856015c7e28fcf163d1fe635b8b308ed31fe43b4482d8b6a1fd23fcc0c7070606741bc819f00b2017402d8ab315f60834583869f161a0a0c12f8987127607244b14769818e1da404285210feb1c143c5c19d033e1de644a81c911591dd68518b8a8ed320bc0d0819f02be2a3c0ce908d005e2b5432dc1a7112913ae01880ba85b7117431840c785b6031c2e285bd0ed2196c042802f00620dc42ac855106fe13ac7d583e31eae3dc23b4c76905b5031e16d80c70ed300b40178031006615642a884eb0ed21ae4042829707c63eaa3b4c56306e215642a8837f093216d435b83e30cf20d6439a82e48c531acc2ed867687af1acc2ed83d689d7002c017819f0e0a05ac76c87911561031e16d800b005e00c42ac8551010a18a427583e3050a3eac101870502d62b6422e80c689d70214016802f006200cc858856306e20dfc8578ef309d518a616d802f0ed242c43144769810a15442ac83e31f561c140b58af28e0b067c0ce8f808c5316ec04282db005a00cc2b182950c5219cc77990ae8c530b6c017803102520dc42ac83790aa20dfc1ac835705ca1bac0fe8735064a3eac382853089d713ac2f18f7089d70dc41bf86731ee21b941ac42db80fa20a402e80bb0ef20b6c0cf8791158e083455c42db833e1e4455a41b58d6618c2095c45b0109031e571820d15ad02ee1269042814302ec0508ba10c52031c59680bb01422e8422c82da818f02ec0508ba109d606d40188a7702562dec05d80a11742012c22c8baf0bea1da43ba8f51018d1da605d80a1174211645d781b5006229dc025803b15ce0064211819f00ee42e410d816902da2d848448b0a836b02845d080bb036a11645d741b581422e8405d81b50c53116c53b41b5817602845d081b509d711045c741b582562dec010861b0176108c85c821b16c2428457384eb1782021c5e390470fc63d442e881b489d704ac5bd88510c2209d4033820120a22c2c174800701ba05b47e4412b81422e8422680bb81422e843b4890b01762b2c0328059025502ee485876901422e8405d8b0b00b601a4095ca77171e10bc3c540bb8c5229dc09484eb168602ec5bd80a1174206741bc837f033e04ac0428aa70376221c0d38ae7031a2d8418d82eb114918a627581290ed202fc037806d01762dec0508ba12172182435f862889d7242c05d8b7b0ed201ac02e8b8f14ee10bc27540bb921602845d080bb14ee10d43c5c303175d02ee3b4805f171e109c05d8bae8ed30dc40ce837f01762ebc3b48aa70f162dec846890b086a29dc01780311fc62b9c5968b6105ba069c159888c8f17068c0d080170346068478d8b2d01762ebc019821914ed1e2645b809d11bd1da605d8baf01422e840958b7b211a00b453b875d886a242a095c039091a3e1a063c429081902ee0508303174102860508aa7025600e43ae876901021da43ae80c7159604ac1c1837900ba2d0c05d8baf0bbe20745e0828304be234205dc75d00ba2d0c05d820d16591da63ae845502551d7653b80bb165a04ac1058219168613ae5d7860b058904ae25185510ac6125c0508aa7033a068c0958133805a02d2095c0bb165a29dc10c8baf026604ac5b04133817604ca095c0c715962dec0958b8f084a02ec596802b179e242c1b8855107c61af486081690a5a09c43ae8bc120661d02095c4a30aa2158c24b80bb165a02845538f87005a29dc105821916861da45d740c781762cb476c805914ee018c06340c58ac606742a881a30172) (ReplayFast.packedGroup 6 0x2b9e771865695bb042408c801695b3055c0e14ad788ca2a7256ac37d06de0b7a565c0cb002d2b1e0e18eb902c52af616f82e1157300ec0f749d18c9a274255bc58d036d20b62c683a9105a1fd474487e10cfa042400b40c58aa2158c062849c95673a245598f88845308a41c440c3806e030a55ac0371f352ace01a80b695633e2474480351f152a9e150838894cf299c1724a9d83863a5403080d2953300e42024a95802a058a548c05d03fd2a3e1618388950704740db47058b121c1253fc225094129ee1e783888f2f00dc3cb4a77875220b2537c55b092d29ae325903494cf0df412d46db8db6405a531c25b04420a5252fc3a91d11296e1e18e7a94b300d4667471b877e1c6a402c4251009295e0ce908294a715a426f4a4f8b2a379a4d6c051205d19f6006867c8d3f17a434f498b87863ec24b7c5931d6908ce19e823292830ebc77844e3885a138a17fc0e505fd1b362ce86cc8d470efc351493b80c6407a3c6c02b0f1924d62f59084909700a4823482d8b123682004c50f0011095601b825490330f2c67947f987223aaa3fac19d10311f860cf87e089eb0e8c0d942cb859613d21ebc5e907ad1e461d290368f17163c837478380d6212a3bbc03f1f3d1dd61e590788ed33e2483580b68e0b3a247c4808d1df51b361e287468d4716646c3469f87fa163483a46418b421d442da462d9fae1d1a314c145079e0c6a29ac3911b4d14762e18f6c85f7131424c42f985f60d8c17c44f581c21b321ebc03d09e903660d081a301b10de62f18fca84e31cd412cc5b30ea507b60e481d1113106d67ef841c830714642da853482bb019476c40ef81de21d4079888c81df03dc07a886c81b300dc00b40c9806e0962063c3e30ea9027e01f80ba81071a8c138401f813e158c2a8801f0106031c2f380bb049a00dc01f84990c52033c06c80c8819f033c5398a5f0422298a064c01f018e02ec01f80370032002c01d824d03c6020c04f8851019205740778b5904362e72077c0ef158e086c55e40ef8ac6154424c819d008a060c5ae8aa316ee2b8c0458471086605ec4b7807701de1dda0c1c5630aa212640ce821b0f05057600c8a6f2116293c53d847114e61a5c5b989408193179c0ae40c78106027c06480c714c606d421f8a72818f027c04180c9018e10fc28e40c7813e020c064843f018d0576359909c8193032452d8a5f0412298a041c01f013e158c1bc855106fe067c0ae81830bb61acc64090290c6218ac34f84530b86170430581ed04a612643398083211a0f5c06a8061050a0c941ab852d0eb618b21ebc3830ab20de42a8828300da0a540c583e31059020e1c1837106f2154400580411db2407414180830e7907b62ed869f0d6618ac305863108a60e0c0ce83790346067c31482911e9e0a0c059800b1f09057604f856303420dc42ac8551033e179c05d824d007600dc842800b007e07b424c83d70b6a1cf433c90b106920d3c0ae8f490e090f5e35b8fe0830715642a8848f01b20f5c1f185b50fea123c06c83d707c6062c0c18a8687af067c860818b0306294c3c88a588307067c1eb8791030518b65438b3104162d32314c6b30c8218a22afc03d1fb9123e3fc876914e50f5e5638219156909c630882751f39060e583821915ed033e3ba862c8193032410a820f162d032659a820b1635007e35c809f06e2067c0c1842308b2113422080c9126a007c005806300ce123c05d80c70a3a033c10c8ab50abe2bdc13a8f3f1fca05c40dd8295180621ba067c19d033e2b1c5838aa302e206ec43788870322429a00fc9350192060c220844d08b2108c067885107ae157c10c801f17162b1c1388bb28abf158c2ac85510abe2c8c58f8ab5165e0084138c78b04e114765ae82191635031e10d80c687af113435c81a106e20de41bf819f0bce02ec126803b07ae07b414b82e107ca33342d9852b0a3a1c140af8f46926b03240c1844d08b21ae43fc80bb049a00ec14b893500160f5a49ac4590ff2179c0f6837106f20dfc17083e50c5a33342d9817d0a561c123fcc7f9167e082c59447f98426086458b462d96ba084c59a43d7849a0a5c2f381ed017600dc01d856303420dc42a8819f210a0d241a783e302ba1cf47a386791de61c12064c183089a116435c809f034206742a8855f033e29cc53380c914be08441068a6314b6179c05d824d2142421401b800b03da0a5c52b84f714fe293c1a4834f034e13640ae8f49126903260c18459013e29cc2208a6b089a1ae40cf83d7036a296c53180c900c6019c5298a590376187c45940c9889a299c015844114d6108c0d0819f019e214478e8a5314f62a0c2e887f11dce1e3423484c30a5a14840af80c914b10f5e35c809f0176093401b8291191e293c12e8a530116014481841838c5a060c1eb476994be083452d43d792160f5c04f893a830718b448586b900ea060c847803f1359060e485862312160f5c35c838306f22ddc7818b3f04162ca405d824d00160a440c18ed9050518b648586b9013e1da43fc898b00ea26b4316821906062e2c2148b76935b0dc42a8837f211e122c2f29099007a0ff431884c705ca16cc294873d10ea221431186df176d262e485809f060624ee3118a728ff31ae404f85e70176093401f803b006e07b414b87f90606426a3fcc19d00ea427c181834f153221b431190a68ed3)) (q (ReplayFast.packedGroup 6 0x1b9c3a04bc79b8e1b8c7f845018df614021d7c3af178d1ad62cd8c2484e31ad4138467d833a19f24e4c38f139106f61de81bc95ff0e8c5d044d3820e2bfa153c2a709a540ee2c0903a9017166440550538726414a2dbc4250b6d3ace1dc8eb296f706741698b7b0599277e1df89de883f143420f50f385be253c16e50f187361cba877c36b063d27261cc89c8909f041442750ed81d60652875d0051175107e034841ea1d3004400580b2a1cf185c2e34a9989262a62533ca6707fd432686484f69fcf16547f350e5802a003c05b50e381c60482870c58f0e81437e22f83f50b8d27261ce89c895070ea454141ed8b4e07b253dc19f14f54376645824b0275436e56e8e88a1b3322c09d4eb99d723e2a427c4d1109d198e30b8662a1af415c18382c6a1ab15ac2b48912a14f429c44f50d39e2e0ff479c85e905c51da62c78ed7011a1da2868cabd0b861bb2867c5dd0bc20b7a866c5df080525c62b7856b0ad225c2533c03f14cd07b60f6886f03ae221a0f6c1ed039a21b259fcaa70dd90a862c58496853f0a7c1c082a1167d432e2c68496a1933c5c171484f853e213a4b9c56d0ade15ac4b950c78ada15ac48c4dd18bca0ff254cc5e5153136361ba836b05c935fe02f8c1b8062020260bc8ab013a221a547c03116190b361668a8e982b306c6bb8c17041a086460a4d779836086c1088c14982f305c1098d769837306c6bf8209042a30526bfcdd1041630e260dcd8d1afe083c60d46e98dd222440eb8878a18b17a43764a67874e00e401e8a66a1830df41b782e4a173170c26a5073a0e607640e98886935315b42b589a8a163170c2dd86eca15f188c39050ad843e1b743288732a14f401445a42f587760bd2852d0a503a2076c45350a590de074c43c50a385c21b24579cd6915e542861c68391118d2a560088a94837b166c09b81bc9d3f0ee474f8f288f831f0415f44ff89fe20f27f9c78b1fe6401a84fccc706d224fc09d509b853640da84cc14903f60c8282fc93f1a4206ba377c5eb0ddd292682f8a491415417e36f905e8b1316247c4509180c2057a845c0ab021a06ba749c0591d260342755c00d1d554226006800b01a14216018807ca08f1cb4081904720f9420e0ff8a9100ce065240dce91103541462c6810d20a141d674f86a2a0df365c38f4e9b81ae3a0a132ce9b04c918a609b86289d030ca41e18e8095b3168c56c4ab7875a2ada82fc6dd140d34f682f83e48e7734f41b4873a8ff319343fc5051815a06c2823d06b1595410e01c8f8a8d9f184c3674ad78aaa2b5a81bc21f07261d9a81ac45b208140ce0068015024916962d2856493a31cb483581248f273b3c3c9453b8a76192c4e8453b8a76276a818c52b098940be1d78388a03f179c33950178dfe1c727e7c0150026034a524c6e11491284e5098fcf13f5284e19c832d1425400e152831c8da7111403f44d389a61b4a7ffc015001e02d27f4c39714d5098e1b3829904c53f9609886289fc30a8c18f4fdd81ee1b8415f4fd78c12171a7e7c33113ed3f2e364907f0e11098e18e81f504c50ab61b382ad046118a61df87031f1a1a8a101d07d028a080c31442698bc207c204dc26b01350996134836504c90aa67658f2881cb03941544139807e04e27e4c05901a53f0e007801300f93eee01b803505b92f3e1d58bcf07c9287e37e8a1e96533e8c59480b69f633e14032805908bd3eae00581208dcb0eac37282e100760b7a7d1c011001602da7cfc61f0e353e7601686889f0341f413986289ee300cc09d4f4787523d1a7abcf1b00620b723c6c4230f193d1e0878c7720893cfe2e1862a98630a243a94a41842230c229dc651148113fe29d84fe9d93089c0548ec8909b178c33a47cf8f9e2132386c6150e193c6e16e8d6903dd3bd62f386749de31c9c8014ee38bb618ac76cc5c10ce905560aa814f002d2a9e3928aa69d7300d401b82e29d57002c0694e93801a01f25e7cbcf0f1539ee417802d002202ca6f3c6d70ec108ee2c683a9047536de36486330dd936862cc8d878e061a8c26581311fad31de6b48c7705b935a616e85eb05c134c603481628e670e6c11b8fa50e6529ee14e8a7a99df0b7c2f38abc999f0e6c6d34c818b1619943a0426787861a041334c2987963a52612c6ff099604dc27f420384060c7a60acc25182a085c6144c538a7a203426f4bcf85ae1cb25e3c58f1dae094c3a04bc184960b725d7c1491fd920ae1dd882a97430f2c1f24b8f8aaa029c04b4b7b8a9e297a50fc6fb143d2dce2138c5296df0a7418d4b658386018474a4b61874e046405581ae96bb01f4417802f035d2d664298e910d452d56016807e96472c8c6184b5196da2efc10b8b32840718540318202969b218c3514b4380b23e4259fc4d50ac92cd61e18f2885930b241c44b319bb630c410a8d84965f016c0b14b2d8f960be2594c00f02c52a0e2c48a829647308c1068c729643058c14f80df05b92c7e1c8872e9637158c322412786ee096a080c665024d03f60c581c2800b040400280fc962f15247d14b0b843e2c2a3ccc727044a0e220a1c1430f312c3602c8080956f02c455b4aff827e133a3e4c42f1bf50cbe3e487bd03ee0cbc57f4b0b85321df2565c0cd15952c1e36e8d688477046411d41e383c60b7257fc2f504c30d9c1304afb9d2a023454e4af780ce080a579c6ed05c1) (ReplayFast.packedGroup 6 0x2be622d890a8f0f220400d86c10f0d2ad622d8c1a9103447444049878e461d4a47ac7271ef52266018845b1e99220600d8787177d207622d8fe28fcb2a243d7c213169d1e1e37b80230dde443a35dcbe1170e44d457a46b180761eba24bcb63043629e2052c45b031e0212011cbbf0e222f8200dc4590d7e125c26040058846008c002801b1e2e1ac435d80a522251aee35d842d08522dd235dca71084a29a2358c0230846006c78b8b25000a29b45b88433171214de0528b9a803700142118537198e18c4125801a8a6f125c00240a58b66029224bc2ed0ac2153c89180c3093d029639180a485db15842a784990192125a052c6bb0ea5006e2b0854f0036331c24c86b1093d006e2b0854f0cd21afc24e400585da008c5928423220229d45c68cc702723c5c645842d045a0aac23484d7173e2be42778aa515ca006c0d38177014a0014777878685db008c592842306e614dc09c8c8b05da1f9421784ed0a3e2e5c236870b22591f9629b837309da147c540846d0e161a1e3888a8485db2c94011853708463c5c02182ed0d0e16cc5444687885e16cc5cd4537a22a29b42138a6885db2c94011804308460bb429b828b098914de5928023008615842ab837b0a9e331c29b9123093e2ad474a81ed216a220229bc42306e6153c744905f023a14da176c3730aae0dec2a782691d123a2c7c487f50152417c084801716ca42944408903039e22c2134c6e91102240c0ea889880873d84538842f1711008e59284230062452c011826905da2e34021808485db008c09c803104d207c42f381eb06f6452c02c855700b6071c02e85610a9e092c24f82ed084e2ec45648b09154a11d43f242ed88462de459c8fe304222d4a011c37b229601642ab805b038e01745928423070a0e042ae802305da1eb434385e11b7220741928519050623d42128ac5167a2c1416d8ba491eb0e141bd82830aae071c59c8ac116060b6c5bf47ada29a3c5a343d10b223d0bb60118b2505da17842f6910b17190bb659284eb004600c421185610a9e07bc125849d1e2e442c5c68da31735008e2118085164a008c176914f17190bb68a58b250087017459d821103262d5a011d14b00ba008c21382ed064e08441b983811672063c02142ed86e60e040c9818f16a6010e7e382e08047452c02c805b00ba010c5928423229e2b245a08b0905da09740118fe316bd008e30182eb03f21eb47d981bb0046063c57242ed96122d041bd85570e4e0e042ae89870d5a1a1c14a860d069e0c945dd851916be13ec17688f4930f2c245a08ac906f6155c0e38bb504be06ec4c3514f884613ca8a5c0310846020289fcb8d223f2de42128b9e964b108c5928d7f227d2c965928fd70846447c5bc8f17229645362b0854f013e360424e514ba23e3f5c00ec723003a2efa88fcb25086e1c8c899910322961c54388911f0dde2e9c00e8be0a297155c2a787270ac20e1c2f686cf0e462ea400e8be2a2671c948a291331709451638a871116a61bbc5c051438c6e1a4c32b513f964a29a42f685570a9e1c9c2b083870d9e2a147eb8a750846322c276871115012c963118b24a22f1c5c5ad45b9a26e2a1218bc6c705e216e418b81f8964b3f5c5928a75084635fa7ebc5e11fad2c962198423173e44fc89b8bbb164a2c248a18ee516820bc48a3914500ca106c1f383850ac20dec2a79149222e1304262849f0a4600dc1258f9b16f60d528a4c6c1177d451e393860f0d5a1a128a2cac916820e141bd8bb50506097c4f05143a26e0dec1c091419e060c9289fc423164a2d7c1bd8381210e44f61078b40a10f3b948438782a2771aa45cd50e78042325a36dc7270e4a439a329c8330db6194a89cc7250a292d2e3778b49226e1c445a551378e4a44ca89ac427109544ce309850b0e0d44c63888006a25f10d45ba512d8e222e62895c71117a9441e39391068ddf1c9439186eea2531c943918b990e222e5c377c2d50ddd449e28787069faf1c9c3928fd6a24b00dc1258f8aa2471ae488b512181be06140b142598e4e15841c385570a9e2e143678b70803b1b0412c401b80360074546511f8e461c445b484ed216144763918258a23711d41f8511989da1bb288bc7270e46093477a5115885e10d45b85113970e10a4544511197521c545ad510f96da1c545f1510d8a1a309a885d10b085610c45b8510b9712109c5ba510996ae015c59b51078c1e1a3a882c5bb0e0d440e39387250bda171a880cb8d16f210a453a45cd8b9e17345c050b7991612dc20544b588de174c85b84b4a1f30e9487c4c1b80ba306a87fc5af179943f687e892f0ca2245a87ec64f0c9a246287dc3a3035d0006212846f0ba6103400083f0a07f1af43aa4f758b420f2c0e14d8f80b600bc81f4b319662083c1048c22856b0acc15a8d2480ff016403f4d818496331a061c24b018528f63018f74805700ac0f349bd88ea08bc4de49d793ae194451e490d921a129448b4781a1d21e0260ecd81183a30ec1048c2a9b03363c10a820f1b01363e6c7820b1ba5242625589089f57004c7d54ad987962b6287cc74f0e7915ee2bd85a91dc21fa27f2c29b1fc911b614e834b1cfd0d8636e85770996164c808881f1042203442a84db0e5e1cac1b0846d0a8d43de1d2874d020143d630484189fe315bc44a438b8716309619c8e9e8943197425046e78cd6))) (q (q (ReplayFast.packedGroup 6 0x13ac35584b117622aa45a2824b0f2e4494108893f0bd62b345b182d30d761c2203bc00905da01545548ecf0f2d006e00084b300120bb400d807700aa2ec447a8b410ba600147678b270f2e1fc45528ee70b9901de004801b05da28e4000801b11ea002417680550e461a645a28bd10422031c5b1401b80021aac00d86910002002417680050e4e12c45df840900ee44945498213042229443c38a9680ef0e141bd8abb151608441258abf127e2dec05c401b8d2200043558bbf0e4e000425884b3003636cc3f18f5100ed12c613a86110d1d01de0028725169e28f427c80770d8a443a03bcad30f0e1f9202bc2ed09d5006e0288804800300241768001003613ac5e1401b80ae000425980050ba611bc00d8a7d00420fc43f18f5100ee1af45eb407794fa2ed42fa821b0426425c5b38b470df62b6c5ea401b896611bc02b86910002002417680050ac2155c2a7855d00ee2ed400d8acf08131c2425887f280372ed4018837b0f0e006c02c8b670b76421410881ef03e22d1c143818921ad01de34880050e4e1c942f086d880af000400484b305da015c5da85e100aa2f0c23785d3000a1c8c3cb8aab004e17343f387ed0f0a1dfc2048a7d009601dc26b8ad10ef62d1c1078b670fd605dc57644d7811628e451d864d014510262f08797155615842ab854f0aba33541168409159e133604580a28813117454740578966000400482ed00aa2f0c23786991471006e3c385f716ce08445a34001801212cc176801b0002015c02a8bb10d2e28e400482ed0966101c00d8001000a015c02a8bb10d2e28dc22f854f08e22aa401b83ed849605940f58ea9017101563938723203d000600482ed09d61a4400482ed0966101c00d80050e461b0c02a85bb0f2e00045d88aa908e236cc51987e708be202401884ad03de169c044c28b0ead0006259800905da101c00285d308de28cc22f8031000207bc3f8822d1066406202ac6910bf612cc00482ed080e001439387250112174c23786371466117c2e385eb09ae00043f888331dce195c1f883ed045a00a43298aef155a3e8c0c79084800318dc2e985fb0002103420487e300aa166441c87610d061c0426683c30c59135e23785d30d421732258c80909610226259800905da101c0028bb107de17ac5e48089155211c46d98a330fc6117c7a88709164e2b342fb8b44811300241768005006e092c044871716c60f8c146408984ba02dc7c58089135a2b321f7c7270e4a171a00dc7270e4a17842e385e1000a1c9c39287230c16006c3398057168a2c9c3f88ee70f2e2aa4013847107de0fc426b85d70dda2f2202bc46f0d2a28e200dc5e1000a1c9c39286910db211bc238801b0192015a259c00905da1c9c39184b316f217843568b7d0ce61abc5c346ad89662de40048b750e4e1ab434886951efe2dfa356c4b316f217840048b7505da001439387250d5a1b6651c8a330c4a171a259c00916ea0bb400286d915821c243f9880909d62df434c9145170a19ec54d87970bd62e0438b8b5309662b6c5348213167119ee23984b089d71c9c39185e70cf512ce00284eb16fa1a645c383e30e1e169c25946d98aae1b645a9821b042229a459c805904e64214548868d01a91b663c38a6904262ce40318f1d0db11e1e018819310511c260288ea08db345145c246ad88e61e5c54d467b849a19ea0b2c24b02c9103e3938723081e19ca30ac10f01711736013911a881f1abc5d640578d5e2aba00dc7971551002600d800900ae04ac38b8b6c87e700144854271800a2be200dc78700362eec5bc800900ae0014392837b070209c42dd85e70e0e1c245d884f90a1e2c2418d83f315f229d21f9c3f3176a1ab447a43f3804201542eb80050bf618dc20787f10fee3b9c1f986d90fad09c63c3801b1776015c00487270e4a09c457e8b5f1682083c0528a7484e32d7c36a87270e4a0dcc1c082e103e200c42e38a750c2a44f2004c0570f0e006c002872506f61c8c1c0800916f22d7c5dc8bbb0bd6323457286ed0052135c1388bb10ba60fcc3f18f510b9a2d041078a3d14ea13e444c45cd8bd61c943938afc84e309c45df40098012173c2e585cd16fa09c45c3400980ae207464685eb0bea015c3c380050e4a1c8c55a8b6b16a62b7c01486ed09ae0fcc3f18f511606002489c8b0109f201542074b038bea101c002837b0702442459b840f042613e453288998e16226418d4ab5800a086c1088ab515f2298255ac5eb0e4e1c9455a8a8515fb18542e3481d96d2086c1088a81156a2d2202bc78700361bbc02b8bb917b62b6c5a48213103a2a0202bc78700ae212e5f1812b8d82447202bc01b000a015c4258afd02562b9257ecb0316f1212e56d884b0d822d3a095c6c102552b6e39286152125212e36081f50dde00142a7855d025613dc35d8a3d09f21f9422d81930a65015e00d80050e4a44740958b050bea2c94383870909f2143c185805716722b6c57e884b00aa3f32592d11d0c2a2d3c002801b223a04ac58280578dde447402b80051d421aee3f88ee70d752c165bc8ae51607212c3f18f51160618545938b4096071c94383870909f20c2c51e8b408257006c00287250d620b4c0c88d210b9216ec2f383550e0e0c2c27c812b0fca2de453a8bb11682008451e87f11dce092c1f88475154922067e181248f0f1e1c00d91491101) (ReplayFast.packedGroup 6 0x60028001089a0fca002c0011b02001409c8cc70e461eb48a6840b0a56149c02a87531759001600084a3000a11543d640058002006c002801d013e2e4200ec4a3000210ec3d6401b800a0004881809f14f2006c5b18497041e2ec43058b4480370014000809f09461eb4881803f010e2f242298bb100362f0c30691308037000404f80050bda1ac45748d81155205dc27140058036128c00091030bda001439387250f5a36048a6801d08ae18145288a7d08e61a5436c401d8002128c8a6840b0f5a149c00084a3229a360402b87230ea601ac00e401b8946000488187230036114c013861100ae453420585270ea61ebc5df406b8d322efa02bc0010036128c02b8527229a102a02bc00109464534000801b198e04e4205852b1b020156541828b04d1009e000801b08a6191c2518cc70e4636048a6840b0a4e009c00e80890d85009e34c8695176900763918753155e11cc51c401b89461eb4000c005003600740008fd7004e015430b806b0db617242f588510842142c02b91330d3211bc35090e680af2de45dc8bb51776008423783f10c6e17e43638f130fad015601380011fae007400d84a305da001402a8b79168200842e9846f07e21f8c1078b5f0dde2ee40408bb500fa17f402b40818e4e1c9430785c71d9e1aac5df407d95922d041c2837b02ca2ed202bcb790ba6015c5da86370ec21b1c89b8bba80af09ec883405580020074109821b16962cda013c0011fae006c25182ed0646000400e801b09460bb410d84eb16c61bbc12c40018036128c1768001004e13ac5c8402780022dc40138b8d0b9e006c251801d00de117c17680050e4e1c8c23790e7146a1f8c10d821316ae2cec37784b1172e2e4c31b85f11bcd009e00e800116e2008400d80050bc201545c885d308de0fc43f3883500ae08b403e8027172501f634a901880af00045b8801b00aa2e44237801d004200142e983f10fc61784393872519ea171c305830b16762e5c10782d516ad009e3938725004d01560008fd70036128c17680550d5e2e6a00ec01d00023f5c5368cd5045a2dc42f0801b09460bb4002872709d61e5c5c88a9f0ba611bc2e687e7106a015c34886950811015e393872520322e4c013c6050b8d007600d80010e4e00745b88a6d171a173c0188057172211bc34c83ed153e009c6d987e7106a1e14040807d03e207ac2dd822d014640640458b93158609ec34740818002015c5c8803100b209c4561407d8e4a0dcc391838100fa02040c9852b031e2bca1f6c0310036128c176854f07d909c600d800116e211bc00280271b66022c3f387851012028c138822d172607bc76786ab1735007600d84a305da007420784eb14f1015e00d84a300ad0c8e2758bb0803b0014191801c881f0014191c4491215007600e87270e4a29d453e860f0b8e17ac03bca810e2216e200ec01b000a007453a8a6900ee29446d987e7101209c634a867a80ef006c534846f0cfe128c176838506f61e5c89285bb0bd629545408077084201ac5308165850627a203bc50b0d0d007600e8165006207bc125800100ee00c40f7822d0b96017c00d846f228620dc7898db3192e00a4546844920810596018801b0d2a18dc0028b790ba611bc00e81ef0f2e08b42078aa4803b017c2dd83228037059400d8001003a09c45c6430b8bde18143038b93173218dc363876084e3000429b40c78e461b04063401d82ca3f5c00e801a82cb111400d830b0e4e09c40b28a7d0c1e1a143548a8884e300041388a6c8617111400d830b00022e4c89d911d17350c2e222801b08e21bbc8a38bd30616084c5a3430b9dca0c2c8954471888a006c8a3821b16cd111600d84cd096611c426b82130436111459b44d794ca1c5c38a8ab51501133625984cd226e212a266c6ef0c3604ac01144b388e2000453684b304262cec56d91288967086c5ab44718002059422d80310cfe00141c2837b18362c3459d8ac30506097c4f344458c2e01ac220841c88133dfc5c9425997921c4489b800682cb11146bf4077a28a096200dc00117123f5c5cf800900022e247eb8b9f0e4e15841c385570a9e17ac36786ef222100265d38711226e2ea2000c00905da12cc000801b173e01dc5d384eb081211c45508037127e07bc0b282d315c244d43f18f51000a449456285d1174a3b3c3558bac82cb00dc0f7893f06e60e045ad8d69043629c430a816488e3002417684b30002006c5cf8077174e13ac2048ba30bea00142388d2105a6445a238c5cf0b9a3c4c23a8ba70a9e1c8c2ae8ae109ee13644e78a3f0c921b5c3eb4409845a12cc004800100362e7c2e78005174610245d286370d26092c5508475081f2b9c2e6440980020024204824b154110260008009174608b4259801b173e173c0028727004e11d42e687e709621e1459e8213042229c45ad8787099a2b1203bc5cf000a1c9c2f584eb0f2e2e8c55084750b9a1f9c41a8409045a450c5d284b1167a084c1088076881317ac0f7893500622d6c10d8a7080ef29c479e8b5a8037002400082ed0bc2103c2f080010966002400287270e4a2e8c00d8ba50bf618dc2e386070c162ea459e807701862a8203bc5d30b9a1f8c7a887610df228f200dc0010012006c3528bac80371c9c7bf40018e4e000400d86050d4e1a1200dc0010966006c237847100ee002417680050e4e)) (q (ReplayFast.packedGroup 6 0x242610c820d185523d66c88c3d0416375244cc21f04cd21465988ddb1b2a082c620484b97e208bc63c45f18be22c8c6c282131b8514d629a88531d223faa41fc5730fbb367c7df475f865a166471846ad9eda159218ac3390fb90c3e18a830f0711013606e804d0ebd022604481c28b8b171433b45ed83121ab2090c83b024115d62f686b089bf15d407b84de9073002c20d48378ada1b7c424883c906b0ec48704833869a1c2a416c40108061226244847d09c2159240ec4ef15311b9e007800b02c51a9607581aa8a031664280432f87760cba122c001048915e62bc86a488df03dc237406b886201aa195c32b1fc9060601781808bfb0f1c2fe403f875600fa2ecc58b0dcd00ae2ec802a8257121c09548058cbe29fa3ffc00114b91fde0008b2a86c72d94563426386c6098a3f9c49b10591fc61d2903a8fdb2a5459447eb9ba2299a3f2c3a921b50a7e1bf829e8fc3093486e47d7866e35f2156c35d05590b3600082cc8f5f0c9c6bb47ad82222ada3c3c723205d1e1626a8d328eff13847b6476183160d5a398c20d14c11c5642a90608e2716543a441b78b1e06da387c4e109211c261b98e888e0b1c143848d0b08663412384c429085a341a382cbf517e610945fb470186d60c6a37cc90b09562482377d0fd117a231432588c6816b004400580b48db70f2c2d08b651eea20640cf8723074a1e443a783e52012175a36cc137065a1bfc1de8ea285c30a741a582e08a8311dc2a084dc8daf0f4467946c787a2095a362c6e11015151e6e38ee1202111ae23585468d570e8c2c18cd70d563a22361ce9516ca1c1235dc6e109bd1ab6597800f1e991aae7ba855d10311a262d087e084af16846798cd3038509161228257071101ee30386d10b8d01e603d8079002d17fe12883a5052d1576046803519a5136674a836b1f110b162c085a107623a2466b906b19e6070c0468cd2831b019420d418380722a6420285e90e8104ae31d809108cd036e2158db50e11010e2778532801313bc0c285fe800b00240c1818d1216036c002800903063c0c162812b00850b161bd838100ba3cec18140db800a060c781861b070a15841c0855d04e604ac26c805d1f3a4104485809701b60b1226cc0431215036e7e2803301b5114626583078ae62f1a181c307063e07fa0c6c0010606063458e43038002085c1088b18831b085c1068b368307060c0c642158bb61abc33a418d80022cac0048b5f031a085453a42ef807a13bc092418d810a062400480050256155c1bd81c3121606345bc8033161200045958b5f06e60e040c782dd15ca0acc5868ac9037626320c6cb0900022cac5af837306f60e041f382c501da063c5dd831f05ba2b9417782b311b5031e2468f8a80130014063800880ef00041098219163100264858183031a00040048b2b16823f8c1058a7480133f8c004830300ee10dc2188a6880ef44bc5384009808601dc21b800886071c9439185e9223106360c1890b031a3c0c162d10b227d0636781818d00661a220c6c043173e29d42168b8c8307368c002c183000a2efc26c86ab1511060e0028bbf031a11440008b330aae153c2ae85df1b720b143058b4f04162a247e281930606060a353c6070e0d13667f18450800b11440008b33043200120c6c001166606345df820d0d4d06360c68af5226e2f8c0008b3306e60dec2a783810aba18247de8be105ca0ae41628b8709ee136478886fd228227d2353cf03169d11465b680011666114410a8a88893b1c941bd8381063a0c6c303912688a312745b6800116660e142b083730a9e0e040c68b5104122bd416e8b4f05663e7402e8713155e11445e8825b093e26f45c3449d80022d4424e8b6d00022ccc3568f9d0e261a9a24ecb6d00022ccc24e86ad84122d3a24ecbad06f60e047ce849d177e10ac2188b9b170e3f14843449d955e2eb40008b33070a15841b9854f0e262f4412d849d045e11cc4e6418d80022ccc0c68b6d042a08245448b4f005e1a220c6c00116661c9c392818d151208641058bbf169e182c2e385df0d5713cc5c38bad0d5310cc485418d831a0212353cbd1175a000459983850ac20dcc2a7849d155e096c239822f13951a961ce809d107d1a861be836f05b908d60f282348d1f30d461c842b186d1a1e0078fb48d071b24801467b8df63aca32bc80f0ffd194e36e85731015192604c82348c5b12ac314c271131518562a785570b69184630f8e708c1f03f45d042c7878e0b1a2fec3491e4117e62ca898a8bef09c46bd42c786920b1a2f8cb23041608646f245d785fe0e222e9cd7b1e6e40422e8c34f20d91736725883c8b97193c52d45b9885610dc62145379d96401207ac573099603d45e344eb879e070a271c6fb0b323aca26bc5990dba0cc471844cd98a2317c2138c72896724342548908896310bc62244978cca401a238c34907c911be2ba84458dc23ada207c74d0cce3ba20dbc3b1036d0c8e1cf832288130cd40fb8dd887e71bec75e86cc87db0e5c7954323853a0d24170430b853a0d241e3831a85db14b448542d58e8e09c679b85a884b30d0c74f4165853618a2051c3cb197d027e1e890788113152474440818e521d4a03ec6fb000d01ae21a8b7280af0f440e140558b76170433b403f8dd611b2013c39b0c9a15b4398401d8bc61cd47cc401b8b0243e2002cfe31511) (ReplayFast.packedGroup 6 0x114c22c813a8ba31e6433942c980020b22258ce3700d612c470744d187720f0c4ef44cd946e133200ac01509a234ca0a5c14b0ba11b4e053870c8ccf017c36941518f1620d4333875a828f168c1e88e950386054456540a3828e028c3edc1cd11290bd619a82f48c5339fc44b45d38ed2223a051c0a31159051e05181470ba60a1485240818b4e02022e9c147050a174c1d681b31d161f6c0e98905120223f42548479120e1cb476b906301d6026431488dc8fb7174c1d681b31d16028c45588b3115e12a423c88b50e5a3b5c83180eb0132228c314c6e10ad2169c2ca875b2022401c41086472091174e14381468ba3050400b4479895215ac36e864b1ea6216442d885d101e200440185a90a7e14f423c902514a512fe45981d111050dd645081d110e5051e051814706a322b415bc1d110f9099643a81d11145051e0a38e8b0b4e13d456090d504ca3aa4087834f109e41142a58549014e005c292814b032a016402f85190dee0a2c12584bf0966174403886d5056e16a4411876b06a10ade2cb82b686a31c7410b871884cb2344745814706a2103c27a85d3014609942cb90d506ea18a449343759d16051c1a8840f06ea174e29284b286eb051c1a8840f014609942cb9011103e3a4474c892086a3028c0a382650b2e13d4745837506a2234c46788d91192235c254854686a30dd4051814704ca3a2c27a90d506a224a44718927107a4134429435186ea028c0a382650b2e0d421dac4a912410d4627a8e8b075a169c3a98c0315da3a0446f88e709520d421bac28b028d0d462e988da84cb3a2c27a90d511562284132840f116616543ed426589ea0a2c45788a1114622cc56388b482af0cf430f8d34828f028c47f811f83a622b2051c19f0b46420413283ad1d16028c1e882211d2a070c0658a6d02ae02ac5b081af13d200ec2a7825b07120a1c6958cd0814709940a385a314d20f2c0e1815101461dd42d3811f06ea0d4208fc3cb16ca0eb40698afb001a047c87d43758b460f2c0e1815116ca067c5b08f8315f63b6c87d854f20350d467608afe828f051c47f82eb83b621f20a3d07906ea0994566907b028e29f41d690810b460bac1a8828120c63aa408790450a96029c00b80650a3236dc12582e485d741e41ba907b028e09941d68a8f052a41ec840905704ca169c83c83b5028e29f42d182eb0eae3b5c1258f910d7a016460a42eb9d16435457786f11eca382c6b98deb05d623ac46d831511f52a3e087819505ba14945474aef833e163c76b90070f1604ac3368daa95db165486a88cb11f223bc3edc5f9095209c2132c26507a241e42d3828504d10cbe37e8f8d1af5099684082650dd241ec05f88ff03b2222c44783430dfa35ec19788650fb61f2c7aa835d05e909968408775014602fc1458aed03ae21dc439826511052bb6445888f113609960fb868104ca17e2574c1491fda4264152870709aa41fc57488348b8b1d3414842cb9566023c1c482cb19a220d42df85c495d304ac2d24ae78026002c0924ae582da340a440c02f110108ae00a80e104551c863708720858b0f44162470d8156005a2fbc5950bed1b4614786d10e192b861e88221075a2b340448a5d1596050c5c78e94811304fc081808895bf0f8c6e64adb965a2192569c4bb162d2b461b58afa959f0fdc09d4acd875a422a418cfa510612b2653f8edc958f17e47658dc694c3029c5304ac58c3e0cf43904a4184362902561c23d04920e22560c10d015643ea55fc08518292aee3928f2494a3160c5284ab7817e04a47be42fd85fa057a30ec61d0e3d2ad665b8f3910c12abe1f384da955b0ea45454aab95963b22554cedd0fea042c054815514b92a9619f8836954309cc1904a9f853a3e0218ac6df06292a6e14e82029533415c0ff80671a512a5e04e8cba9527187c160833d209d2a461f18d44951b0f4436b81c3027e2b2a545c58319ae3a2401a8a83879e28cc0468cf294db1cb42ae8ed6881f163c20746db9b4e3b2c6bd460f8b420f2c1d2874f0c1e1b6a320c57f09761902533c74f179d253e2f483fc8d3f0f2c2d18a670145071e2d18157038d17762ee862a836f0ec44a7869f14da06da540c14b1dae29fe05480ad002d17762ee85db106929f60d9836b20f129c60488156935b087c4d6494f807a253c7ae883494db2a6441a4a698b46028c1e58ed70e5a299e2ae81c2850313440a881090501141e283850d0385299642d900494c3050c4de4a5d87a22b2c0df46578df6195a361cefb192510161d183cb0d85060e1d8858f030606dc01e83d7080a179441a49bd879626f469b42f983ee0be232bc33f0e3915e630e871889bb1b742bc447788ee195c26e46eb8dd6061a52ac0390d15100620c841b0b76002c2004a51875a1e7c0538e8901561b1a51dc6e31ebd1ce61fe8dd10bd21ce241cc83907fd1f563ea8a3a947f16842c185b4947b1d3c1d283cb1eea0f940c585210db528ee4318f28859b0e7c7b9424384860b3251cce0518e6083c6f24a37946e38bc2148e48946f10d42178e18946b19742e34a338b4205540e149f5891637423b4c56d1b5235ea2c4c3b10ed1025e1138096823f005c08f8125014e16224f4c3ad1f11279e1ba8ec6939b178c31d85c693973d0c39e49bd8a92070a437c1bb10dd26b61e18e9c921b154c27b49099b7624246f0820b18d9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29a4298487b912a0c5c47f89fd21ee25ba34fc3371fa50c5e18b8947062e25b42ca869f120e29dc84089011b9223aa34fc9fd0b1a0f0c48e890714ee297c48080eb0ca50c5e1cf8975062e101434f8932862f24744998a7712a60f0c43f888510f60d7c1b0887105160c5a4a9ca77123a0f0c2c68a5f01d6254c3298958955f1a7c2024975873e27f444a8a770b1a34dc34f80eb123a0f0c491865312351a7e2c68d370d3e3e224b7ce8b05211e3e0eb887c8d371654340864f0d3506ce47081b305d6418c3c748f393fa21f2409c56f12e906ce3c783a911e6028c48e82eb03661c741a589230722204a479c3a921420bac24d904503663aa42a4868d124623cc83d8813123923ce7558f8a902714d474f833111e51f3e38186a3102e25ba38ec10f208a297c05580a70a92050c0e08fc903290ace24d8eb9208906ae1c981ab056608e227fc6df0e3a2114423881310aa13fa3a2c6d90f9e405a24fc93f093d084e3a28c211b7e084c6c147d586da3c3a3bbc36d01d11dce007800b02cd1dc661d817719fd1d163a2820d043230ba3a2cde3041631ba10dc7450ee2084410d8c2a8ee337841078c6c8e8b380461d82131ba51c0606f8f6e8c1b18342e344618ee21c82150c59909963ca43ea886308c2203455782a083ef219c3df88650f960ef40fb44cf86da1c02083c2a3020e133a303c349053a433c315909d0c0e17f2130c3c504c1098e74887bd0efa098c3a2435d86ba1dca24fc77706d2127a408c46f10222cca5a2c6fb1b3a2cd259ec50f03292cee87681aa84070f3c1014b398ed6188c39046618cc21bca59bc34b022509661c782588f9b0ee483a47358e6a33ba17cc6ff066a04dc35a87cd05f12cce1ca8fdc956f41fc7934113853a3d1a082c1050226005a51bc58f1d5240048038ccb0f15255640c87230512160451b49438b321bec75a8edf1b4d20ae36f83970fb914de37d8e68899b16043a785b487ab0f0c1afc5371e510d0e266890a85ef0d0c1ea4267866220ac43587df10ce1efc43287cb0dfa3d541af835d04ce2adc17b45799f7e1bec432876b0af10bd636e8eb684c315c436241f7866a07dc17c82f50376098249ec9430e0625521b7c6fb1279089e1b7822715651f5626587d4966315c42224b2d853a0b92595c35916020d5a37ac33d0de92ca64a18331128d2c8e04c8cf0963b1bfc41b4b09813208d632680271f4a08d2131c6f704c52b6640f86f71d4d27f61328910919321a440189f90b511d0e37d874288e30e7c238484b9096308a40dc8531ed221623ddc349062104c6098812f11490ed611e86a086cf373c1098dfa865f089c580426583b6099215dc36705750ab61569036857b3e4c7f0812484cb099447f41518daa0542132cb19065e163c391856b080a24741d1819d0b2a232476b85891566023c4fe8265079634a44fc8a95061e0ed42d48283103e19fc40d4265880a24740e889fd1dae163c1d18ab3011e0264391819d1166227c254864f057a21a43dd86a3114a0b34584826493fb1cb420285a70e9a235e797878a9193101448e840f13f20a141dac5950ad60dd62d4881f1d222322197c37511ae16541da832e91af0a24202891d1192218c42a8b2291932cd44684375880a24741ba85950ad60a2c46483b50b520a1453b83a3033a207c4108e91101a1a8c39f8349053a2bfc4fe83db01d60b7c36a8eb711a617e449348c9851616542b583b50b520a1440f8e91119223642fc892e9193208442a881f1d222b6446b8fe911911cfe50d85f911950dd60e88595116a2c74853889f10a61cfc74884a911660a2459a8374963b15ac0e88595163a16a4254828b11652c9e37d8836964b03ac09489bc9647248c80288be963b207c7488b35050a228258cc1d7112920d631e8834949f293c4124b0987263a347944aa58df62a92582c39b0db51016202887c84d30a24134440583b6028c1a885a303ae420447f889514d21012261c4c31cc124de49b81d111592c0e875890696030f347b94afd910e027444f433b86761bd2527c76d0d391f6623c88c0857b15ac40187d9057928be3968723074606741e382cd145e2742202c4051246246c4788aed149d1d0e2ca82710e852bee252890a921f12944874a81843e35e2441c3c321350cbe45f873f12450c5e254888285b30efc197405380a60c5a164c2d9059105060a08a80859b0f1c1664a33879e28ca300c059105d0c5e3008316917b0cdc80b47f3833a1fca112c0a31179088e111822508cd2be64a381d113392bbe490868111a12bb64888651117d2b961e3847095b317e44904ac798d635840b68d1695832b946a34abb87ee117a547c7111ccd29f61e38aba94df0d341904a6d8dc226d251cd0a3058d1ea62a48fd08c6716fc31944118f521042427ca39109e31041098dda948301c4520821704123772520cdfb041a373a51bceab0796168c0cf81c315b2025428443df8b760f7a517c1a11e1527f65e081ae87b700041d0823d07b507a61d381e88a97152c53748ed91da129447747eb87fa17a43f549758ad225d2471c0331b6103c672d86931cc103be077889710fe03c447149f9924212a448849e9875a3a2241acc9d1069277e0ad8153002d241651789fd0dba27e2439c901120e371c46e466f8da627a2192c29d0649197e337865f0b8d213e5208a388e1b) (ReplayFast.packedGroup 6 0x40241c4829105461be40a2834d074a032c139900d00f20c8403d8c1485671dd448e8593007e16a44108825101a1db415983a5028a0d3483e8775123a3e0413982a506421c1c83f87410c8e11bc34e88e685ef225407d8264856711bc0bd40fb8eea03ec48e426583b223fa112c9650ba62272102c7691139076e1969016838f0cb458e419b8dc20cb45a2410585360cb440840c191062d3201fc03f0ade15a42b58105033603040e38a7710fe074445741c7807e15bc2b4856b020a066c06081ec833727f44988a7712a1030601f80c114ee3fc2060c105007e3fc415581f7038e0302082c03f0ace3aa47f8403f807e041447986e914ee0aac0fb90a50fe615140e3823b0b22004c0669077123a2974094819b128e23ac6c389008337076c112887e820b041475485490556066c0bd83d101fa04148318a770556066c0bd849b208a3aa42a483d11d2a3e2c01b8fc1007e1a342d387571f460acc858820510a1066e13288ac820b0aac01f907302f6041401f82ab20e605ec1e89079123a00fc0cd83bf0d4621ac3ef82f6865f070c1f5847a85ef23fc0ec8889071a0bda0cdc8eb03b2223a082c34b153d020656d86a2807f0414040803f14ee0e7c55780c0820b00fc58c887c810300fc1328936807f0e7c155834f007e04140bd8ba10512020208bc8bf1242247401388531d22044e35188f0820b041453b803f04ca044c3be410584ca00fc394834f073e0aac2d387cf11a2066c0828887166a218c42a86a51b4a1b5423688ae820b0aac0cd84f911a2227c1cd870b114a1b6c37f8409115e045c841403f869e0aac2d3803f20c604140bd8c3115fd041601f826520c622d201fc34f055600fc1e5817b20f2247454f828901f7248437d861f065e23c201fc8bf073e099415588b5007e0a243a690f70336300c05c84f90e16221c45586fb152d00fe13288b301f622bc01f847081f70a44391834f04ca22cc07d891d099616541cf8d3d0e1a11c4455829d0dca041439a8f1b032a31dc34d81290d0a17f456c85a881f7099415584f901f611c41a7839f0dca04140a68b3d13e511c630f88a50dfa0cbe6bd833520dd0ade42490f084cb11c453b81b9065e2a6c15b81d303a218a449c8945129a2524202839b04ca1f6636e87dc8c5311c419782b714ee074c483890111760e6c36d8b3711d511c65a1832f856e18a453b81d10556169c3ec81f7065e2214438887f160a21da197c3c9065e11c23ecc2ab0b4e1f3c0cd88d10782126c53b81130ece1e8c48d4113869e044a3b3c8b911f60d7c4774629837207b41cf82b7039a0aac2d3834f0f9e23440cd83c1033222744448f290736087c43187670fba0a6436a86dd0c511f3e1a7839f05120cbc69e47a3826e1f3a15bc2b720c61f6a386c64f0952293c2d446e5869e0e7c14e81051ead1a963f490f112b50cbe6188756820b0a745d7832f02091a6e1d58723053a07f413a8f0904d62c6c372432f83460cba167d0cb0f520b3a298c4ed0a6114de38585368d0b128c56786f88cfb3a1c34245cb9ec642422a2c58d0cfa1f922a1c70d0c6114c666384ef05c511ee0df81c31f362c5a1f5cb1700721ea2140c6011ee105d60ba887a8473019c10241c787a20a0411d8acb1d92071a0fbc19b02f607da112c7cf10ed07de27c85a703da29dc29841e387f213da0eec39f15c906be4d9802712fd066e48e80fb835e23440bd8225047203ec0e68895033611a4202810f208a02641cf8469080a0d3c05183c10332248c3ec88be833707342348405073e418c3a68c0303ee223a07dc469080a0d3c2b5839f11a205ec05185cb01f622d41e18887032e0e7444f90a7043e0274352885c81f705ec051897d11a205ec23484050b960f0c8228099021e13d40d2834f02d215ac1cf83d3043e26bc802865103c6216442d88af03ba15142a1819b101e200436e87a308f6294c78c83eb01f5172e0518469080a0d3c1cf90630e9a02e46018887113e229404e8335194507de6bd86fd03ed08e62e581cd078206642348405069e0e7c051869b20c613d40879045013208e449787d9118908e605183c1039a08e434dc89b0d3622223ecc21f03c508e6051892304721f62352c76f0d4a078a2e5c0a3116612a42ca85cb113d078e802839b0ca2078a112c1af1062252c0e6899911260d3c1cf906309ea043c4898919044a0e6c36d88ef053a053451c499989361f6a4a5c2b7106305ec456477d92fa266458289aa8473087c418802683c7214c42d877d0f720a640f18238835f06bc48e426584ca252a0d7c1af03a623fa0d7cb4b166623440bd81af14ee41ca0d7c1d916922b044d4895d080a22ac05183a9021e06bc04c88af215a227a5a4c9af15832d245604b4b82f626725a4d06308092d1e10f900a968707340e9896c966705ec54d4ac183b225724afc56d0ade257a54dd0a5093641ca35ac865102a1ad2534c56d004e12ac72549ad9d52153c087819d069e0e7c1e3829d15860c424b1c8a1039a258a4bac2711f7d0c0e181830a92b309c4351417b82f623420d9c681135905ee0d988e082eb2b040bd817519d9254e755807e90eb2d0c69441d790ea075c446487b982631040b78c00862f0cd47ac41b3862e06cc47f83cb0eea24741a78a9b0e162a6437d840911e10b5637d82d4862f1e3c0d9887b11fe0c5c43685a714ee)) (q (ReplayFast.packedGroup 6 0x35cc1f28e0b03760f24196808882830e8c45182b9116a22cc29e8479060e22ac0758c98822f06ac167801d007e1cb476b80eb0132045c0a090f70366237a0a0c72d01d63b5c04c81170ad20b540a0872d041f03ac0d9414191ce237c25585970b52207c748872d02063b5c53f8fbf041e1b342fb891d11a21bdc46d814103f629ba16ac1b311450b3e00e88950583073445642bb9932245a15cc8b314d222d2159c8e914d2239a157c8b5039a2272132c8b3039a226a118c8a3039a2232107c5950c5a242a102c4cb0269050e36e84cb178a11aa09ad00510a6326c0a140f98996164c37083c51f7e1bec405886310ca21a407c880d102a200c26d906709fa404409a85b683e70cf40f2861f1b2633d470141e3865a05920dfc6e10ad6418440d8546835706ac47f41b38dc20cf43118461058106be370832d0e8903ee10f80fa8357074c00e88ac832b0aec11841439476401208bc56b094a0fa408a88210b5214fc29e8476822b1ff44068540822713542d2410783ca2652013c03f004e1cbc0d786e3132503ee14d832905e5030600e803f1319018e4878918803b018c00e851f1239007600e80632002030408b84f520d2044429580fb028a41f47e08195064e2c9c49140fba18e0abc07d83b9038e1d9a07dc8fd16062d6447540c180c6007427a813f0519007600e810700c624442958afa803b007406080fb0ade045408985930b9a17dc46388b90e9a0aca060c107017200742c9806301f615bc08a81130182173449140c1832e161c144874d074a3ba460186b901820274656411584ca03ee083801d0b26018c07d8113022a25cc0a1411589f2161c3a683a51dd2300c35c853681f703ec44840c191de03044674113851205ea083c01d007e041c45b8889022643dc46386fb067a20da089c1d91175041e7f880630b0a007408983cb21ee045425188951246045c37d81c7107a20dc429885b10ba3a443dc876f1e522cd41b288f1028a1a34083832f0aaa191c0d5809909320fe452e88d0822b00fc031801d1fe2044c87b8593036604542e690f70b2616a440f8e91166a0a2446c41158b0a164c0bd85f711d2236c2bd81450d1a1b540838a5d0aa604540f141b39fe2164c44681438b9a2272089c8ff007e07641c5888c81f73fc42c983b905a9007607d806309ea169c8008759003a248403190010dde19e42d389110952130a07dcff1124222fc00e89110b261c3200ec063003a13d409f8292811322e447c81b3119500760a18063007e169c0448291069a3e0400e836d1a7900763468553028a041c83e858514ba03ec08a83f90226007427b4089811223c20a1c26502860a4404480630b0a169c4b581450d1a41f41a681070aaa03340658a5d1df20fe40ca852b0f020bea0a1c03f05ee2232044c08900c614ac2b785930df22562089c3f920621ea2044c03f011208144464089807e022436a875f1119022627c82e90e16018c01f85a7022605ec04482f707960e94694870315ae050c2ec8f9b03e606fc2c2852b09de0bea0dfc5a70a56131437c8d1500e20ae473241438b0a003408a83f9121a2a72089c5850b4e0f4404481c3037e154c06680cb1df214ac27b83f91596134c1b6873d0eb62c341f18194811304a4446832d05360b6203dcb350e2a218a031c91b00f6018c044817b0226050c48e9081041d0abe48c88fb121e17da107c59512461da42a3852511d9050e265817b0b2a248c33d839712860c1c59288fe822701ec031858920f6247483e872d01d602240bd8569088a044a044c063013e24740448595022e19ec47f82cf051227e2044c07b0e5a41ac0c2808880c701ec157907b027e3f3c2c6907906d63e2453f805900c63a243ba814302f600fc2d386f10eae1b846f58c7d0322083c70542af828601ec09f817b0b1a15a448e84cb055e34dc075830708da27ba157c471007e1bc42d38757120a278c2688bdd07862cd45a282af138640dc43142cf8b2a0faa0a1c07b08f624743ba88ff00f611ec48e872d02063b5c53f907b00ca42043ba85a320a202a40a180eb076204fc0bd85950ad200fc26485a909460a4c3328c811f9614947ef82ce899315a440f88211d2220347f386f70a32132435d44d18ad21b8440583c313c511ee39680eb027e05ec2b4846d11a11116222886288df16542b4846e88e3165433d413fa0a2022409f8aab028502261e88a5d0386040c04485530eed11be23785a8888b2034222446fa05611120edc6e103b50ace1d28c0281f70d34550407b923622541328775123a132c03d817b01ee0c1c07d846f124503ee1328775123a05ec08288f080f7225403d897104ca1dd448e859301f60acc14489f907d6045a07dc89504ca0a2407d42b38d1a0a242a489f9056511be1d285c5180511b61e186c485ef0e2c4b6407b902601ea08bc03f11c101ee48d807b112a045c17b8775123a0a240bd84cb01ee0c1c49142f783b2065c01f8873117623744e4890710a603dc18384cb123a420404f88eb09a22a04466411783b243dc47f407b9236225403d803f03b223fc17b84a30eea247426583cb1246045c0a2832f0c8e42cc42c880f11c21b8c26f42f78eea247401f85930b52208442a82f707d7151c49142f791d2239c75888b680f722540cf803f0e46162c13283cb074a0bdc83e81450566128c197865d0cd6) (ReplayFast.packedGroup 6 0x229c13088fc807f289c00ec01d05d600fa03dc1511689007601f81d9112a022401f801d014624740e98efd15c222bc03d8535116901ee00e808915c201ea044c08902f600fc00e80a307162472044c11f007d01ee01f81d3003a0f4c2d390a91dfa22bc051891d0b26418c33d82d4807f01ec3c7803e80f701ec00e828b11fd01ee00e80f501f2007403d83a102f6028c48e80890e52169c3a98c030456071a03dc01d0146247404480f902f601ec46640f9803a00fc0d285a72152052401f81a504ca00fc04481cd0bf2218c42a801d014624742c9856f1b4a22bc316852b1215022601f878f007e007404480f5003a028c48e81cd0ade06940cb85a702f6234485482af04620f0c14582650d021d0c25184a91156061c33886eb0daa0a844574089803a022407ac28511fd022601f801d11fe0a2c1608923003a028c48e88d10306218c3ce80890b2615bc0c386710daa03d407c8e8111f103e6468818310ca1dac56240f587420e54155814520fa0d341018eab06fa28547c7825b00b2026459d4089803a028c48e856f15de27e43a1403f811203e407a88ff026a041c0eb8285007d041e0f682ab020e24ca09ac9330282075c0f681078e520894840820e81eb03e4044810711fe0a240e8887d026a3a2c01f88e1026a3b7404c8e8b029a247407a832b04e208d449382f7143509c646082f71171074625f887d026a07447458edd113e00fc04c82351145041e07c8089020e21f41a8814d02f6083e552891c83070f0c5778712820f041c0bd80f90112251c0c18aa50111060e48e90810ed223aa083caf901f3225447f8089003a028c48e8efd159a041c07c817b030603ac228891a8307298487d410791fe0bcc00e88ff0112083c145801d1d163bf4051891d0b26060c48b88ab020e244c3d1886311de21544d68dc711bd060e00e8efd014624742c9856d0952249c45984cb03321e8c0c182b2841f007447f828b003a3a2c04480a3123a164c2b6820f122e09c4083420f803a3bf404480a3123a164c468820f124e192c52d420f8112007405183611239060e6e386e3103505261428962811302240a4889d011205240c190f7026a083c4364183811222440a4c9230b4e1cb447f840f21ee1d3400e82b911ad042e32b8845108e3a443e18ff70e8d03e6570801c8113225449188ff0292053448e80f9021600fc04488f106562382044c08910f9042e044818281f302248358ed701f221f409a80a905ee0554517826d1a5103e60448183007e053448e83b11dae03e408588f314fe41dc05f88d107862bbc59a88670f7e0a947d088c4854b226445f41839d1623ca0a4c08906a103e61e383b10e5a3b5c39189d1145e20d407c40898b2a007416784f50146435448e808915c227e41ba4089803a0b3c27a8089050a0074051891d21aa165446486a30e7d022600e84f50146247476b872d02061b4c167818321aa418c0758723033a169c1e38285069a05241d78fdb20fe0a942ee8707064222a402e852f08be128c04488af08de228a17bc3a315510bd60ce810f06960c440008b0085e70a1400e414d8eea053216cc12f10f90b560e988a2859f3a2c00e42bb81c6049215cc405014600720e3c92f038e23e2159ca1b135a239a115d0610dbe055a107c28b0039045e08b89e6840b016c0af41f799be085c66d41bf927e34840d840fb872603ea0ddc36d21dd0206381808083670e7c30341ab8ae60bd208bd139022d06461dd8b46829b0e8c557414b8b32419a0a1c0011585050615581f6826b05a44fe411786fa1b4200ac1a1002903e60d0822a81831c944e54027889a20b200ec0c1003a009c0e6897c818303040e680278356009c27a889481ef3d6c37e906e8183009c295801d134a00fc00e81ab004e13d445180c112be22d436f883d10b21dac07b40c1818206ac01384f5003a00fc1d2874d21ee1cec05c8c1703ca327a060c0270356030427a801d04ca08cc15783a5007e161c80680f90a5618c207cc61f03ca41746e14027804e22fa07bc33d215d02262cb8974804f009c48d406383ca2822013c0630a4a06ac07b8089123a164c01f86f1004e1a442b4801d022e04d42a381410332081407c414188a203ac69b858d1b8e216440788530b26151c37184cb0ad222ac32881bf02861adc5ee41358736228c7b287dc822f0e8c37888b511d23d940d788fb03ca0cf41a6905f1b2503de044891d0ad2007401f8231055e114407b882b110d009e09a8063007e06ac16780270332165c29283a3123a050408b845101d62c2487d41418ad2239c667847910b2237c407858d1d2e0bd209ac0891245045e2b484cb08a2151c07581350575041e4c588ce804f15a400e803f020e0e6c36e802710b2216c3e287b9131a22cc3269052820f022401f86f103560b3c00e89b9132a1b844ca83a320be041c56f81f28113018c00e803f059e22b447086e10e5a03ac2b483c51016149448e4063921606ac167801d007e045c04488ad11c23d941c98597033215a40a0814b00c6129483087dd0db60f14429891d11da3a440a6834d078e1b3414486f7119e2c2c18f414b8ad216a4411833d167105061d1858d041e3a22044c03f022e06ac167801d0282165c159803f1eca165c37881ab0b4e1d4c2978089098e12cc73340898746300c2c690511dba02a4744814b0322))) (q (q (ReplayFast.packedGroup 6 0x2da07ac48d196d030601f85231239028e01f891d00f7148c083403f807e01ec05182890792416483190650ea5028e01f90650146053407a8b37018103d6051803f20ca0ea403d822105ea0534060c01d120604440b340a3a0c600fa044c8e911460f1432989fe807f00fc47040638b422a3201fc08909ea01ec01f80c11b1203ac14486ab00c6028c1cb86df08a203e41968f1501ea14e47cf89b281f3286c1198285138103d614d832d0f821b62051c0a3137226d44cd85990dc2187c19e871a81473efc43287cb0ed61b6450d8a1d0c3e0cf4390406389ea03043788d8901d60a243558285069a018c05186df08a226cc0f9897e814726e44da80a3130503066c48103021a0f243a7801b104e408a031cd89020603ac67884f50512416c142834d00c60e5c36f84511f7e218c3e188551e8203d45648baf05320cf415f406381323efc43187b50f8603044ec839300c60cf40ca40c1878a1bec2cd86e1067a40b2044c38b00f600fc04480c101f203ec294899f14222b8409f83bf033103e67df88650f961b6450740c1807e0224087807a81130e2c01f8dbd133a022401f8529105615cc512408980f600fc04483cd1452160c0ce83b12002397c07c874b044e03043c58661200d022637d803f09f2022438581130e521d5436f8e850a521bc2089c38b01121bec01f807b14520b148008113133e055c4cb411383c640045088a1b0dc215e42968a0c821f23ac483832d058a059445340fb872e369c42c876b03b6283a044c38b007e03ec04487290de21d5448283971b7a160c08781131346267c4bd86fb08a215cc6d3864d056e03ac42d82b510c21ee43244113822604d451641138af20bb2087c397075a3a2c74480eb08a2267c08f8a2281f73bf414b4089871602248008a2881130a5c01f8dbd0b060eb47458e8901d6022201fc0fb007e01ec1448149007e13d403d83a30282417c0878151003a1ca452486f1022505260a0810f00f600fc1e484f50292054609f815082af0cb437085991c0d054600e88f7124a06bc4584149803a052451b892c8293261c3a981490e59050603d8285007d043e03d803f021e1ca41d18c311805044e00e81130e5214ec33c81e51b89044e00e839713b627540ab8da6821f007401f807b05120d3414284f5021e1cb40758113208e26dc4c080a31361044e01f872d02063b5c1a6858f0746300c03d8289130e13d427c819d0372044c5748ac8822700fc27a807b07460a1460181b91dae1cb4081858f0512261c27c819d044e2acc53e80910225043e00e89dd149a292437881f281471b84549403f871600fa03dc07b20ca028c470407b91a2028c0bd819b00f61ca408783cb0282126c8228ea920b20d3c2a487530e3a30a435e90571f82449460a4141803a13d40cd872913ee292419a8b44821f028c0bd819b00f6043c01f8391051a1c740a883270f99043e00e89f7142627ec1c887cc80f70074051817b033613e409b870b00f603ec0879063069e26f45108ffb081101ee051817b033601ec831814c80f700740a089f71416284c3e6838d00f626fa0cdc01d0d1a15247548a0082f7007405181a502f613d449281a5003a22c447b86b51eb505ee0cd817b022200fa0d2c01d0146066c39481a5074613d4601875305162cdc4c88a07149226fc2b9839b0fb90696051819b01f60ea408782e102ce1b541e18573007e0aa458f419b803a03ec831892c82f703ec0b3c01d14ee24920a0c01d1462418c4fd4111803a135c47b40fb803a2392051c0a302ce050207ac9d70c9a192c4e740a3814603d435580fb02f604445124199938a0d7c51140fb814603d40a080fb02f5060e7be81c306d62ac20bdc5830b4221845688e8882cf0e5c61240f5803a03d446a4151803a286207ac38b003a050407a872901460aac27c803f074613d43788a4902a21c2c09b8e8505160f8c54c905f1c1237a41048dca82a30e8c155814520fa300c346828b0d7a152482f8edb10ea24ec10940f5828205441db80f482a300740a08729014613e43a9892b12062bfc34086fb10663a6a0a6c01d148d052676b83b10b1e06741654141803a028c0a088d911aa400435588d309c623320a0c38b0146041c3558dbd11d6241c800819b1201041e00e891e81470e2c05140f5803a24ac19c87f9062a0fb44618577124a1eb448a40a3828213d405180f51355028e0a084f50292028a07ac0a30282041c07a4149826a246a0a0c99d01ea14a451280a3026b15cc41540f581ea0074458801d09ea0aac051872914920e5c09a4137803a287a09ac01d107e249207ac01d13ca26841e0819901460e5c36f8f290fba218c2b98a2b20d23bf404c89c701ea2d1208fc5770fb9041e6c480fb81d61142051c38b11fe028c49183a3055613e487b8ed70e5a41ac3a6840f013203ac0819007180607ac7d1864702ce03ec08389850fa625e2083c4f90e1626ec4f081370e06079469c40fb8e5a1d3476b900721ee103c32380eb013213d407d897d0726087c11b87b7101e269c59889aa81f70e8c3a68c03081e22fc07d88f0814725bc47f84f5014636240758107023e27c44c4826113d5047e47f80a3020e13d452186e1067a2d12083c74f128228da051c01d11fe24b427a872d01d6007449288d50146245207cc74b092d03d63da82ac814715c423640899202) (ReplayFast.packedGroup 6 0xa2c45f806d020e14b443e80930b3e24742d08289017a04bc29383c512460e6c1af8943122502f645088b507aa22aa036c1070a5a024c2cf891d0b420a2429388ad10fa07240838791112a33c4036863d145e23c2049c367020e1d44293852d097a0a2c14485211f52041c2da85830aa2185443e8093017a072444a40bd935622d4455888703ae227a049c107079620647ba8a9d16ca1cdc75580bd01262a540ee8f6501de1bc45fe817d055e0f742eb4367820e1d4425e885685fb1a1c87482fc86cb331c79880c90f8d04561508114835703cc0d5436385421c7a1b0c39920a90d761ce839b12c10cfe364860c822b0c7c19f81150ff50d6e30f892080f3068c0d0807886a31e1c14b40538c6e014a0dec1bd115d05ee211817a8697108c1f84341884610320abc42302ad0cfe21c890a867b1884485407380e6242a19dc43112150ce6217890a866b10b448543338856242a176c42912150ba6213890a856f109448542b5886e242a150c6231215045e1bf811685330d241764271856e0ad20aac64702a901162168044823710b4150411182360442113c221044d05fe229817e81b7008406d426382d20cea11ac16904e106160c282348413299c08341018202041a0d7c373035d07d61e182628397160c430802f107506f644b81cb120105fe43e85291e6504b60d3886c811f30b41048c1e81030ba4385819b02d20584096902705d21c2c0cd816902c204b437e8337152101b643e812f0e06066c27c82e902c21c2c58883bd1b1203ac2c183a319e206743518d7510ca21a43a787510f361f2c40a876b0f4224840de80bf066e18743eb8501117a05fc0408d4512160a64203806f03ea0f64293838900da3d9404787e4822b15c408a432f8ca606ac36e857306b6203c77f43158f122232138c19d033e09c2153c05b165e34bc0af42698c6201aa112c4a712150736485822510861c12066c6fb1239018e03180cb8b42041a031c1cd00c6121c24a8669019a242c1e881070a5a3a540e1836301fa15743844063851209a403181070b42032c1e881c3050e03f2065c1070b4209a4065901500c6033448586890fe61084224844706a616ec3cb8c1484d3033448580e78a42041a065c1cd019a242c1e8826900c6041c2d0857f19e6149c7d4870b0386032c56586010aba039c14380b281cf0f440e180e7019a242c25c819f0fe63a243788373054e0d8c248846300d6189431385c680c709a4031810684d30734066890b09720f4405680af065e1b9c118c52d020d0736066890b07a241e40a380ad0a4209a207eca950dce02ca066c0fd019a0f4428340fd851203f41ab8327084602140e681378976041a066c28901fa0d5c193870b019a12ec3608136819b0a2407e8423010a0cac066841b064e0d5c0e6c2310d7a31040e68dfe81fb0cac1398287019a108c1e881070b4241e42bf84bb0836070c2da80fd0bda1af40358cc7182908c63478231062a37d2195c3d1065333cc0834327868e2ca2080c3ab0e96040203ac075121501ae22f806b12150c7e1f4890a862b10dc2168df682170cfc37d859902150bd61df82f4860f000401b824b0166068c04782cc86071d4408342fb9e123b1217bc29514a20a5a17ac3370dfa1a7c81688470a72314a159c4190b86170415942f395fa22aa112c22505e6341c21b8d0885e710d42198d108567106c00880130f0907862d0819f0b021c8c7ba860f0f2225543a785b5056611fc0f042ed853a0f1c18142eb873e1eea170c58310c23a245aa805903890ae615c8a0285bb025407f42d59d562c32167c10303921b7c3708976859733a40b88bfc858305c45fd42bf8b7e441215cc6df0dc2292a114c3ef04510ade0bb817119d90ad6600816b1825080e44e889703a2223a078c20301e21a5434b8e6e856716bc28441358de2048c09a42af8de2048c0778f651a010ab63358a348553048c1ac8cfc854b359c639816d1a3d0a862fd80448537338c10c8cd8808b0114662842d02f509c685d895d039e25b2133c3a716590996172829d06ad098619d8d0302ee310211ac4ef0e0108ce1b38c36846310b43e4422b88a618c2107cdd7041a0532093c36b024d01ae10784b100d616e2112cbf317ee10c45fc421388ba368a099c1331e2d083e258820f0866109462a420f988e10b470842039cfa39cc34c8e6283e709442e841ed8a9a3a920f2c30f1ff5078e2dd90d083c316842668a3d0981076e74f891c83a70cfc0e940cf819e0b3209bc1371c1907661db826683af03cc26e41d1866e07420e9c5990df613fa0e8c6fd077e1b7434f8b0706ba21120e6c42d086637e432a8df2829704bc7df88170295071e1c087230e4e2d8c42682de83730e64810823682df16ec76c41679ab637ec0b78d1082cb3c1433e41558dde1e440b381650c9e05520d7c38100020b720d2c70b187d066e355810683331dc40be817917f5036e2198198803b007406d4199803a12d20cac01d03c105ee00e84ae82cf007448a4165803a274a0abc01d0959055600e8a4482a3085c1088d82829b378c6df82091c050526034805b08bd05062d9845e827f032c0aa41359eca03bc69241338a4e102a08fc1551d7d044e0468132822316846798a5704ad043e1a0833311d504362c18a5e8207040c4c786dd1329040e36f8a6c81f715cc15b40f98122)) (q (ReplayFast.packedGroup 6 0x1d3c14e8109022a09341ed861f021a04665718b77154611d40d38892822b046408340b5820e07743a7806d053a0d241cf80b506ce04240888115023319e4377810c822b04240838367000a01b4490829d078e0d241cf861f014a0e240a18ad50b6613c4035818f0a6502965c58b7705da0adc53980a51739044678b90f2821b16cc1ee41098f060d8205ac10703ba16c408381dd00da04240d98285073e018c1a483c7053a1d3c05480b51242035c577810d0c3e2eca086c1dd053a0f1c1a4839f0712050c1118ad50b5a159436584e9197904261cf806306920f1c14e806d020e07743a780a9016a19e437780a10712042455e82bf0219042614e839f078e0e241a481090b760afc163831d01362bda087c06d0365042614e839f078e0e240ee874f00da0d24084810d81360a42084c5271dd902d648e8107070e1c941c2800105be02d433c86ef0df6001c15f85270dd902d612d85e303e502a6036829d078e0d241cf80b501723ffc7dd8307002e3e0c1428f8705d60b7c04882cd03660a643cc83d70a9e155c0028181028222a42fe8517057e1b3a04cc06d1241018e031810720ca21f46c4811d01d6066c4568911123616741e280991246082400d83c70daa0bd447840998ae21b743a4886310aa01b4054406380c601b457740638cfe041c6c4811d0b0606741cf8289044e0f2455382c912360a1455882831222041c832887d068e248467880991b1203ac031810719e2160c1cf8ab3012208243778fa30cf2362408e81090a4213540868f1d019a001a086c583033a0e7c1f281c71b1502b60e788fe80c7089403140a99cda2482031c0750229016e08380a300b63a2c0cd858d00c63a243fa8cd701521b1c146406380b616841b581c516ca04340568a8300c6060a086c05b021a12ec0c1410d8752016c0ef836b0b42070c06f81111d16066c0878a3e80b7028c083805b0752335c0868109033604645568183028e029c146418383360bda055c3c107b1016e083805b0336060c05581ad06b2029c0838583037e066c1468273182906b608380a70336116414b86bd147d02ae0c180ab020e029c0cd84431b4628fa0c1c0a7020e066c36b828c8157029c083818300b6160c43e819b00c22ac405581ad208607940eb8359186605dc67b41e590fa066c13141838b0616840c141d7820e016c1f381d703360d641dc41d7820e016c0cd85b306b231043ae8e048157041c02d8583014e06fc2d0819b09b202ac0b1828d052e09cc35f85f082c716cc08341119e3e139c08840ab820e218406f8cd706d60db42d0858309b23b5c02d80a7033628fc1778d270156058c81f806a82c70a341398f3506b20c72087c13b0d6e0a5a055c1630a3614842868f6503ad016e055805b030220bc43040ab8b423df40e1805906d62d72053c107080e0eb4545819b1d16028c43e810f0f3e029c05585831d12095c1bd83770b420fac52883570496079403a8bcb18821b0435e83b883cb2a2c0cd8357080a043c0cf82b10a420fc451f80cd02e21af46a281e51829101e0cd8a5105291016385904b0c6614846dc8c1487e3066c290835707db1c2c0668c3e87d718040c081c087d32074035427d8afe09f21eec3dd07d2390c15b8e5287d30cec1748e3887bb389c70983331c390eae1d58c6485f30be471243d987b238721d5c3ab1c3d0f6671c82ed18c50f566ae817118c50f061e082b7066a31221e0ce130d52315a132c26506b10ede1db8c411bfe0cd415a8df90caa38121decbe508e62fea1ddcbf906662fd21dcc3bb07721aa419d8c38877737b461b875d1bf50ee661982b51bdd0ede6208df30d5237fa1d7c31f1c350eae17686a91c750e9e1768d528737398c63d8e73066a43d472743999b5a30646138ec4872f0e5c15b833518a10e5e62f86a91c31075e0eb8e3d18ce0bb471043939ca61aa4636439186761d74631438b8df63ca46cb8718870331743ae8e1686fb31e472682ed1c65075e0eb8e15066a31320ebc6a903ad0dd67d5912085830b040bb816b18190b061608ce686cf01b4318436186161ec42fe435f9bda0ba46fa435d85d230d217ccc6b05da390216cc449088e3052158c4bd020d051e1438a5d028e1fb2157c4e52189018e04680d300c60342145c70f219900fe01f891c846f313c15b8c5c843f388c71f82ed18d1075e62d82b718cd06e606a80d300c23dd20c8c85f02f504be0058402817f0d1c31882a100ea30e205ecc6f1cae0cd472240939cf239a434b8e8280db0a2c144809300da22fc48888d115da0e6c10f80bd0f72299205ec10706c208dc591889480db0a244688923017a01b408387510f221acc05f808510fa0a8403a8c72817f041c291905b0a52247447882f9123502f604981070ea20a2c14480bd115a041c0f08922817b234408383c3117e22b44888aed0736087c0cd88190aee225405f8197013a0d840dc873319921ecc15887bd11c206440ee88f08127041c3a8828b21ee15fc32084bb0b6a041c2cf891d0126030429488ad1246246c1ae85730fb1024e049891b115a041c2cf887d123a248c0978107039222546c4811d03a62382049c1070b3e22b445f8923123a0e6c43e812f128501b608380930b4222b408380930b3e247429682d900da43dc49180bd020e024c2cf891d0736041c4a18527123502f614588be80db) (ReplayFast.packedGroup 6 0x358202ac06f158e0ad41524015802a443402a80151e9a1adc6d8816304d1015635b801502c601540e983df0c62107c0848f3b00d62f2c6e881e707c621f408382dc80ab1adc00a816300aa01ec0f381891ba2042448e82db03ce37440c48f110f620e1202ac35f0d6e00540b180551a5a4434134405586be21f400586b7002a08240d78163000a0d44122805505fe01ac1dc850d02f2073217fc005035e082443e8235001a37442708376848b1cb44f4867880ab21f411a800b217a0e1c02a80411ba2179427081f30aca1b9c17f863b079e19dc33982410f0d0156005800f026601ac20f850d1a62015417f83cf04890e1e12980b886f305e45fb435f8d6e18c400a910d005e238c43e86b702c63f8c08482dd06be05e41bc42dd9a2205e46fd4277801a41c200ac6b70029064e11282dd0d8503560bb816b181d005600a8209035e058c00280d50c620e1c035887d03ce374206ac19302120054104816311c618c41cb86790b12074c06a8277038642aa1cbc8e3002a064c318810902c60354139824d1fc6290206ac0d512a601ec11680cd0e1638fc72c82e91c45064e084801502c60e5c43e807b03ce24746e8819305b701ac2ed8ed50df6087a0c9c39710fa01ec01f8209038242ac0e9867902c6042410481c1072e21f403d803f0c6242ac0e9879307be34ac3838193050a3d9c15083211ab6377466f82db1ca90e5e3188169041200540d78163000a02141c3c06b179637446d88f4909c200341bb40159f5e058c00a891d08023abc87a83858df6060200ac005035e08241bd81f300f621f400a801100be41c45e6819d1f563d2200ac07b041206bc002841d0b820f7c02a801503a619bc85e437b833e089c0e18065031a0f447808bcc86f3342c1748d0686a31abc31843099bc2338412f8e6a806700cc02f830883f31d943d581f881670d443aa4091816602e40488340834706440d18ec286ef41c42b241078c3e339204ac095020d09f613e810686eb3bac083436d9fb2041a015c02b020d0d961b2810686c72b4c08341b98372041a0bfc17f020d072e0e58106854f0a9c08343618f8e041a1a0cf31020d0b86170810683c3078408341338266041a18ecff5020d07b60f6810686372ad40834315899a041a0ecc1d9020d0b16162810686232a0c08343079516041a17cca3f020d0bde519810685eb1b1c08342f38c2a041a177cd89020d0b5e7ba81068037006c08342c7a1fe041a15ed0b7020d0aee40c81068557430c0834299a0b6041a147c791020d0a2666b810684c733c408342578fe2041a116cdbd020d089e7be8106844b218408341c5838a041a111cfa7020d08767798106841f167c08342098b5a041a0fac5ab020d07ce28d810683cf14a408341e58afa041a0ebc74b020d074e3a78106838f12dc08341bf8b6a041a0d7c5b1020d06b62d781068353160c08341978b02041a0c8c57f020d063e02581838bf604320b2c1070afe18140b241818302060c634833b18e1060e3ae86a91cb106067168c4f056a388a060c333067231a2011c0c10046001408385b30a5a116c293887d02462a240bb8af48047041c06085b3000a14b4290845b0a4e116443e802303ba1c2c0c080cd1509060648e86fb02ee05c457883751621008e43e855706f62a2485e817d02ee070c5b28b6d15ea448416b8023061a2f8a060c107018229dc832854f1d123e2443e81070b660dec391800508b61164544817102fa2c545b6855d1b82008c67987d117c5030608380c10a4e0012060c1070182153c7c48e89006a1c8c5738f93206a1bc443e8f65161d03fe2b280ff057505ce796810682a3353471684fb1c21053637d81311a89051e0e788ac8213042448841458ffe1cc453a41438a4e041a0a0c39f05c9047615b8c068233304c0b98c40822f366408b411580ca3c1a088c035024a0af47c980e301c20c6c89c828f0aca3c247ed8643192104360c88340812b02540468ef2814b0d1c052874682130894490405180a205440a640b5872e0be204cc099015324441ce8a6b10b21dac4298e91020e02a44568fbf03922474291887c8153041c7ba81290152247435188f1004a051447081d310f902a63ba908110fa23c437e83371eb102764b0810703aa22ec012831503920bcc7ba81e10252074c48c889d013a231a052c8650ed60d8a03ccff30cf101461078d92805715f429384ef09c213b48644025873e041c1a4829d00f200942908110804b041c03c8521020e07743a7806d053a0e7c0028367004a19e4377811501420d8478488a8804b041c0ee8367000a01e484084f900c602a403689210e9e0a741e38349073e0aac11682850c3e02d408480a507121e640a1824115aa043436a802516de143c2fe4025843a24843f78f790056366c7148e11194a33742ea802503ce17ec028402b823232c464a8ca7190617ec015805180a2104208cc4751126246446781970fd206a434081f510a504264548360816b041c03181dd01520a741a4839f062209341ed8119014101e614e8349073e01e4088810880f302d41918349073e041c0ee874f00da0a741e380790a5a149c43e90b115e6428c1bc8683058e066457b828502a901e61a4839f062206bc14e80311eae0ed41ed8a7b034201e410287630615042608381dd016a043c1a4839f0622018c054806d1242)))) (q (q (q (ReplayFast.packedGroup 6 0xac0f38143010a07cc30d816d038607041e7818d0e1603d20d2c1c3079e0d5c19381a482db186c0a1816d0f62069e122806a83430d74619416da21a0df20afc21f02c608da05bcc0b014331c48098c38813b079c0a1808503e62fe44f68bfe80e307cc066402b83ce050c04281f309c213bc0158209123a0014050830300e20fe40d180b7013a42f417b8357064e0fb204ec07510da096443c40718286079c43e807503ce21f401580a1060608d427084ef005608240a1800501f2057c27081e5028600ac00282090aca244427780f903ce021405081f30d6e001c78b887d060613b403883bd08e605b45f490bd02f206345f381c504c901c627084ef005608240a1800501f2079c04280a103e61adc0038f1710fa0c0c48e816309da01c403e8beb06b20d5c1178267013905b6488802b0286079c04280a10d6e001c239833317da09e475d85c1190d03e60f2819d192627a42b2803901f1057e01c815e8143050c015816309de079c042863102da21f408480a106b63182050c63106b602820b6c16d0286079c03a887c82db00ac10484e109de050c00281a307f202dc31881e7010a0d6c5398bf902be196c5f6415f89c207942b2870f0f4d04be19a83391ab500ae09781f3005613bc0f3814300da21f404286310332309c138412f83ce07cc43e84ef028602140fa8023025e04dc2448631033e06847a4815f06b63d2a097c02b00da05b2015c4ef09c213b40f38143010a079409781f5034e21f478b802b06b20d5c1328a7704ce0dc403a81cd04ee02e442588be834f04bc01181f509de079c246848903be42fa015c4ef03ce050c042887d005609820b6c1430981038e1ac80e2825f079c0a1812f06b21bd404283b6825f079c0a18085025e0d5c19383b6825f069c1fc812f09de13b414e824905ca05b405d8cc700020a546c0827f0ac63c8a0b6ccc70cd205b2124c1e7028602141b58249033309a41a88199066a31ca134ce5b1c820ce4635424983e6050c3c18faf184e0c920d3c12f03e6079c0a18f1710fa01d404285f118e631ac3c1819986660d4209fcc37186a0ccc61c412f83e613bc27681e7028602142ef862f1b72182c0978f171d7604fc01580e2827f07941ab82650faa1a1c06581be825f050c31885df0c5e18146dc860b03e613bc27681e707f21acc097835906ae05b41328d8d2182099c3ea828d050604fc2e5416d83ca36041b181be825f050c0f384ed09de0214097816d076e092409c8fad064d05b604282e301c504be0a181e7010a14c4071c6f5076d03762b2829f06e20b92055c7a9032206fa050c1771a2101f61bc8c36809305dc0be8cfa800f012406e8007015602848668039007a01f411280e3066a32a432d8d0e81c70894655865b1a250286071804900fa0cd400380ab01ba1e5468981e70141038e03e80dd000e0124055879503ce343c050c17710f901f60038049015603743ca8a79014201f463c820901c62fec5f782250cb5038e01c828a80fb001c02480ab01ba1e540bf8ebb1e6607cc48e816905820664373830d00f90376024800701ba315c631833318d9037606e82b5066a390a06ece53067238e2024c00701420374097826905b601240d3887c80930284013816d026e12340ef804906b6390a024c3390cb632ba013c023035a07d45e5803d09de123423e8027039a16fc02480e300f6135216dc1ad03ea02840b4817702da2f2c277848d08fa01240e641f9826e069e0d681f500f6079c1fe83ff0b7e16f4006800f08ce13540e6416d9a320ce4687412f800e0b6c097816906e605fa097c44f0f2a08940b180dd025e348c0d38f6a825f113c0b18cb881bb058c63c4073835a07d41ff83fd001a16fc2de877f08ce0732024c03d01c620ec8714007800e0124039816318f21d740b18e6e80e701240038391072501266d184f31e0618240038c790d52377c105862f0bc201c2003c12f02da3c0c1c283ad1bc2012403989090436322c2ba8d8103e634646578419184e063460c8dad0bde358c6708309000e0bc406e808b03f10eb61c28387a1ea3c3400581f321990e160978e2721ea1e9403d838510f905b60978c490caa31b2097c16d189204bc0f98c8b0c363c0c484412f825e13b41d68c7482db0ad41c383b50776100405082a5025e13bc689816d221a35721ddc3b5056a028428683bb054a0f521ddcbcb05810ed615a80a1073a0a941da81f31916086403843b581420e74152812f09da39741d6cfaf226104be20d812f08310ea603d81e70556106c097c5bb025d0e7643e81e700f620e2152c1ad03ea11f415281cd0a060e5e20d8419002642e21c3c2b51c3a058c719426984d2389c62483391c2509a6134875d05d2315a1c2cd4f02e23122154c3590dea0aa467d833319f10e061dd8bf6816f07940ce89e91926124405b4377a07203d607a837701810df61c082e90672313a060c0c118ba0ad471f427784ee423a1bbc1631ca2058c19c8c7e81eb05a4723903918e20bb419a8e2d1cb206b40b881771aca34740c284ef007a037c07a883a86e704dc31842379c6a39441768c7e843f087c11b86a9066a385a1afc33906662fda1a8ce49056a317a17fc359064a0d5a16ec1e5032232da16dc16306f90a960f281f509c20732134ce4305da31b2122c163068507362b2802386e6008a083cd51056e) (ReplayFast.packedGroup 6 0x6160798224827718c4454820103fe16ec83f800b0036100c09d417f8de206440bb855b093e04ec24689f5000e3d941ad8dbf196608bc45f413b8de23d9409d417783ea058c3788f650046064409d847d0aca2a1c5db8339172904ee1ad8e451c560bb46374105846204ea079c0f300f6247401f8105112903ce03d891d007e03ca0afc5bf1e7d04ee006863081e7225411881d3124613e40b181e71b4603cc48d82d71d9a22b2082c0ad09f21bec08288e103ba416438583c901ae2bbc7414105820a1bec27c813b045a0a6445683f3124504ee478870b065a3832082c34f069a2384478810503ce246a09bc131142d037618e8532815b04ec056806d018f05b447f40ad801a21f201cc6310685009e0d4819d004e00e40b989e90362031c0e24073898201be015816305621afc0bb80dd00de0d0c05680cb033e04dc006853307fa01cc8408633038602b41e882271d5605dc158800d026e21f40658377019a07cc28c83ff0ab6057a0bbc1ad004602b406582b1221a0dea0afc00d056214cc0d680230276037403780ad0196067c43e81cd0a122f341138eab02e205dc87181a5030904ee02d80ac80ff0b840178d8f00fe089a06ec2b1001a0214158800d00fa1b0403680ad001a42041ab8327188102b6006887d115a01b405640719a8a359438b8d710bd61e5a008c5770ae224a2007c19102761adc0df400d843e072410f823103ce01ec0af806d123a05fc008807119160ffc1fe894f1e72003400785bf0b7a119c26a86fb057e02f40fa81ad004607e406e8f6517b101c611881a6802301ec48e803f0462079c88682ab0752106c6d6818d072e170400882270df6119c48881bd00e20c7c0fa81ad170607320bfc07b123a08c40f3819703ae1ce40bf806b0df601c20bfc1d70462079c0cb87390e4601ec48e803f03ea05fc8868dad06f60acc37d8911037a0c7c5c1417f83ae08c40f381970e7205a6118834282bf01b403d891d0df608c487a816902fe087c01f81e50462057a112c07b007e42aa0f2c1e50e15087e118807b007e01b40c490ab0196015c16a822683d3032c85541c980f6247437d813700e207220f2c22d215501c6118807b075201c20e4c0a3039201b485541c980f608c409b8191019608b40df870b0d7a02f2097c6bd037d02060f488ad03ca21f40978109039e072407388ff112a0bbc131806300360a3c04084f1199623c41238a2e83d3079443e812f0212078447f81d501ce050c44a891d12360ec41838da111e104be10f8225124207a40cd812e83d3128c11288ff03aa07a444a4225922204240f2887d124622b42bb81c9112a039c48e80ad00c620ac470421f83ca21f20f4c75505f107961188108825f248c0548894813b04bc04e41af98a20ad471741a5834a0bb419c8d08834b2fe41748bf28343048c573805b1f2906166aa8c070eba35220c0c55f004d05b60ea889482d7358419d8d66827f032c275409d813a301a097c12f1aaa0ad46a94039807200f4112407580ea352c1d38c0880eb01d419a86a91a91041e0838d58823b0f2c0b0410382060b3c0e489670dba25a2060c16902c204c40668aef1ad902ae31884530c62071c0608631038e094c05540f582d204d2060c1ed0439028609f80a11bea0ad46fb40a186720cd46fd409d98160ccc60440098056027405080f3041e056c0a98009018206a4002831b023a0892060c09d1f8a03cc01580a10a1a056c0a980090182056403d8c8b01de0bac85e400997960614004803d15ba29fc07a40c18702030468683351a2103ce050807d031600ac04e910d1f8a322c079411d80721214201908d0b7e1ab2079c91d182a0c6407940f59eba09f2079c6fb017901f601585328093012403e40c187020d7c15a8d0a817b030472c8c71066a391a05bc92901e62272050c09d1f8a02dc2868199016e143403d820f014202740158c8b035e03d4345816b10820614171811d00da02747e2802b19160c5413180bd030a0b8a07ac1af016e143403d8005013a3f140158fb7033e142407a816b87c61d8207ac05b007a083c07a811d062a01b405ec6f11eca0d6c05e411d81de0aa207ac19f007a322c86982e30d420fec24181e901ea0a341958273157d03d618a83cb073e2cfa05bc02b0a6602747e2802b1916062c07a84030b7602da07ac02b013a322c0c58fc50ee630547fd80a584e60caa050c09d1f8a00ac64582dd007232dc52a8485080616fc2dd8f6d000a02840528491019605840c580b784723052052c02b1f8a322c0cf908d02c2019c0c58c14814300ac645807b0a120dfc1b8855f211a0b940338355157d027679d910d00d501d608e8c0480e343d46d681808057079c43e80710056079c0a1808503e6028403a809d217a29dc1ac86f5187e27b461c8faf03410276050807500e2050c0f9809d01ea006c27881d30056079c0a1808502da31fc1a187b104e1027603880a100ea05b40f9891d0b32079c0a18085054202941a383c5077e229405b816b013a13c46378c390dbe0d24451416d83ce050c04281f30c6227b41818c7e816f0d1c1508367016d03d648e8599116a0f140524075828601d2050c14300ea07cc03881e70286021407a816d03ce050c04281f3034a27b41a380a0834b00ac0f38143010a31c4788821f02c631fa0b6c0cb05ae069207ac0cb00e2)) (q (ReplayFast.packedGroup 6 0x40c8846903662474066804701aa00cc0b081311aae35b4608818f1abd011e48e81c708d2032c3d48161026210fc6ab8d6d1abe011c0c14033873e0b5c15d80611641001e00180670bc2001c11586310c56039c0618033009a150c0f78ab902de21f400d81d303c21a1c49a8174800f01c4001819100de003c003807d0d5e0c72038c02b0c8e030c2a1806f21b2003e0378453001d017e0e38001000601ac00781910c8e1a543d481bf009a0176001806710fa32141f188f502fa023a02bc295079a0a7431a822b00d10136033804d10f901462348182809b0a5c47f81d51d162252001c067009a02147e180030e6e039c1538226809b02b4033800312de00663bc887c801f189431380708007019c04280e700060cac033808508ba019c0298601010a20a41fb83610ac2016481e814305024214136827b04e6000c1e8805b0196067c03b800100ae3fbc0f6800f0032186479089cd055a3d94028401986263ff41c482e307c209442ff83b28007019c74980671f86081403b808500a611a422e845500be01b443e807b00ba1d8c842882f207a00640018515012607dc0b3821719f632846a18ded011601343f1878c81270004234891d1242187c0a8878d01231f9c404817a80f7019c02f806d1f86081403b807b06423e5c267811680f721f43858347029a247202fc06700f6017c05890bc80f7019c0158fc3039642f203bc0671f86021402981910056117422a80e7003e01dc0368285079203541f185550aae032c10e8205105e39ec02e82ef1242220480d830b04de1c2c066809280ef019c029808508aa007c1ab835900ee017a00fc563003e0d0203bc221050e0a741e68ead01660bca02fc0ad052d014e0e38084806f115c042400d9822046c6ab4001800210ec000800d00a600dc0e3821d1e9e15542b0805f0c2e071c0c8806705b203541ab8359052e09fc14a405f8002003410e85550446014c01b81c70322197c02f82d901aa0a5a02fc0e72029014e0008447000210ec000806d001a00dc11186690cca198c22480ae801b0244006805f00a601ec0008091001a01dc01b80e7202a30541ac8101015f1ebc073891d005622fc05790a11d3d02be4808a290dba1bec07d409180f6014c14b407b81e601ec02fc05f105d01ee0008077006e039c80a8c1507c6039c80a85f080e306440384077888e0002038c5c71d0e196431540538002111c000844900a600dc00081c70322039c80a82530f5201c460a8067016202bc03690bd06220d5a038c069182a123c03380d5047e093c595829480d3051403b87f704162d0201bc03700a710ec0004037800201c4029807b0b76104c20a80370192071c0348033126a024400d806d1de9024610e8555038e003c14b408795de1bec30840378d62071c11183410a9600dc06c846503e207bc03380170586090c0748305023a0d5a03dc001038e01c402980690b8e179c11180e708420954019909f05a605cc8744069832201a2038c1c70322182421e85e10b8e01a62318e8701920d82029c0530002071c03384490876039c80a8033123a0a5c34880690446086c3cb85bb057e10840a48321064e08cc03880db019a37c2038c6fb187d01a600081c7087600cc1b2855500a60a5c064800e80a7000421d80e7038e00cc1b284630aaa427c03680f310fa405418a891d1dea088c3cb80370b760afc04884210bfa066c0a480cd026201c2019c24d0496088a000c16900660004029806d017609341b4800b05220e7c20e83c902de074c1f2405381ba3c0c0b48d7f000200cc003828f005601b4079805312ae2214427864d02c61f8445f405380da02fa000c03301e605a46bf80dd00da0f8c000800b00d2014c60c81f31d9e03440f7405380fa00cc0b48d7f01ba000400580bb000e021c03483e300da03cc78181f3082e3ebc03d85c901a20a440f5825d05a609c44ab833d1cf2359c6f28e7300a639da068ce8b10fa3eac138407b8b8e20140f7400187c601b46bf8001032211a420d841d041e16ec3588797221a140c1bd81a301a203cc1e9827112ae0cf46718cb5032a347a019c16901ba00cc7818d7f00f6019c7d7910d06420c9c1dc8163109d01ee03e807b041e05a4000835706b2040c2898159034642f411d89de820705a41ab81f31e063ebc08281030fc20a320b4c0dd1e0601f40338faf221a05a455f8357020a02b414a416981ba01f4033820f1e0606440b48abf01aa3c0c0b185f082d301ec042410580f60f3417f410380de0a5203ec06700f9037627990f5041e064409786308067195401940d587c606fa019c0331e06035406e848f0549037606a802b0579035606a802b191503567818033000a064460a80dd07c6019c0048faf04120d5c06a837b0faa121414490bc81bb0644033802b01b90356019802b0a66322c2478bcc817b039c05040b58206035416540a58bc60cfa033c1a5031208c403d891d020a019c0b186fb030a08b4385910d0179019e00680b50462130405a81f5035a06940f3816908fa062c0338185033e08b405281cd0a3a081a0c5c1e7046205a46458105034a062c0c48c1482d304140d3818902d102d607980b5032206fc0658224816b069c0c4823103ce06f479980b4837b069c0c482310331069e0d28231221906260c481a5834a061402bc0cb00ad0696079800d0529) (ReplayFast.packedGroup 6 0xd0c08c8613203a009c63f400b803a06b40fa806f00ce0014007863100520d0c17381c1005a09c40b88a870982106420e81f3058e004c0058fab090220ea018c17118e500b603789570c3e21bc6714029803a019c0c0827110f9008630f8d1f025a32d200ec01d0c360664010802d18d60cec628861b0332019c01485330a1631fc20e8fdf004d00b63ae82b51c4a3ebc7348711036a399a014c1f30831008600e861b0332001430980290eba0ad47128bab1cd2008454740298c360664309800518d62a1c63f833b18a20084013c71118f900862dd85c300ce13b483f86ed0a660ff40cb837509062f3200ec01d003e31ca00ec01d003e396a00ec01d003f02b4318401d8d5206bc0cc8067003a1e0c0218de500aa06346d68c1919c639e41cd825f127a0e641b7401d833207cc6458dc31e06082c6f2401781e621f2007c00f1ace005c6b0801d038e13ca007c0171ac200740e38067001e356419c80531825003e03380171ac200740e3800f1e06199c6a08031041a34ea00ec0171ac2007c00e8d6700de2c4c58a8067028607d40d6845b10fa304c138817d1a8e008469d82d3007640cc07f846720e218fc64e8d6b06da35bc6b986930571008600b8d61003e116c609801d0432359a00fc01700e6358200ec0171ac201bc22c84c0802f00746a88017003e00846ac83351826019c01b4021803e005c00e83871aa1007e00b801d1aa2359c15a8333182635647e380ed1ae61c446ba4017803a005c6a8401d803e00741f384a30d52041c2258c12803f007c609801d088e35640108d6f004e00741f384a3015a0592010c04b00a2009a00fc45d003b009c010801f00390086251816b08d2359c64480911b65007e6b386971ade1a646b58691094605ac129801f08d2039c01090e901063f541688d411ab2330c301804f021900866b386991ad61a4434b8d6f04a6128c0b5863907ce008476786748043128c17c8d670d3235ac34886971ade094c00f84690c721e2c0528d750be6020c7d88d411986013c0868f771ab10076251816b1ace0f9c0108029003a044c17c8fb0805300846b385cf094605ac1f3846902ae201c773834b005233b46b384a3005a0076661801d08923562016c02d00b202347d882f501a50086251816b1ace304c013802108d23d147dc8156804f02b4040401f80f202e200bc06708aa21f42298d67087635642fa844d1ac2050c0338c1304e205f401e8d47002e11a40c883f5008a06fc66180cb003e0fa47b18120803f2c5c10c8d3b05a6296200bc133043234ea007cc13162611043ae8d51001e0a94138839c801f019c22081810eba3542006c5111ded002610781a900ce01fc0028009001a0be40138038801b066c002820f03520024033807f03e6058c3aa81b7058a01ac6d7800d00ea21f457781710756007c62c400d9dae41ac0d4819d14e21422004c50d06f5001e447809911f5000e649819d092203e2000c0030002001c004806b038e0912004c02b00ce0644004806f038e123423e848b03ea060415e802300fa077c006829714c6049c1b88509038642f2006c02b0012122c14790c507a6019c0e38181091a01f40018023057a058c0fa847d000e0644234800d073e003c12d814106fe1424138806f12ae0cf42f88cb51a3e31cc64781950535003e1c182af21810036006800909160a3c03381c700560af40378007000600041aa8abf02fe0a1409d400d8012122c1478067038e060403e800300560af40b1806f000e0004175817710fa14141384009800e000c007800d001201040348cc7027208f41a480ce801300240738515001e00341e38067001221f41fa8003000e000455d802b006609cc13581fd03f609d486f83ef08c61914250908d059a124c1318097002e0a8c11483e101e900ce007800901ce247403680d7000e021c490400d801e01b4033800901ce21f43858033001a0a1406b9057123a0aec060400d8066003c00480e70e1601b4033887d00060004234829104e609d415d8161123a04c437d8d6d198200346af4033801e0024073870b00da000c003800100660a146638041982a0f8c2f840338522035c402861921bd003e056804c801302b403e820f0056322c003800300ce00040c88009182a123c06a835700ae0d62004c00900fa083c0c8800f01aa02f4747809c801f00140078295052e07f40fd8275100a171c1fd85e9211a061c13f875501c5003e19383570141001e003800f00fa083c0378191025d007e15b8c4a800f013431880e70d4e18c40e3822b005606440198ab70036001c1f180d50f5202ac77140078c62039c0158033156e006c0e3822b003e019c43e80030322011c1e38041000e0c840dd843f0a861ea408882ef0169001e019802b156e006c003805b201e10fc0b78285009202aa02dc02b0066019c02380410c62039c3438f9305de071c115801f000e150c1a082fd0ac20a1411f83a101560c3c024caef00b901060158631038e08ac00f806710fa001c00181910196016c16b82bb02463db43bd8095023e012424e80410aca04ac60e805f1241011e0158033156e006c31881c70456007c07380670322011c065805b05ae0aec1e58a9501ca06e40df828507c203f477882150a85011e00d887d0056058448e80cd1eca04c46b84033990a019c31880e710fa071c11580070006))) (q (q (ReplayFast.packedGroup 5 0x26001800106363ccc3f580288007000c47f400581e604d2001c003015a24840048005071e005c19881d903b6027c4684017801208b4478400987a60892002c0a31129000e00180171159000e0028003014e22fa001c87d068a0e340028e9f00122472000c00d015a00041e98191003e000c00e8e8b0012004c0e381bf0eaa0b141494009815a002200ec067000b05b443e400380020f4c01180c700020f4c0a18005004607cc00f806714ee0074001807f068a1c2c0668353187e38346f881630d5237f2011c06710f9007e033887d115a073c0004017839e21f2000c01f11fe003401681c70322035405689210c3e003401681c7062a06440df8143004e005c48e86fb07c2008c01780310002003437883c701e600a45db82ef0222098a018c00d015a0a440c881bf07c20c5414e810f03c600c46668ff9018a026c5dd82cc806339d415f8abc805f02b414883c70daa3d94191829d157a33bc16f82bf018a026c164402387c203cc7458285000200a414e80230daa0c8c16f909507b5008e37d838b0e320f0c42388d911a6222c40681aa8003008c000402d80fa009e00b80ad001a2484073861f0322009c0b180d5015a03cc04280be805303cc07780f31eca1bc40918d1a804f02b40f980e701e60774005815302b62b2409180ef0c62347a00fc02711fe23c40568921003e039c48e80cd0d4621943b58316803f078416b8029002e309c38580cd003e0dda014c12901e607cc491887d03a2246a013c8ad11fe005c05689210c3e23c419b80f6801f03340074023815a057a010c02305e50076006819d079e2d9409f8329029e29fc0c94003801a13842778002803305cc14480350249003600e801701961de4014820f003a0bbc1318035074600641e380271242008407980cb0ab2155c2aa8549041207740fa802b034222040928ae71ec603847ed829105f60afc814800d07d203c2010c029041e3b4c6cc86fb00420004040402183ea0082014c20f1239009e036801c8033007410780cb00310076107801d007e07a2010c2091cd1007643e88ff0196051a00cc6fb001d004e0338532801f003c09b8016801f03cc0b0870b001e005c07983e31a8a05f40bc8c1119d6084c0178d650ec6084469f400981ce0022005c1a5010a019c00e806f001616ec0098181027a09c4318806f00ce255c0d6818103620082009c01d035a07d40338005001e004c00c861b06860dec016818d02ba04541634019803a019c00981ad03ea0014007802706862ef41bd802d003201947c290891ec6064c41d402789e60072009c01d00de003c00986310061004e138800b0b76170c007861b02e2) (ReplayFast.packedGroup 3 0x240a1800301e600040058025000a0a3c00d83a504ae19b483f86f3050a09044a08ed115de29f4077812315d5001600080030012050c0058025078e039c48e802101e61bc47b286fb17be3a1400282630746408c00c83011fb64392002c00902860014001400b8012039c48e8001000603cc43e800f05ae07840cd8129000e080c6d08099125100260068001000600240398314801300ac00980ad03e60004490861f001600540b18631015a0004084800312222484729864b02aa24a400483ae801707cc00180f30002002c287801705de0e8c03180df0031005e05689210c3e18c400180011cf200a437e8025000d)) (q (ReplayFast.packedGroup 2 0x3bc197800c801f02b400089111242002c3258003000a074c008800901e621f40cd82ef00c603ac7b2872b10b21dac073891d0cae0222005c003000a074c00480f310fa24a4005819b116a052c006c0e71239002e001800503a6227400080f310fa02dc00480e7001624740128f65140a0e540854005815a) (ReplayFast.packedGroup 1 0xac0568003000a074c004800101e621f448889210022002c32580a9001e225c36e872b10b21dac34f8007004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27753 : (runProg 6 (evenMask 217) (s27753,get4 s27753 0) p27753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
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
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s27753 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5627 u39 39) u103 103),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1761 u97 97),(R Z6763 u64 64),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2590 49),Z7718,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4746 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1192,Z6020,Z1192,Z1192⟩,⟨Z1954,Z6887,Z1954,Z1954⟩,⟨(R u63 Z2796 63),(R Z7848 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z485,(R (R Z4852 u8 8) u72 72),Z485,Z485⟩,⟨Z1390,Z6252,Z1390,Z1390⟩,⟨(R Z2214 u44 44),Z7245,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3011 63)⟩,⟨⟨Z593,Z5217,Z593,Z593⟩,⟨(R u93 Z1495 93),Z6560,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),Z7496,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),Z5700,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6803,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u20 Z2647 20),Z7745,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4770 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1287 93),Z6072,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z6984,Z1976,Z1976⟩,Z2868⟩,⟨⟨Z507,(R (R (R (R Z4879 u8 8) u39 39) u72 72) u103 103),Z507,Z507⟩,⟨Z1410,Z6366,Z1410,Z1410⟩,⟨(R u108 Z2273 108),Z7285,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5263,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z6610,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),(R Z7530 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3465⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨(R u88 Z1125 88),Z5807,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u108 Z1849 108),(R Z6838 u64 64),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2720 113),(R Z7775 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z314,(R (R Z4806 u8 8) u72 72),Z314,Z314⟩,⟨Z1333,Z6132,Z1333,Z1333⟩,⟨(R (R Z2079 u72 72) u103 103),Z7066,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R u88 Z2886 88)⟩,⟨⟨Z542,Z4981,Z542,Z542⟩,⟨(R u20 Z1430 20),Z6428,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2306 45),(R Z7331 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3209⟩,⟨⟨(R Z772 u80 80),Z5447,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),Z6674,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z7555,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1169 u24 24),Z5980,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1871,Z6857,Z1871,Z1871⟩,⟨Z2771,(R Z7811 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z4830 u8 8) u39 39) u72 72) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,Z6204,Z1356,Z1356⟩,⟨(R u108 Z2164 108),Z7158,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u60 Z2962 60)⟩,⟨⟨Z561,(R (R Z5094 u39 39) u103 103),Z561,Z561⟩,⟨(R u29 Z1471 29),Z6514,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2325 109),(R Z7376 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3318⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z5524 u39 39) u103 103),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u88 Z1647 88),(R Z6708 u64 64),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2552 113),Z7618,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3691,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z991 20),Z5636,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6771,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2604 113),Z7730,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z194,(R (R Z4753 u8 8) u72 72),Z194,Z194⟩,⟨(R u88 Z1236 88),(R Z6028 u64 64),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1961,(R Z6931 u64 64),Z1961,Z1961⟩,(R Z2836 u103 103)⟩,⟨⟨Z491,(R (R Z4859 u8 8) u72 72),Z491,Z491⟩,⟨Z1394,Z6272,Z1394,Z1394⟩,⟨(R u108 Z2222 108),Z7251,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u108 Z600 108),Z5233,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1499 93),Z6572,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),Z7513,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R (R Z5730 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,Z6812,Z1822,Z1822⟩,⟨(R Z2675 u124 124),Z7755,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z282,(R (R Z4774 u8 8) u72 72),Z282,Z282⟩,⟨(R Z1304 u81 81),Z6084,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2044,Z7004,Z2044,Z2044⟩,Z2874⟩,⟨⟨Z512,(R (R Z4887 u8 8) u72 72),Z512,Z512⟩,⟨(R u20 Z1415 20),Z6378,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u108 Z2281 108),Z7309,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3158⟩,⟨⟨(R u16 Z685 16),Z5283,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1532 93),Z6624,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7536,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1132 88),Z5845,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u108 Z1853 108),Z6843,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2743,(R Z7786 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4813 u8 8) u72 72),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1341,Z6148,Z1341,Z1341⟩,⟨Z2083,Z7085,Z2083,Z2083⟩,(R u113 Z2921 113)⟩,⟨⟨Z546,Z5005,Z546,Z546⟩,⟨Z1440,Z6440,Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z7353,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u16 Z778 16),Z5462,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1581 93),Z6680,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z7562,Z2522,Z2522⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1173 u24 24),Z5992,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1924,Z6861,Z1924,Z1924⟩,⟨Z2776,(R Z7817 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z455,(R (R Z4836 u8 8) u72 72),Z455,Z455⟩,⟨Z1360,Z6216,Z1360,Z1360⟩,⟨Z2172,Z7185,Z2172,Z2172⟩,Z2990⟩,⟨⟨Z565,Z5125,Z565,Z565⟩,⟨(R (R u29 Z1483 29) u61 61),Z6524,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2330 45),Z7390,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3327⟩,⟨⟨Z926,(R (R Z5551 u39 39) u103 103),Z926,Z926⟩,⟨Z1723,Z6722,Z1723,Z1723⟩,⟨(R u113 Z2556 113),Z7630,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z998 20),Z5656,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6777,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2614 113),Z7735,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4757 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z6046,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1968,Z6950,Z1968,Z1968⟩,Z2840⟩,⟨⟨Z498,(R (R (R (R Z4868 u8 8) u39 39) u72 72) u103 103),Z498,Z498⟩,⟨Z1401,Z6288,Z1401,Z1401⟩,⟨Z2229,Z7266,Z2229,Z2229⟩,(R u60 Z3054 60)⟩,⟨⟨(R u108 Z607 108),Z5242,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1504 29),Z6584,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,Z7518,Z2382,Z2382⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1116 u24 24),Z5745,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1830,(R Z6817 u64 64),Z1830,Z1830⟩,⟨(R (R Z2679 u84 84) u124 124),Z7761,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z293,(R (R Z4779 u8 8) u72 72),Z293,Z293⟩,⟨Z1317,Z6102,Z1317,Z1317⟩,⟨(R (R Z2053 u8 8) u39 39),Z7023,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z2878⟩,⟨⟨Z522,Z4912,Z522,Z522⟩,⟨(R u60 Z1420 60),(R Z6398 u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R u108 Z2291 108) u124 124),Z7314,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z719 u80 80),Z5293,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1536 93),Z6656,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u108 Z2473 108),Z7541,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1136 88),Z5956,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1857,(R Z6847 u64 64),Z1857,Z1857⟩,⟨Z2754,(R Z7796 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R (R Z4818 u8 8) u39 39) u72 72) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1346,Z6156,Z1346,Z1346⟩,⟨(R u109 Z2122 109),Z7090,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z551,Z5022,Z551,Z551⟩,⟨(R (R Z1461 u84 84) u124 124),Z6494,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),(R Z7361 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3310⟩,⟨⟨(R u16 Z784 16),Z5476,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1593 93),(R Z6688 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),Z7582,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4736 u8 8) u72 72),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u88 Z1179 88),Z6000,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1937,Z6872,Z1937,Z1937⟩,⟨Z2780,Z7838,Z2780,Z2780⟩⟩,⟨⟨Z471,(R (R (R (R Z4841 u8 8) u39 39) u72 72) u103 103),Z471,Z471⟩,⟨Z1380,Z6228,Z1380,Z1380⟩,⟨(R u108 Z2178 108),Z7206,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u16 Z570 16),Z5158,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1487 93),Z6536,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z7395,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3339⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5570,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1735 u33 33),(R Z6730 u64 64),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2576 49),Z7695,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨(R u20 Z1005 20),(R (R Z5682 u39 39) u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6798,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2626,(R Z7740 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z247,(R (R Z4763 u8 8) u72 72),Z247,Z247⟩,⟨Z1254,Z6062,Z1254,Z1254⟩,⟨Z1972,Z6955,Z1972,Z1972⟩,Z2852⟩,⟨⟨Z502,(R (R Z4874 u8 8) u72 72),Z502,Z502⟩,⟨Z1406,Z6352,Z1406,Z1406⟩,⟨Z2241,Z7278,Z2241,Z2241⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5250 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),Z6596,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7523,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1120,(R (R Z5792 u39 39) u103 103),Z1120,Z1120⟩,⟨(R Z1844 u44 44),Z6833,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2708 113),Z7771,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4801 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1327,Z6118,Z1327,Z1327⟩,⟨Z2068,(R Z7030 u64 64),Z2068,Z2068⟩,(R u88 Z2882 88)⟩,⟨⟨Z533,Z4955,Z533,Z533⟩,⟨(R u60 Z1426 60),Z6412,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2297 45),Z7318,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3205⟩,⟨⟨Z724,Z5308,Z724,Z724⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6664,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7545 u64 64),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,Z5966,Z1140,Z1140⟩,⟨(R u108 Z1861 108),Z6852,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2763,Z7806,Z2763,Z2763⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4824 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1350,Z6182,Z1350,Z1350⟩,⟨Z2156,(R Z7094 u64 64),Z2156,Z2156⟩,(R u60 Z2949 60)⟩,⟨⟨Z557,(R (R Z5034 u39 39) u103 103),Z557,Z557⟩,⟨(R (R Z1465 u84 84) u124 124),Z6502,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2321 109),(R Z7369 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3314 u127 127)⟩,⟨⟨(R u16 Z793 16),Z5492,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1639,Z6702,Z1639,Z1639⟩,⟨(R u49 Z2532 49),Z7586,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3613⟩⟩,⟨⟨⟨Z176,(R (R Z4740 u8 8) u72 72),Z176,Z176⟩,⟨(R u88 Z1183 88),Z6012,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1948,(R Z6877 u64 64),Z1948,Z1948⟩,⟨Z2784,(R Z7842 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z479,(R (R Z4845 u8 8) u72 72),Z479,Z479⟩,⟨Z1384,Z6240,Z1384,Z1384⟩,⟨Z2189,Z7239,Z2189,Z2189⟩,(R u60 Z3002 60)⟩,⟨⟨(R u16 Z577 16),Z5208,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1491 93),Z6548,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z7491,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3353⟩,⟨⟨(R Z962 u17 17),Z5601,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1756,Z6758,Z1756,Z1756⟩,⟨(R u49 Z2586 49),(R Z7704 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5628 u39 39) u103 103),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1762 u97 97),Z6766,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2591 49),Z7720,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4747 u8 8) u72 72),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1200,Z6022,Z1200,Z1200⟩,⟨Z1956,Z6895,Z1956,Z1956⟩,⟨(R Z2810 u39 39),(R Z7851 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z486,(R (R Z4854 u8 8) u72 72),Z486,Z486⟩,⟨Z1391,Z6256,Z1391,Z1391⟩,⟨(R u108 Z2217 108),(R Z7247 u64 64),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u63 Z3018 63)⟩,⟨⟨Z594,Z5220,Z594,Z594⟩,⟨(R u93 Z1496 93),Z6562,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z7498,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),Z5718,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,(R Z6805 u64 64),Z1818,Z1818⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7746,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4771 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1292 93),Z6078,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,(R Z6991 u64 64),Z2030,Z2030⟩,(R u88 Z2870 88)⟩,⟨⟨Z508,(R (R (R (R Z4881 u8 8) u39 39) u72 72) u103 103),Z508,Z508⟩,⟨Z1411,Z6368,Z1411,Z1411⟩,⟨(R u108 Z2275 108),(R Z7286 u64 64),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5264,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z6612,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2421 109),Z7531,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3470⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z1127,(R (R Z5821 u39 39) u103 103),Z1127,Z1127⟩,⟨Z1850,Z6839,Z1850,Z1850⟩,⟨(R u113 Z2726 113),Z7782,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4808 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1335,Z6136,Z1335,Z1335⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7067 u64 64),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2887⟩,⟨⟨Z543,(R (R Z4994 u39 39) u103 103),Z543,Z543⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6430,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2308 45),Z7345,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z773 u80 80),(R (R Z5456 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6676,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2512 113),(R Z7556 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1170 u24 24),Z5986,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z1905 109),Z6858,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2772,(R Z7814 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4831 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,Z6210,Z1357,Z1357⟩,⟨(R u108 Z2166 108),(R Z7162 u64 64),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z2965⟩,⟨⟨Z562,(R (R Z5107 u39 39) u103 103),Z562,Z562⟩,⟨(R u29 Z1473 29),Z6516,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),Z7383,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3319⟩,⟨⟨Z883,(R (R Z5534 u39 39) u103 103),Z883,Z883⟩,⟨(R u88 Z1650 88),(R Z6712 u64 64),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2553 113),Z7620,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z992 20),Z5645,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6773,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2605 113),(R Z7731 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4754 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1242 88),Z6032,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1962,Z6946,Z1962,Z1962⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨Z492,(R (R (R (R Z4860 u8 8) u39 39) u72 72) u103 103),Z492,Z492⟩,⟨Z1395,Z6274,Z1395,Z1395⟩,⟨(R u108 Z2223 108),Z7257,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u108 Z601 108),Z5235,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1501 29),Z6578,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),Z7514,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1091 u81 81),Z5733,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1824,Z6813,Z1824,Z1824⟩,⟨(R (R Z2676 u84 84) u124 124),Z7756,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z290,(R (R Z4775 u8 8) u72 72),Z290,Z290⟩,⟨Z1307,Z6088,Z1307,Z1307⟩,⟨Z2047,Z7011,Z2047,Z2047⟩,(R u88 Z2875 88)⟩,⟨⟨Z513,(R (R Z4894 u8 8) u72 72),Z513,Z513⟩,⟨Z1416,Z6380,Z1416,Z1416⟩,⟨(R u108 Z2283 108),Z7310,(R u108 Z2283 108),(R u108 Z2283 108)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z696,(R (R Z5285 u39 39) u103 103),Z696,Z696⟩,⟨(R u93 Z1533 93),(R Z6626 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 Z2466 108),Z7537,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1133 88),Z5848,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1854,Z6844,Z1854,Z1854⟩,⟨Z2748,Z7789,Z2748,Z2748⟩⟩,⟨⟨Z340,(R (R Z4814 u8 8) u72 72),Z340,Z340⟩,⟨Z1343,Z6150,Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z7086,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2927 113)⟩,⟨⟨Z547,Z5006,Z547,Z547⟩,⟨Z1442,Z6444,Z1442,Z1442⟩,⟨(R u109 Z2314 109),Z7354,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3304⟩,⟨⟨(R u16 Z780 16),Z5464,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1582 93),Z6682,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),Z7564,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1175 88),Z5994,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1925,(R Z6862 u64 64),Z1925,Z1925⟩,⟨Z2777,Z7833,Z2777,Z2777⟩⟩,⟨⟨Z459,(R (R Z4838 u8 8) u72 72),Z459,Z459⟩,⟨Z1368,Z6218,Z1368,Z1368⟩,⟨(R u108 Z2175 108),Z7186,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z2991⟩,⟨⟨(R u16 Z566 16),(R (R Z5130 u39 39) u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1484 93),Z6528,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R Z7391 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3333⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5557,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1730,Z6723,Z1730,Z1730⟩,⟨(R u113 Z2557 113),(R Z7631 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z999 20),Z5658,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1799,(R Z6778 u64 64),Z1799,Z1799⟩,⟨(R u113 Z2615 113),Z7736,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4759 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z6052,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1969,Z6951,Z1969,Z1969⟩,Z2841⟩,⟨⟨Z499,(R (R Z4869 u8 8) u72 72),Z499,Z499⟩,⟨Z1402,(R Z6290 u64 64),Z1402,Z1402⟩,⟨Z2230,Z7267,Z2230,Z2230⟩,(R u60 Z3056 60)⟩,⟨⟨(R u108 Z611 108),Z5243,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1505 29),Z6588,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z7519,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1117 u24 24),(R (R Z5753 u39 39) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1831,Z6829,Z1831,Z1831⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7762 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4780 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1321,Z6106,Z1321,Z1321⟩,⟨(R (R Z2055 u8 8) u39 39),Z7024,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R u88 Z2879 88)⟩,⟨⟨Z525,(R (R Z4913 u39 39) u103 103),Z525,Z525⟩,⟨(R u20 Z1421 20),(R Z6400 u64 64),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R (R u108 Z2292 108) u124 124),Z7315,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,(R Z3183 u61 61)⟩,⟨⟨(R Z720 u80 80),Z5294,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1552,Z6658,Z1552,Z1552⟩,⟨(R u108 Z2478 108),Z7542,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1137 88),Z5958,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z1858 108),Z6848,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2755,Z7803,Z2755,Z2755⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4819 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1347,(R Z6168 u64 64),Z1347,Z1347⟩,⟨(R u109 Z2128 109),Z7091,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2942⟩,⟨⟨Z554,(R (R Z5029 u39 39) u103 103),Z554,Z554⟩,⟨(R Z1462 u124 124),Z6496,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2318 109),Z7362,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R u16 Z787 16),(R (R Z5483 u39 39) u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1606,Z6692,Z1606,Z1606⟩,⟨(R u49 Z2528 49),Z7583,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4737 u8 8) u72 72),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u88 Z1180 88),Z6006,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1940,(R Z6873 u64 64),Z1940,Z1940⟩,⟨Z2781,(R Z7839 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z472,(R (R Z4842 u8 8) u72 72),Z472,Z472⟩,⟨Z1381,(R Z6230 u64 64),Z1381,Z1381⟩,⟨Z2179,Z7207,Z2179,Z2179⟩,(R Z2996 u124 124)⟩,⟨⟨(R u16 Z571 16),Z5163,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1488 93),Z6538,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),(R Z7396 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3341⟩,⟨⟨(R Z934 u81 81),(R (R Z5590 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1736 u33 33),Z6754,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2577 49),(R Z7696 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1009 20),(R (R Z5683 u39 39) u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6800,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2628,Z7742,Z2628,Z2628⟩⟩,⟨⟨Z256,(R (R Z4764 u8 8) u72 72),Z256,Z256⟩,⟨(R u29 Z1255 29),Z6064,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,Z6956,Z1973,Z1973⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z503,(R (R (R (R Z4876 u8 8) u39 39) u72 72) u103 103),Z503,Z503⟩,⟨Z1407,Z6358,Z1407,Z1407⟩,⟨(R u108 Z2269 108),Z7280,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5256,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1509 29),(R Z6600 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),Z7525,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1121 u24 24),(R (R Z5794 u39 39) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z1846 108),Z6834,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2713 113),Z7772,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z298,(R (R Z4802 u8 8) u72 72),Z298,Z298⟩,⟨Z1328,Z6120,Z1328,Z1328⟩,⟨Z2070,(R Z7036 u64 64),Z2070,Z2070⟩,Z2883⟩,⟨⟨Z534,(R (R Z4971 u39 39) u103 103),Z534,Z534⟩,⟨(R u20 Z1427 20),Z6416,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2298 45),(R Z7319 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3206⟩,⟨⟨(R u16 Z729 16),(R (R Z5423 u39 39) u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1564 29),Z6668,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),Z7552,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1146,Z5974,Z1146,Z1146⟩,⟨(R u108 Z1862 108),Z6853,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2764,(R Z7807 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z406,(R (R Z4826 u8 8) u72 72),Z406,Z406⟩,⟨Z1353,Z6184,Z1353,Z1353⟩,⟨(R Z2157 u44 44),Z7120,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2952⟩,⟨⟨Z558,Z5058,Z558,Z558⟩,⟨(R u29 Z1468 29),Z6504,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z7371,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u16 Z796 16),Z5499,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u88 Z1641 88),Z6704,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2549 113),(R Z7587 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3614⟩⟩,⟨⟨⟨Z182,(R (R Z4742 u8 8) u72 72),Z182,Z182⟩,⟨(R u88 Z1184 88),Z6014,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1949,(R Z6880 u64 64),Z1949,Z1949⟩,⟨Z2785,Z7844,Z2785,Z2785⟩⟩,⟨⟨Z480,(R (R Z4847 u8 8) u72 72),Z480,Z480⟩,⟨Z1385,Z6242,Z1385,Z1385⟩,⟨Z2209,Z7240,Z2209,Z2209⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z579,Z5211,Z579,Z579⟩,⟨(R u93 Z1492 93),Z6550,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z7492,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3355⟩,⟨⟨Z979,Z5603,Z979,Z979⟩,⟨Z1757,Z6759,Z1757,Z1757⟩,⟨(R u49 Z2587 49),Z7706,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5630 u39 39) u103 103),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1763 u97 97),Z6769,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2602 113),(R Z7722 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4749 u8 8) u72 72),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u88 Z1229 88),Z6024,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1957,Z6903,Z1957,Z1957⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7852 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z488,(R (R Z4855 u8 8) u72 72),Z488,Z488⟩,⟨Z1392,Z6264,Z1392,Z1392⟩,⟨(R u108 Z2219 108),Z7248,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3045⟩,⟨⟨(R u108 Z595 108),Z5223,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1497 93),Z6564,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),(R Z7500 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),(R (R Z5725 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1819,Z6807,Z1819,Z1819⟩,⟨Z2660,(R Z7747 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4772 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u93 Z1293 93),Z6080,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,Z6995,Z2041,Z2041⟩,Z2871⟩,⟨⟨Z509,(R (R Z4884 u8 8) u72 72),Z509,Z509⟩,⟨Z1412,Z6370,Z1412,Z1412⟩,⟨(R u108 Z2277 108),(R Z7291 u64 64),(R u108 Z2277 108),(R u108 Z2277 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z671,(R (R Z5269 u39 39) u103 103),Z671,Z671⟩,⟨(R u93 Z1530 93),Z6616,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z7533,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,(R (R Z5828 u39 39) u103 103),Z1128,Z1128⟩,⟨Z1851,Z6840,Z1851,Z1851⟩,⟨Z2731,Z7784,Z2731,Z2731⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4809 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1336,Z6140,Z1336,Z1336⟩,⟨(R (R Z2081 u72 72) u103 103),Z7082,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2893⟩,⟨⟨Z544,Z5003,Z544,Z544⟩,⟨(R u60 Z1432 60),Z6432,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2310 45),Z7351,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z774 u80 80),Z5457,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6677,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2515 113),Z7558,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1171 u24 24),Z5988,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z1906 109),Z6859,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2774,Z7815,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4833 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,Z6212,Z1358,Z1358⟩,⟨Z2170,Z7165,Z2170,Z2170⟩,Z2979⟩,⟨⟨Z563,(R (R Z5119 u39 39) u103 103),Z563,Z563⟩,⟨(R u29 Z1474 29),Z6518,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),Z7386,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3320⟩,⟨⟨(R u20 Z894 20),Z5537,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1655 u80 80),Z6714,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2554 113),(R Z7622 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z993 20),Z5653,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6774,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2612 113),(R Z7732 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4755 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z6036,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1963,Z6948,Z1963,Z1963⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨Z496,(R (R Z4864 u8 8) u72 72),Z496,Z496⟩,⟨Z1396,Z6278,Z1396,Z1396⟩,⟨(R u108 Z2224 108),Z7259,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R Z3049 u124 124)⟩,⟨⟨Z605,(R (R Z5239 u39 39) u103 103),Z605,Z605⟩,⟨(R u29 Z1502 29),Z6580,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z7516,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z5734,Z1095,Z1095⟩,⟨Z1825,Z6814,Z1825,Z1825⟩,⟨(R Z2677 u84 84),Z7757,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z291,(R (R (R (R Z4776 u8 8) u39 39) u72 72) u103 103),Z291,Z291⟩,⟨Z1309,Z6092,Z1309,Z1309⟩,⟨(R Z2051 u39 39),(R Z7015 u64 64),(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u88 Z2876 88)⟩,⟨⟨Z518,(R (R Z4896 u8 8) u72 72),Z518,Z518⟩,⟨(R u60 Z1417 60),Z6382,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2286 108),Z7311,(R u108 Z2286 108),(R u108 Z2286 108)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z714,(R (R Z5286 u39 39) u103 103),Z714,Z714⟩,⟨(R u93 Z1534 93),(R Z6628 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u108 Z2467 108),(R Z7538 u64 64),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3864,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1134 88),Z5864,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u108 Z1855 108),Z6845,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2749,(R Z7790 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z343,(R (R Z4815 u8 8) u72 72),Z343,Z343⟩,⟨Z1344,Z6152,Z1344,Z1344⟩,⟨(R u45 Z2095 45),Z7087,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u113 Z2928 113)⟩,⟨⟨Z548,Z5010,Z548,Z548⟩,⟨Z1445,(R Z6446 u64 64),Z1445,Z1445⟩,⟨(R u109 Z2315 109),Z7356,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3305⟩,⟨⟨(R u16 Z781 16),(R (R Z5473 u39 39) u103 103),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1590 93),Z6684,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R Z7565 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3578⟩⟩,⟨⟨⟨Z139,(R (R Z4733 u8 8) u72 72),Z139,Z139⟩,⟨(R u88 Z1177 88),Z5996,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1930,Z6869,Z1930,Z1930⟩,⟨Z2778,Z7835,Z2778,Z2778⟩⟩,⟨⟨Z463,(R (R Z4839 u8 8) u72 72),Z463,Z463⟩,⟨Z1369,Z6220,Z1369,Z1369⟩,⟨(R u108 Z2176 108),(R Z7187 u64 64),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R Z2993 u124 124)⟩,⟨⟨Z567,(R (R Z5140 u39 39) u103 103),Z567,Z567⟩,⟨(R u93 Z1485 93),(R Z6532 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z7393,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3335⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5560 u39 39) u103 103),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1733 u33 33),Z6725,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2558 113),Z7689,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1003 20),(R (R Z5664 u39 39) u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1801,Z6793,Z1801,Z1801⟩,⟨(R u113 Z2616 113),Z7738,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z4760 u8 8) u39 39) u72 72) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z6058,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1970,Z6953,Z1970,Z1970⟩,Z2843⟩,⟨⟨Z500,(R (R Z4871 u8 8) u72 72),Z500,Z500⟩,⟨Z1403,(R Z6292 u64 64),Z1403,Z1403⟩,⟨Z2232,Z7270,Z2232,Z2232⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z612 u80 80),Z5245,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1506 29),Z6590,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7521 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1118 u24 24),Z5759,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1834,Z6830,Z1834,Z1834⟩,⟨Z2681,(R Z7768 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4782 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1322,Z6114,Z1322,Z1322⟩,⟨(R Z2056 u8 8),(R Z7026 u64 64),(R Z2056 u8 8),(R Z2056 u8 8)⟩,Z2880⟩,⟨⟨Z530,Z4914,Z530,Z530⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6406,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R (R u108 Z2293 108) u124 124),Z7316,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3195⟩,⟨⟨(R Z721 u80 80),Z5296,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,Z6660,Z1553,Z1553⟩,⟨(R Z2485 u80 80),Z7543,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1138,Z5960,Z1138,Z1138⟩,⟨(R u108 Z1859 108),Z6850,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2756,Z7804,Z2756,Z2756⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4821 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1348,Z6170,Z1348,Z1348⟩,⟨(R Z2133 u97 97),Z7092,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2946⟩,⟨⟨Z555,(R (R Z5030 u39 39) u103 103),Z555,Z555⟩,⟨(R (R Z1463 u84 84) u124 124),Z6498,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),Z7364,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R u16 Z789 16),Z5489,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6696,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2529 49),Z7584,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4738 u8 8) u72 72),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 Z1181 88),Z6008,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1943,Z6875,Z1943,Z1943⟩,⟨Z2782,Z7840,Z2782,Z2782⟩⟩,⟨⟨Z475,(R (R Z4843 u8 8) u72 72),Z475,Z475⟩,⟨Z1382,(R Z6232 u64 64),Z1382,Z1382⟩,⟨Z2182,Z7209,Z2182,Z2182⟩,(R Z2998 u124 124)⟩,⟨⟨Z573,(R (R Z5165 u39 39) u103 103),Z573,Z573⟩,⟨(R u93 Z1489 93),Z6540,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),(R Z7397 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3351⟩,⟨⟨Z936,Z5591,Z936,Z936⟩,⟨Z1750,Z6755,Z1750,Z1750⟩,⟨(R u49 Z2578 49),Z7697,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,Z5691,Z1042,Z1042⟩,⟨(R (R Z1814 u97 97) u103 103),Z6801,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u60 Z2645 60),Z7743,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z267,(R (R Z4766 u8 8) u72 72),Z267,Z267⟩,⟨(R u93 Z1281 93),Z6066,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z6957,Z1974,Z1974⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z504,(R (R (R (R Z4877 u8 8) u39 39) u72 72) u103 103),Z504,Z504⟩,⟨Z1408,Z6360,Z1408,Z1408⟩,⟨(R u108 Z2270 108),Z7281,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5260 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),Z6606,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7527,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1122 88),Z5798,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1847,Z6835,Z1847,Z1847⟩,⟨(R u113 Z2714 113),Z7773,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4804 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1329,Z6126,Z1329,Z1329⟩,⟨Z2073,Z7039,Z2073,Z2073⟩,(R u88 Z2884 88)⟩,⟨⟨Z536,Z4973,Z536,Z536⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6420,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2302 45),Z7323,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3207⟩,⟨⟨Z750,Z5434,Z750,Z750⟩,⟨(R u29 Z1565 29),(R Z6670 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),Z7553,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,Z5976,Z1148,Z1148⟩,⟨(R u108 Z1864 108),Z6854,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2768,Z7809,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4827 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,Z6190,Z1354,Z1354⟩,⟨(R Z2158 u44 44),Z7131,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u60 Z2958 60)⟩,⟨⟨Z559,(R (R Z5065 u39 39) u103 103),Z559,Z559⟩,⟨(R u29 Z1469 29),Z6510,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),Z7372,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5501,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u88 Z1643 88),(R Z6705 u64 64),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2550 113),Z7606,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R (R Z4743 u8 8) u39 39) u72 72) u103 103),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1186,Z6016,Z1186,Z1186⟩,⟨Z1951,(R Z6882 u64 64),Z1951,Z1951⟩,⟨Z2786,(R Z7845 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z482,(R (R Z4850 u8 8) u72 72),Z482,Z482⟩,⟨Z1388,Z6244,Z1388,Z1388⟩,⟨(R Z2210 u44 44),Z7242,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u16 Z582 16),(R (R Z5214 u39 39) u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1493 93),Z6552,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z7493,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3357⟩,⟨⟨Z980,Z5606,Z980,Z980⟩,⟨(R Z1759 u97 97),Z6761,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2588 49),Z7710,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z988 u81 81),Z5633,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1765,Z6770,Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z7725,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4751 u8 8) u72 72),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u88 Z1231 88),(R Z6026 u64 64),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1960,Z6918,Z1960,Z1960⟩,(R Z2835 u127 127)⟩,⟨⟨Z489,(R (R Z4857 u8 8) u72 72),Z489,Z489⟩,⟨Z1393,Z6270,Z1393,Z1393⟩,⟨(R u108 Z2220 108),Z7249,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z599,(R (R Z5227 u39 39) u103 103),Z599,Z599⟩,⟨(R u93 Z1498 93),(R Z6568 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),Z7512,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),(R (R Z5727 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,Z6809,Z1821,Z1821⟩,⟨Z2666,Z7754,Z2666,Z2666⟩⟩,⟨⟨Z281,(R (R Z4773 u8 8) u72 72),Z281,Z281⟩,⟨(R u93 Z1299 93),Z6082,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2042,Z7003,Z2042,Z2042⟩,(R u88 Z2873 88)⟩,⟨⟨Z511,(R (R Z4885 u8 8) u72 72),Z511,Z511⟩,⟨Z1413,Z6372,Z1413,Z1413⟩,⟨(R u108 Z2279 108),Z7307,(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 Z682 16),(R (R Z5277 u39 39) u103 103),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1531 93),Z6620,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,Z7535,Z2435,Z2435⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1131,(R (R Z5830 u39 39) u103 103),Z1131,Z1131⟩,⟨(R u108 Z1852 108),Z6842,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2734,Z7785,Z2734,Z2734⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4811 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1337,Z6146,Z1337,Z1337⟩,⟨(R Z2082 u72 72),Z7084,(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R u49 Z2895 49)⟩,⟨⟨Z545,(R (R Z5004 u39 39) u103 103),Z545,Z545⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6436,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7352 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z776,Z5459,Z776,Z776⟩,⟨(R u93 Z1580 93),Z6678,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7559,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1172 u24 24),Z5990,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6860,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2775,(R Z7816 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4834 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1359,Z6214,Z1359,Z1359⟩,⟨Z2171,Z7183,Z2171,Z2171⟩,Z2989⟩,⟨⟨Z564,Z5120,Z564,Z564⟩,⟨(R u29 Z1477 29),Z6520,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R Z7387 u64 64),Z2329,Z2329⟩,Z3323⟩,⟨⟨(R Z908 u17 17),(R (R Z5543 u39 39) u103 103),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1712,Z6720,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z7625,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z997 20),(R (R Z5655 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1789 u33 33),Z6776,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2613 113),Z7733,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4756 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R Z1249 u84 84) 88),Z6038,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z1966,Z6949,Z1966,Z1966⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z497,(R (R Z4866 u8 8) u72 72),Z497,Z497⟩,⟨Z1400,Z6284,Z1400,Z1400⟩,⟨(R u108 Z2225 108),Z7260,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u108 Z606 108),Z5240,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1503 29),Z6582,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2365 109),Z7517,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z5736,Z1114,Z1114⟩,⟨Z1828,Z6815,Z1828,Z1828⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7758 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z292,(R (R Z4777 u8 8) u72 72),Z292,Z292⟩,⟨Z1310,(R Z6100 u64 64),Z1310,Z1310⟩,⟨(R (R Z2052 u8 8) u39 39),Z7022,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z2877⟩,⟨⟨Z519,(R (R Z4899 u8 8) u72 72),Z519,Z519⟩,⟨(R u20 Z1418 20),Z6386,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R u108 Z2289 108) u124 124),Z7312,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R Z718 u80 80),(R (R Z5290 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1535 93),Z6654,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u108 Z2472 108),Z7540,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1135 88),Z5954,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1856,Z6846,Z1856,Z1856⟩,⟨Z2750,(R Z7793 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4817 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1345,Z6154,Z1345,Z1345⟩,⟨(R u109 Z2116 109),Z7089,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z550,Z5015,Z550,Z550⟩,⟨Z1451,(R Z6448 u64 64),Z1451,Z1451⟩,⟨(R u109 Z2316 109),Z7357,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3306⟩,⟨⟨(R u16 Z783 16),Z5474,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1591 93),(R Z6686 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),Z7580,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3579⟩⟩,⟨⟨⟨Z141,(R (R Z4734 u8 8) u72 72),Z141,Z141⟩,⟨(R u88 Z1178 88),Z5998,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1936,Z6871,Z1936,Z1936⟩,⟨Z2779,(R Z7836 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z466,(R (R Z4840 u8 8) u72 72),Z466,Z466⟩,⟨Z1370,Z6224,Z1370,Z1370⟩,⟨(R u108 Z2177 108),Z7205,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R Z2994 u124 124)⟩,⟨⟨Z568,(R (R Z5157 u39 39) u103 103),Z568,Z568⟩,⟨(R u93 Z1486 93),Z6534,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),(R Z7394 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3337⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5564 u39 39) u103 103),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1734 u33 33),Z6726,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2575,Z7691,Z2575,Z2575⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3722,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z1004 20),(R (R Z5681 u39 39) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1811,Z6795,Z1811,Z1811⟩,⟨(R u113 Z2617 113),Z7739,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,(R (R Z4761 u8 8) u72 72),Z244,Z244⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z6060,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1971,Z6954,Z1971,Z1971⟩,Z2846⟩,⟨⟨Z501,(R (R Z4872 u8 8) u72 72),Z501,Z501⟩,⟨Z1404,Z6350,Z1404,Z1404⟩,⟨Z2235,(R Z7271 u64 64),Z2235,Z2235⟩,(R u60 Z3067 60)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5247,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),Z6592,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z7522,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1119 u24 24),(R (R Z5764 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1837,Z6831,Z1837,Z1837⟩,⟨(R u49 Z2682 49),Z7770,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4800 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1323,Z6116,Z1323,Z1323⟩,⟨Z2067,Z7029,Z2067,Z2067⟩,(R u88 Z2881 88)⟩,⟨⟨Z531,(R (R Z4929 u39 39) u103 103),Z531,Z531⟩,⟨(R u60 Z1423 60),Z6408,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R u108 Z2294 108) u124 124),Z7317,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,Z3202⟩,⟨⟨Z722,Z5303,Z722,Z722⟩,⟨(R u29 Z1555 29),Z6662,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),Z7544,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1139,Z5962,Z1139,Z1139⟩,⟨Z1860,Z6851,Z1860,Z1860⟩,⟨Z2757,Z7805,Z2757,Z2757⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4822 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1349,Z6178,Z1349,Z1349⟩,⟨Z2136,Z7093,Z2136,Z2136⟩,(R u60 Z2947 60)⟩,⟨⟨Z556,(R (R Z5032 u39 39) u103 103),Z556,Z556⟩,⟨(R (R Z1464 u84 84) u124 124),Z6500,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2320 109),Z7368,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u16 Z790 16),Z5490,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u88 Z1637 88),(R Z6700 u64 64),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2530 49),Z7585,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3594⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4739 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 Z1182 88),Z6010,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1946,Z6876,Z1946,Z1946⟩,⟨Z2783,(R Z7841 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z478,(R (R Z4844 u8 8) u72 72),Z478,Z478⟩,⟨Z1383,Z6238,Z1383,Z1383⟩,⟨Z2187,Z7238,Z2187,Z2187⟩,Z2999⟩,⟨⟨(R u16 Z576 16),Z5176,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1490 93),Z6546,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z7490,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3352⟩,⟨⟨(R u20 Z941 20),Z5593,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1751,Z6756,Z1751,Z1751⟩,⟨(R u49 Z2579 49),Z7699,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),Z5693,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1815 u97 97),Z6802,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7744,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4769 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1286 93),Z6068,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,(R Z6958 u64 64),Z1975,Z1975⟩,Z2867⟩,⟨⟨Z506,(R (R (R (R Z4878 u8 8) u39 39) u72 72) u103 103),Z506,Z506⟩,⟨Z1409,Z6362,Z1409,Z1409⟩,⟨(R u108 Z2272 108),(R Z7282 u64 64),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5261,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z6608,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),Z7529,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1124 88),Z5800,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1848,Z6837,Z1848,Z1848⟩,⟨(R u113 Z2719 113),Z7774,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,(R (R (R (R Z4805 u8 8) u39 39) u72 72) u103 103),Z300,Z300⟩,⟨Z1330,Z6128,Z1330,Z1330⟩,⟨(R Z2077 u103 103),Z7054,(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u88 Z2885 88)⟩,⟨⟨Z539,Z4980,Z539,Z539⟩,⟨(R u60 Z1429 60),Z6426,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2303 45),Z7330,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3208⟩,⟨⟨(R Z771 u80 80),Z5438,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6672 u64 64),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2508 113),Z7554,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,Z5978,Z1167,Z1167⟩,⟨Z1867,(R Z6855 u64 64),Z1867,Z1867⟩,⟨Z2770,Z7810,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4829 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,Z6192,Z1355,Z1355⟩,⟨(R Z2159 u44 44),Z7146,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u60 Z2959 60)⟩,⟨⟨Z560,Z5071,Z560,Z560⟩,⟨(R u29 Z1470 29),Z6512,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z7375,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3317⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5521,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1645,(R Z6706 u64 64),Z1645,Z1645⟩,⟨(R u113 Z2551 113),Z7607,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3619⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4744 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1187,Z6018,Z1187,Z1187⟩,⟨Z1953,(R Z6883 u64 64),Z1953,Z1953⟩,⟨Z2787,Z7846,Z2787,Z2787⟩⟩,⟨⟨Z483,(R (R (R (R Z4851 u8 8) u39 39) u72 72) u103 103),Z483,Z483⟩,⟨Z1389,Z6250,Z1389,Z1389⟩,⟨(R Z2212 u44 44),Z7243,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z589 u44 44),Z5215,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 Z1494 93),Z6556,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z7495,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3359⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5625 u39 39) u103 103),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1760 u97 97),Z6762,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2589 49),(R Z7711 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27753 ok27753)
